//! Generic adapter: a circuit of the BitZ circuit language (`M` over F2 plus
//! integer `A, B, C`) as a [`RelationSpec`] with a virtual discharge.
//!
//! * Committed grid `f` = the Boolean witness with a leading constant cell
//!   (cell 0, enforced to be 1 by an extra R1CS row), column-major cells.
//! * Derived grid `h = M·f`: one bit per position (`position = lift index −
//!   1`), plus one position copying `f[0]`.
//! * Spartan assignment `[const block | 2^s − 1 one-bit blocks]` (`s`
//!   selector variables, blocks of `2^gate_vars` gates): position `p` is
//!   block `1 + p / 2^gate_vars` (bit slot `p / 2^gate_vars` of `h`), gate
//!   `p mod 2^gate_vars`, Spartan column `2^gate_vars + p`. `s` minimises the
//!   column count `2^(s + gate_vars)`, so the constant block costs
//!   `1 / 2^s` of the columns instead of half; the R1CS
//!   matrices are the circuit's, re-indexed, with integer coefficients
//!   ([`AvCoefficient`]) prepared once as a prime-independent skeleton.
//! * Public inputs (the first `public_bits` circuit inputs) are bound by the
//!   statement map [`StatementMap`]: their `M` columns are folded into the
//!   constant column (bit 1) or dropped (bit 0), so `A, B, C` and the base map
//!   stay statement-independent; the map digest covers the statement.

use std::collections::HashMap;
use std::sync::Arc;

use circuit::constraints::{BoolLinearCombination, ConstraintGenerator};
use circuit::integer_storage::IntegerTable;
use circuit::linear_map::{CscMatrix, CsrMatrix, ImplicitOnes};
use circuit::linear_map::binary::{PreparedVirtualMap, VirtualMap};
use circuit::witgen::Witgen;
use flock_core::pcs::{commit::Commitment, ligerito::ProverConfig as LigProverConfig};

use super::coefficient::AvCoefficient;
use crate::pcs::IntegerMatrixLayout;
use crate::piop::spartan::matrix::{
    ConstraintMatrices, ConstraintMatricesSkeleton, PreparedConstraintMatrices,
};
use crate::piop::spartan::profile::{IopInstanceFacts, IopSecurityParams};
use crate::piop::spartan::protocol::{
    BindingHasher, BlockTable, ClaimFrame, Domains, FieldConfig, Kernel, MatrixSource,
    PiopWitness, ProtocolError, RelationSpec, SlotRange, SpartanBitzField, bind_assignment,
};
use crate::sumcheck::inner::native::RawFieldStorage;

/// Smallest gate domain the audited opener accepts
/// ([`crate::piop::spartan::protocol::MIN_PRODUCTION_GATE_VARS`]).
const MIN_GATE_VARS: usize = 15;
/// Smallest committed grid (`2^bits` cells): the Ligerito ladders take
/// `m = 20..35` committed-bit exponents.
const MIN_SOURCE_BITS: usize = 20;

/// Adapter failures.
#[derive(Debug, thiserror::Error)]
pub enum AvError {
    #[error("age verification: {0}")]
    Msg(String),
    #[error(transparent)]
    Protocol(#[from] ProtocolError),
}

pub(crate) fn err(m: impl std::fmt::Display) -> AvError {
    AvError::Msg(m.to_string())
}

impl From<AvError> for ProtocolError {
    fn from(e: AvError) -> Self {
        match e {
            AvError::Protocol(p) => p,
            other => ProtocolError::relation(other),
        }
    }
}

/// A circuit the adapter can compile: inputs (public first), constraint
/// generation and witness generation.
pub trait AvCircuit: Send + Sync {
    fn input_bits(&self) -> usize;
    fn public_bits(&self) -> usize;
    /// Bytes binding the circuit's index (absorbed with the statement).
    fn index_bytes(&self) -> Vec<u8>;
    fn build_constraints(&self, g: &mut ConstraintGenerator, inputs: &[BoolLinearCombination]);
    fn build_witness(&self, w: &mut Witgen, inputs: &[bool]);
}

/// `ceil(bits / 2)` rows capped at 13 (the ecdsa adapter's split).
fn layout(bits: usize) -> IntegerMatrixLayout {
    let t = bits.div_ceil(2).min(13);
    IntegerMatrixLayout { row_vars: t, col_vars: bits - t }
}

/// Column-major flat `h` cell of position `pos` (slot `pos >> gate_vars`,
/// gate `g`): row `(slot << hb) | (g >> c)` with `hb = gate_vars − c` high
/// gate bits, column `g & (2^c − 1)` (the bitification row order
/// `(word_slot << h) | gate_high`).
fn position_cell(p: &IntegerMatrixLayout, gate_vars: usize, pos: usize) -> usize {
    let c = p.col_vars;
    let (slot, g) = (pos >> gate_vars, pos & ((1 << gate_vars) - 1));
    let row = (slot << (gate_vars - c)) | (g >> c);
    ((g & ((1 << c) - 1)) << p.row_vars) | row
}

/// `(gate_vars, selector_vars)` minimising the Spartan columns
/// `2^(s + gate_vars)` subject to `(2^s − 1) · 2^gate_vars ≥ n`
/// (ties: fewer selector variables).
fn shape(n: usize) -> (usize, usize) {
    (1..=4usize)
        .map(|s| {
            let per_block = n.div_ceil((1 << s) - 1).max(1);
            (MIN_GATE_VARS.max(per_block.next_power_of_two().trailing_zeros() as usize), s)
        })
        .min_by_key(|&(g, s)| (g + s, s))
        .expect("nonempty")
}

/// Packs flat cells (`c · 2^t + b`) into per-column bit rows.
fn pack_rows(p: &IntegerMatrixLayout, bit: impl Fn(usize) -> bool) -> Vec<Vec<u64>> {
    let t = p.row_vars;
    let words = (1usize << t) / 64;
    (0..1usize << p.col_vars)
        .map(|c| {
            let mut row = vec![0u64; words];
            for b in 0..1usize << t {
                if bit((c << t) | b) {
                    row[b / 64] |= 1 << (b % 64);
                }
            }
            row
        })
        .collect()
}

/// The statement-independent compiled circuit.
pub struct CompiledCircuit {
    pub input_bits: usize,
    pub public_bits: usize,
    /// Boolean witnesses (`f` cells `1..=bool_witness`).
    pub bool_witness: usize,
    /// Integer (`bitz`) witnesses: positions `0..lifts`; position `lifts`
    /// copies `f[0]`.
    pub lifts: usize,
    /// R1CS rows (circuit rows + the constant row).
    pub rows: usize,
    /// Rows with `A = 0` or `B = 0`.
    pub linear_rows: usize,
    /// Nonzeros of `A, B, C`.
    pub nnz: [usize; 3],
    /// Gate bits of one block.
    pub gate_vars: usize,
    /// Block selector bits: `2^s − 1` one-bit blocks after the constant one.
    pub selector_vars: usize,
    pub f_layout: IntegerMatrixLayout,
    pub h_layout: IntegerMatrixLayout,
    /// `h ← f` over F2 (statement-independent).
    pub map: PreparedVirtualMap,
    pub(crate) skeleton: ConstraintMatricesSkeleton<SpartanBitzField, AvCoefficient>,
    /// `⌈log2⌉` bound on `|A z ∘ B z − C z|` over Boolean assignments.
    pub defect_bits: u32,
    pub index_bytes: Vec<u8>,
}

/// Bit length of `sum |c|` over a row from `(max magnitude bits, nonzero
/// count)`, bounded by `max bits + ⌈log2 count⌉`.
fn norm_bits((max, len): (u32, usize)) -> u32 {
    if len == 0 {
        return 0;
    }
    max + usize::BITS - (len - 1).leading_zeros()
}

/// The map `h ← f` as a CSC matrix: column `j` of `f` lists the `h` cells
/// whose `M` row contains `j` (cell of position `i − 1` for row `i ≥ 1`),
/// plus the copy of `f[0]` at position `lifts`.
fn map_csc(
    mm: &CsrMatrix<ImplicitOnes>,
    h: &IntegerMatrixLayout,
    gate_vars: usize,
    lifts: usize,
    f_cells: usize,
) -> Result<CscMatrix<ImplicitOnes>, AvError> {
    let mut offsets = vec![0usize; f_cells + 1];
    for row in mm.rows().skip(1) {
        for &j in row.indices() {
            offsets[j + 1] += 1;
        }
    }
    offsets[1] += 1;
    for k in 0..f_cells {
        offsets[k + 1] += offsets[k];
    }
    let nnz = offsets[f_cells];
    let mut fill = offsets[..f_cells].to_vec();
    let mut indices = vec![0usize; nnz];
    for (i, row) in mm.rows().enumerate().skip(1) {
        let cell = position_cell(h, gate_vars, i - 1);
        for &j in row.indices() {
            indices[fill[j]] = cell;
            fill[j] += 1;
        }
    }
    indices[fill[0]] = position_cell(h, gate_vars, lifts);
    drop(fill);
    for w in offsets.windows(2) {
        indices[w[0]..w[1]].sort_unstable();
    }
    CscMatrix::try_from_parts(h.cells(), offsets, indices, ImplicitOnes::new(nnz)).map_err(err)
}

/// Converts a coefficient, sharing big magnitudes through `cache`.
fn coefficient(words: &[u64], cache: &mut HashMap<Box<[u64]>, AvCoefficient>) -> AvCoefficient {
    if let Some(c) = cache.get(words) {
        return c.clone();
    }
    let c = AvCoefficient::from_twos_complement(words);
    if matches!(c, AvCoefficient::Big(_)) {
        cache.insert(words.into(), c.clone());
    }
    c
}

/// Transposes an integer CSR matrix of the circuit into a CSC matrix over the
/// Spartan columns (`col` monotone), dropping zero entries and appending
/// `extra` as one more row; returns per-row `(max magnitude bits, nonzeros)`.
#[allow(clippy::type_complexity)]
fn transpose(
    mat: &CsrMatrix<IntegerTable>,
    columns: usize,
    col: impl Fn(usize) -> usize,
    extra: &[(usize, AvCoefficient)],
    cache: &mut HashMap<Box<[u64]>, AvCoefficient>,
) -> Result<(CscMatrix<Box<[AvCoefficient]>>, Vec<(u32, usize)>), AvError> {
    let coefs = mat.coefficients();
    let is_zero = |e: usize| coefs[e].iter().all(|&w| w == 0);
    let mut offsets = vec![0usize; columns + 1];
    for row in mat.rows() {
        for (&j, e) in row.indices().iter().zip(row.entry_range()) {
            if !is_zero(e) {
                offsets[col(j) + 1] += 1;
            }
        }
    }
    for (j, _) in extra {
        offsets[j + 1] += 1;
    }
    for k in 0..columns {
        offsets[k + 1] += offsets[k];
    }
    let nnz = offsets[columns];
    let mut fill = offsets[..columns].to_vec();
    let mut indices = vec![0usize; nnz];
    let mut values = vec![AvCoefficient::Small(0); nnz];
    let mut stats = Vec::with_capacity(mat.row_count() + 1);
    let mut put = |r: usize, j: usize, c: AvCoefficient, st: &mut (u32, usize)| {
        st.0 = st.0.max(c.magnitude_bits());
        st.1 += 1;
        indices[fill[j]] = r;
        values[fill[j]] = c;
        fill[j] += 1;
    };
    for (r, row) in mat.rows().enumerate() {
        let mut st = (0u32, 0usize);
        for (&j, e) in row.indices().iter().zip(row.entry_range()) {
            if !is_zero(e) {
                put(r, col(j), coefficient(&coefs[e], cache), &mut st);
            }
        }
        stats.push(st);
    }
    let mut st = (0u32, 0usize);
    for (j, c) in extra {
        put(mat.row_count(), *j, c.clone(), &mut st);
    }
    stats.push(st);
    drop(fill);
    let m = CscMatrix::try_from_parts(mat.row_count() + 1, offsets, indices, values.into_boxed_slice())
        .map_err(err)?;
    Ok((m, stats))
}

impl CompiledCircuit {
    /// Generates and prepares the matrices and the base map (once per index).
    pub fn compile(c: &dyn AvCircuit) -> Result<Self, AvError> {
        let mut g = ConstraintGenerator::new(c.input_bits());
        let inputs: Vec<_> = (0..c.input_bits()).map(|i| g.input(i)).collect();
        c.build_constraints(&mut g, &inputs);
        let m = g.into_matrices();
        drop(inputs);
        let bool_witness = m.m.column_count() - 1;
        let lifts = m.m.row_count() - 1;
        let (gate_vars, selector_vars) = shape(lifts + 1);
        let f_bits = MIN_SOURCE_BITS.max((bool_witness + 1).next_power_of_two().trailing_zeros() as usize);
        let h_layout = layout(gate_vars + selector_vars);
        let f_layout = layout(f_bits);
        // Partial moves: each matrix is dropped once transposed (peak memory).
        let (mm, ma, mb, mc) = (m.m, m.a, m.b, m.c);

        // Map: h cell of position p = M row p + 1; position `lifts` = f[0].
        let csc = map_csc(&mm, &h_layout, gate_vars, lifts, 1 << f_bits)?;
        drop(mm);
        let map = PreparedVirtualMap::from_implicit(csc).map_err(err)?;

        // R1CS over [const | blocks]: integer witness i >= 1 -> position
        // i - 1 -> column G + i - 1 (monotone, so a row-order transpose keeps
        // every column sorted). Constant row `r`: h[position lifts] − 1 = 0.
        let big_g = 1usize << gate_vars;
        let col = |i: usize| if i == 0 { 0 } else { big_g + i - 1 };
        let columns = big_g << selector_vars;
        let r = ma.row_count();
        let mut cache = HashMap::new();
        let (a, sa) = transpose(&ma, columns, col, &[], &mut cache)?;
        drop(ma);
        let (b, sb) = transpose(&mb, columns, col, &[], &mut cache)?;
        drop(mb);
        let constant_row = [(0, AvCoefficient::Small(-1)), (big_g + lifts, AvCoefficient::Small(1))];
        let (cc, sc) = transpose(&mc, columns, col, &constant_row, &mut cache)?;
        drop(mc);
        drop(cache);
        let mut defect = 0u32;
        let mut linear_rows = 0usize;
        for row in 0..=r {
            let ab = if sa[row].1 == 0 || sb[row].1 == 0 {
                linear_rows += 1;
                0
            } else {
                norm_bits(sa[row]) + norm_bits(sb[row])
            };
            defect = defect.max(ab.max(norm_bits(sc[row])) + 1);
        }
        let nnz = [a.nnz(), b.nnz(), cc.nnz()];
        let matrices = ConstraintMatrices::new(a, b, cc).map_err(err)?;
        let skeleton = ConstraintMatricesSkeleton::new(matrices).map_err(err)?;
        Ok(Self {
            input_bits: c.input_bits(),
            public_bits: c.public_bits(),
            bool_witness,
            lifts,
            rows: r + 1,
            linear_rows,
            nnz,
            gate_vars,
            selector_vars,
            f_layout,
            h_layout,
            map,
            skeleton,
            defect_bits: defect,
            index_bytes: c.index_bytes(),
        })
    }

    /// The prime-independent matrix skeleton.
    pub fn skeleton(&self) -> &ConstraintMatricesSkeleton<SpartanBitzField, AvCoefficient> {
        &self.skeleton
    }

    /// Bit positions (`(2^s − 1) · 2^gate_vars`).
    pub fn positions(&self) -> usize {
        ((1usize << self.selector_vars) - 1) << self.gate_vars
    }

    /// Spartan columns (`2^(s + gate_vars)`).
    pub fn spartan_columns(&self) -> usize {
        1usize << (self.selector_vars + self.gate_vars)
    }

    /// The security facts of the relation.
    pub fn instance_facts(&self) -> IopInstanceFacts {
        let row_vars = self.rows.next_power_of_two().trailing_zeros();
        IopInstanceFacts {
            defect_log2_bound: self.defect_bits,
            lift_arity_log2: self.h_layout.row_vars as u32,
            opening_t: self.h_layout.row_vars as u32,
            direct_opening: false,
            tau_arity: row_vars.max((self.gate_vars + self.selector_vars) as u32),
            piop_degree: 3,
            step50_magnitude_log2: 0,
        }
    }
}

// ------------------------------------------------------------ statement map

/// The base map with the public input columns folded into the constant
/// column according to the statement bits.
pub struct StatementMap {
    circuit: Arc<CompiledCircuit>,
    col0: Vec<usize>,
    nnz: usize,
    digest: [u8; 32],
}

const MAP_DOMAIN: &[u8] = b"bitz/age-verification/statement-map/v1";

impl StatementMap {
    pub fn new(circuit: Arc<CompiledCircuit>, public: &[bool]) -> Result<Self, AvError> {
        if public.len() != circuit.public_bits {
            return Err(err("public input length"));
        }
        let base = circuit.map.matrix();
        let rows_of = |c: usize| base.column_rows(c).unwrap_or(&[]);
        let mut col0 = rows_of(0).to_vec();
        let mut nnz = circuit.map.nnz() - col0.len();
        for (j, &bit) in public.iter().enumerate() {
            let r = rows_of(j + 1);
            nnz -= r.len();
            if bit {
                col0.extend_from_slice(r);
            }
        }
        col0.sort_unstable();
        let mut parity: Vec<usize> = Vec::with_capacity(col0.len());
        for r in col0 {
            if parity.last() == Some(&r) {
                parity.pop();
            } else {
                parity.push(r);
            }
        }
        nnz += parity.len();
        let mut h = blake3::Hasher::new();
        h.update(MAP_DOMAIN);
        h.update(&circuit.map.digest());
        h.update(&(public.len() as u64).to_le_bytes());
        let bytes: Vec<u8> = public.chunks(8).map(|c| c.iter().rev().fold(0u8, |a, &b| (a << 1) | u8::from(b))).collect();
        h.update(&bytes);
        Ok(Self { circuit, col0: parity, nnz, digest: *h.finalize().as_bytes() })
    }
}

impl VirtualMap for StatementMap {
    type ColumnRows<'a> = core::iter::Copied<std::slice::Iter<'a, usize>>;

    fn rows(&self) -> usize {
        self.circuit.map.rows()
    }
    fn cols(&self) -> usize {
        self.circuit.map.cols()
    }
    fn nnz(&self) -> usize {
        self.nnz
    }
    fn digest(&self) -> [u8; 32] {
        self.digest
    }
    fn is_identity(&self) -> bool {
        false
    }
    fn column_rows(&self, column: usize) -> Option<Self::ColumnRows<'_>> {
        if column >= self.cols() {
            return None;
        }
        let rows: &[usize] = if column == 0 {
            &self.col0
        } else if column <= self.circuit.public_bits {
            &[]
        } else {
            self.circuit.map.matrix().column_rows(column).unwrap_or(&[])
        };
        Some(rows.iter().copied())
    }
}

// ------------------------------------------------------------ witness

/// Prover data: committed rows of `f`, derived rows of `h`, `h` bits in
/// position order.
#[derive(Clone)]
pub struct AvWitness {
    pub(crate) f_rows: Vec<Vec<u64>>,
    pub(crate) h_rows: Vec<Vec<u64>>,
    pub(crate) h_bits: Vec<bool>,
    f_bits: Vec<bool>,
}

impl AvWitness {
    /// Runs witness generation on the circuit inputs.
    pub fn generate(compiled: &CompiledCircuit, c: &dyn AvCircuit, inputs: &[bool]) -> Result<Self, AvError> {
        if inputs.len() != compiled.input_bits {
            return Err(err("input length"));
        }
        let mut w = Witgen::with_inputs(inputs);
        c.build_witness(&mut w, inputs);
        let pw = w.witness();
        if pw.bit_len() != compiled.bool_witness {
            return Err(err("witness shape differs from the compiled circuit"));
        }
        let mut f = vec![false; compiled.f_layout.cells()];
        f[0] = true;
        for i in 0..compiled.bool_witness {
            f[i + 1] = pw.bit(i);
        }
        Ok(Self::from_source_bits(compiled, f))
    }

    /// Derives `h` from committed bits `f` (cell 0 is the constant).
    pub fn from_source_bits(compiled: &CompiledCircuit, f: Vec<bool>) -> Self {
        let hp = compiled.h_layout;
        let mut h_cells = vec![false; hp.cells()];
        let m = compiled.map.matrix();
        for (c, &bit) in f.iter().enumerate() {
            if bit {
                for &r in m.column_rows(c).unwrap_or(&[]) {
                    h_cells[r] ^= true;
                }
            }
        }
        let gv = compiled.gate_vars;
        let h_bits = (0..compiled.positions()).map(|p| h_cells[position_cell(&hp, gv, p)]).collect();
        Self {
            f_rows: pack_rows(&compiled.f_layout, |k| f[k]),
            h_rows: pack_rows(&hp, |k| h_cells[k]),
            h_bits,
            f_bits: f,
        }
    }

    /// The committed bits (cell 0 is the constant).
    pub fn source_bits(&self) -> &[bool] {
        &self.f_bits
    }

    /// Committed rows (for [`super::proof::AvRelation::commit`]).
    pub fn source_rows(&self) -> &[Vec<u64>] {
        &self.f_rows
    }
}

// ------------------------------------------------------------ spec

/// One statement of a compiled circuit, as the shared protocol sees it.
pub struct AvSpec {
    pub(crate) circuit: Arc<CompiledCircuit>,
    pub(crate) map: StatementMap,
    pub(crate) domains: &'static Domains,
    pub(crate) binding_domain: &'static [u8],
    pub(crate) claim_domain: &'static [u8],
}

const BLOCK_ORDER: &[u8] = b"const|bits";

impl RelationSpec for AvSpec {
    type Coefficient = AvCoefficient;
    type Witness = AvWitness;
    type Map = StatementMap;

    fn domains(&self) -> &'static Domains {
        self.domains
    }

    fn committed_layout(&self) -> IntegerMatrixLayout {
        self.circuit.f_layout
    }

    fn opening_layout(&self) -> IntegerMatrixLayout {
        self.circuit.h_layout
    }

    fn gate_vars(&self) -> usize {
        self.circuit.gate_vars
    }

    fn instance_facts(&self) -> IopInstanceFacts {
        self.circuit.instance_facts()
    }

    fn matrices(&self) -> Result<MatrixSource<AvCoefficient>, ProtocolError> {
        Ok(MatrixSource::Skeleton {
            skeleton: self.circuit.skeleton.clone(),
            project: PreparedConstraintMatrices::from_skeleton,
        })
    }

    fn validate_geometry(&self) -> Result<(), ProtocolError> {
        let c = &self.circuit;
        if self.map.rows() != c.h_layout.cells()
            || self.map.cols() != c.f_layout.cells()
            || c.h_layout.row_vars + c.h_layout.col_vars != c.gate_vars + c.selector_vars
            || c.h_layout.row_vars < c.selector_vars
        {
            return Err(ProtocolError::InvalidBitzParameters);
        }
        Ok(())
    }

    fn block_table(&self) -> BlockTable {
        let s = self.circuit.selector_vars;
        let blocks = std::iter::once(None)
            .chain((0..(1usize << s) - 1).map(|slot| Some(SlotRange { bit_slot_start: slot, bit_count: 1 })))
            .collect();
        BlockTable::new(s, blocks).expect("2^s blocks")
    }

    fn kernel(&self) -> Kernel {
        Kernel::Plain
    }

    fn check_witness(&self, w: &AvWitness) -> Result<(), ProtocolError> {
        let c = &self.circuit;
        if w.h_bits.len() != c.positions()
            || w.f_rows.len() != 1 << c.f_layout.col_vars
            || w.h_rows.len() != 1 << c.h_layout.col_vars
        {
            return Err(ProtocolError::RelationWitnessLayoutMismatch);
        }
        Ok(())
    }

    fn assignment_binding(
        &self,
        commitment: &Commitment,
        security: &IopSecurityParams,
        _ligerito: &LigProverConfig,
    ) -> Result<[u8; 32], ProtocolError> {
        let c = &self.circuit;
        bind_assignment(self.binding_domain, BLOCK_ORDER, commitment, security, |h| {
            h.usizes(&[
                c.input_bits,
                c.public_bits,
                c.bool_witness,
                c.lifts,
                c.rows,
                c.gate_vars,
                c.selector_vars,
                c.f_layout.row_vars,
                c.f_layout.col_vars,
                c.h_layout.row_vars,
                c.h_layout.col_vars,
            ])?;
            h.prefixed(&c.index_bytes)?;
            h.bytes(&self.map.digest());
            Ok(())
        })
    }

    fn piop_witness<'w>(
        &self,
        w: &'w AvWitness,
        config: &FieldConfig,
    ) -> Result<PiopWitness<'w>, ProtocolError> {
        let big_g = 1usize << self.circuit.gate_vars;
        let one = config.one_raw();
        let mut assignment = vec![0u128; self.circuit.spartan_columns()];
        assignment[0] = one;
        for (p, &b) in w.h_bits.iter().enumerate() {
            if b {
                assignment[big_g + p] = one;
            }
        }
        Ok(PiopWitness::FieldAssignment { assignment })
    }

    fn map(&self) -> Option<&StatementMap> {
        Some(&self.map)
    }

    fn derived_rows(&self, w: &AvWitness) -> Option<Vec<Vec<u64>>> {
        Some(w.h_rows.clone())
    }

    fn claim_digest(&self, frame: ClaimFrame<'_>) -> Result<[u8; 32], ProtocolError> {
        let mut h = BindingHasher::new();
        h.bytes(self.claim_domain).bytes(frame.binding).bytes(frame.matrices_digest);
        h.usize(frame.terminal_claim.point().len())?;
        for x in frame.terminal_claim.point() {
            h.element(x, frame.field);
        }
        h.element(frame.terminal_claim.scale(), frame.field);
        h.element(frame.terminal_claim.value(), frame.field);
        h.usize(frame.row_weights.len())?;
        for w in frame.row_weights {
            h.u128_le(*w);
        }
        h.usize(frame.col_weights.len())?;
        for w in frame.col_weights {
            h.u128_le(*w);
        }
        h.u128_le(frame.opening.claimed);
        Ok(h.finalize())
    }
}
