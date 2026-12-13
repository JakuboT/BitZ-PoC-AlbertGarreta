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

// ------------------------------------------------------------ packing

/// Bit slots of one gate: `2^SLOT_VARS` = 16 byte lanes of 8 slots.
pub const SLOT_VARS: usize = 7;
const LANE_BITS: usize = 8;
const LANES: usize = (1 << SLOT_VARS) / LANE_BITS;
const LIMB_BITS: usize = 64;
const LIMB_LANES: usize = LIMB_BITS / LANE_BITS;
const HALVES: usize = LANES / LIMB_LANES;
/// Block codes: 0 the constant, then the byte lanes (8 slots at `8j`), the
/// limb halves (64 slots at `64h`) and the bit slots `0..8L` of the bit lanes.
const BYTE_CODE: usize = 1;
const LIMB_CODE: usize = BYTE_CODE + LANES;
const BIT_CODE: usize = LIMB_CODE + HALVES;
const NONE: u32 = u32::MAX;
const BLOCK_ORDER: &[u8] =
    b"const|byte-lane j (8 slots at 8j)|limb half h (64 slots at 64h)|bit slot k < 8L|zero";

/// Whether `ck = c0 · 2^k` (two's-complement words of any lengths).
fn shifted(c0: &[u64], ck: &[u64], k: u32) -> bool {
    let sign = |w: &[u64]| if w.last().is_some_and(|x| x >> 63 == 1) { u64::MAX } else { 0 };
    let (s0, sk) = (sign(c0), sign(ck));
    if s0 != sk {
        return false;
    }
    let word = |w: &[u64], s: u64, i: usize| w.get(i).copied().unwrap_or(s);
    (0..c0.len().max(ck.len()) + 1).all(|i| {
        let carry = if k == 0 || i == 0 { 0 } else { word(c0, s0, i - 1) >> (64 - k) };
        (word(c0, s0, i) << k) | carry == word(ck, sk, i)
    })
}

/// Calls `f` with the nonzero terms `(integer column, entry)` of every row,
/// in row order and, within a row, in column order.
fn for_rows(mat: &CsrMatrix<IntegerTable>, mut f: impl FnMut(&[(usize, usize)])) {
    let coefs = mat.coefficients();
    let mut t = Vec::new();
    for r in mat.rows() {
        t.clear();
        t.extend(
            r.indices()
                .iter()
                .zip(r.entry_range())
                .filter(|&(_, e)| coefs[e].iter().any(|&w| w != 0))
                .map(|(&j, e)| (j, e)),
        );
        f(&t);
    }
}

/// Whether `terms[i..i + w]` read `c · Σ_k 2^k z_{j+k}` over consecutive
/// lift columns `j ≥ 1`.
fn run(terms: &[(usize, usize)], coefs: &IntegerTable, i: usize, w: usize) -> bool {
    let Some(g) = terms.get(i..i + w) else {
        return false;
    };
    let (j0, e0) = g[0];
    j0 >= 1
        && g.iter()
            .enumerate()
            .skip(1)
            .all(|(k, &(j, e))| j == j0 + k && shifted(&coefs[e0], &coefs[e], k as u32))
}

/// Runs of lift columns placed together: 64-bit limbs and bytes.
struct Words {
    /// `(first integer column, width)`.
    groups: Vec<(usize, usize)>,
    /// Group of each integer column (`NONE` outside every group).
    group_of: Vec<u32>,
}

impl Words {
    /// Groups from the runs the rows read; earlier starts win, overlapping
    /// candidates are dropped (their rows keep bit terms).
    fn find(mats: &[&CsrMatrix<IntegerTable>], columns: usize) -> Self {
        let (mut limbs, mut bytes) = (Vec::new(), Vec::new());
        for mat in mats {
            let coefs = mat.coefficients();
            for_rows(mat, |t| {
                let mut i = 0;
                while i < t.len() {
                    if run(t, coefs, i, LIMB_BITS) {
                        limbs.push(t[i].0);
                        i += LIMB_BITS;
                    } else if run(t, coefs, i, LANE_BITS) {
                        bytes.push(t[i].0);
                        i += LANE_BITS;
                    } else {
                        i += 1;
                    }
                }
            });
        }
        for v in [&mut limbs, &mut bytes] {
            v.sort_unstable();
            v.dedup();
        }
        let mut words = Self { groups: Vec::new(), group_of: vec![NONE; columns] };
        let mut free = 0;
        for s in limbs {
            if s >= free {
                words.push(s, LIMB_BITS);
                free = s + LIMB_BITS;
            }
        }
        for s in bytes {
            if words.group_of[s..s + LANE_BITS].iter().all(|&g| g == NONE) {
                words.push(s, LANE_BITS);
            }
        }
        words
    }

    fn push(&mut self, start: usize, width: usize) {
        let id = u32::try_from(self.groups.len()).expect("groups fit u32");
        self.groups.push((start, width));
        self.group_of[start..start + width].fill(id);
    }
}

/// A term of a compacted row: the lift column it starts at and its width
/// (`1` bit, a byte lane or a limb half; column 0 is the constant).
#[derive(Clone, Copy)]
struct Tok {
    col: u32,
    width: u8,
}

/// The rows of one matrix as compacted terms `(term, entry of its c)`.
struct Tokens {
    offsets: Vec<usize>,
    terms: Vec<(Tok, usize)>,
}

impl Tokens {
    fn new(mat: &CsrMatrix<IntegerTable>, words: &Words) -> Self {
        let coefs = mat.coefficients();
        let mut offsets = Vec::with_capacity(mat.row_count() + 1);
        let mut terms = Vec::new();
        offsets.push(0);
        for_rows(mat, |t| {
            let mut i = 0;
            while i < t.len() {
                let (j0, e0) = t[i];
                let mut width = 1;
                if let Some(&(s, w)) = words.groups.get(words.group_of[j0] as usize) {
                    if j0 == s && w == LIMB_BITS && run(t, coefs, i, LIMB_BITS) {
                        width = LIMB_BITS;
                    } else if (j0 - s) % LANE_BITS == 0 && run(t, coefs, i, LANE_BITS) {
                        width = LANE_BITS;
                    }
                }
                terms.push((Tok { col: j0 as u32, width: width as u8 }, e0));
                i += width;
            }
            offsets.push(terms.len());
        });
        Self { offsets, terms }
    }

    fn rows(&self) -> impl Iterator<Item = &[(Tok, usize)]> {
        self.offsets.windows(2).map(|w| &self.terms[w[0]..w[1]])
    }
}

/// Where every lift lives in `h`: positions `slot << gate_vars | gate`.
struct Placement {
    gate_vars: usize,
    selector_vars: usize,
    bit_lanes: usize,
    /// Position of each integer column inside its group.
    word_pos: Vec<u32>,
    /// Position of the bit copy of each integer column.
    bit_pos: Vec<u32>,
}

impl Placement {
    /// The smallest gate domain (at least [`MIN_GATE_VARS`]) holding the
    /// bit copies in the first `L` lanes, the limbs in gate halves and the
    /// bytes in free lanes.
    fn new(words: &Words, needs_bit: &[bool]) -> Result<Self, AvError> {
        let bits: Vec<usize> = (1..needs_bit.len()).filter(|&j| needs_bit[j]).collect();
        (MIN_GATE_VARS..=24)
            .find_map(|g| Self::fill(g, words, &bits, needs_bit.len()))
            .ok_or_else(|| err("the circuit does not fit 2^24 gates"))
    }

    fn fill(g: usize, words: &Words, bits: &[usize], columns: usize) -> Option<Self> {
        let gates = 1usize << g;
        let l = bits.len().div_ceil(LANE_BITS).div_ceil(gates).max(1);
        if l > LIMB_LANES {
            return None;
        }
        let pos = |gate: usize, slot: usize| ((slot << g) | gate) as u32;
        let mut used = vec![0u16; gates];
        let mut word_pos = vec![NONE; columns];
        let mut bit_pos = vec![NONE; columns];
        for (k, &j) in bits.iter().enumerate() {
            let lane = k / LANE_BITS;
            let (gate, lane) = (lane / l, lane % l);
            bit_pos[j] = pos(gate, lane * LANE_BITS + k % LANE_BITS);
            used[gate] |= 1 << lane;
        }
        let half_mask = |h: usize| (((1u32 << LIMB_LANES) - 1) << (h * LIMB_LANES)) as u16;
        let mut halves = (0..gates).map(|q| (q, 1)).chain((0..gates).map(|q| (q, 0)));
        let mut lanes = (0..gates).flat_map(|q| (0..LANES).map(move |j| (q, j)));
        for &(s, w) in &words.groups {
            let (gate, slot) = if w == LIMB_BITS {
                let (q, h) = halves.find(|&(q, h)| used[q] & half_mask(h) == 0)?;
                used[q] |= half_mask(h);
                (q, h * LIMB_BITS)
            } else {
                let (q, j) = lanes.find(|&(q, j)| used[q] & (1 << j) == 0)?;
                used[q] |= 1 << j;
                (q, j * LANE_BITS)
            };
            for k in 0..w {
                word_pos[s + k] = pos(gate, slot + k);
            }
        }
        let selector_vars = (BIT_CODE + LANE_BITS * l).next_power_of_two().trailing_zeros() as usize;
        Some(Self { gate_vars: g, selector_vars, bit_lanes: l, word_pos, bit_pos })
    }

    /// Spartan column of a term (block code `<< gate_vars | gate`).
    fn column(&self, t: Tok) -> usize {
        if t.col == 0 {
            return 0;
        }
        let (p, code) = match usize::from(t.width) {
            1 => {
                let p = self.bit_pos[t.col as usize] as usize;
                (p, BIT_CODE + (p >> self.gate_vars))
            }
            w => {
                let p = self.word_pos[t.col as usize] as usize;
                let slot = p >> self.gate_vars;
                (p, if w == LIMB_BITS { LIMB_CODE + slot / LIMB_BITS } else { BYTE_CODE + slot / LANE_BITS })
            }
        };
        (code << self.gate_vars) | (p & ((1 << self.gate_vars) - 1))
    }

    /// The `h` positions of integer column `j` (its word and its bit copy).
    fn positions(&self, j: usize) -> impl Iterator<Item = usize> + '_ {
        [self.word_pos[j], self.bit_pos[j]].into_iter().filter(|&p| p != NONE).map(|p| p as usize)
    }
}

/// Slot range of a block code (`None` for the constant and the padding).
fn block_range(code: usize, bit_lanes: usize) -> Option<SlotRange> {
    let range = |bit_slot_start, bit_count| Some(SlotRange { bit_slot_start, bit_count });
    match code {
        c if (BYTE_CODE..LIMB_CODE).contains(&c) => range((c - BYTE_CODE) * LANE_BITS, LANE_BITS),
        c if (LIMB_CODE..BIT_CODE).contains(&c) => range((c - LIMB_CODE) * LIMB_BITS, LIMB_BITS),
        c if (BIT_CODE..BIT_CODE + LANE_BITS * bit_lanes).contains(&c) => range(c - BIT_CODE, 1),
        _ => None,
    }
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
    /// Integer (`bitz`) witnesses: integer columns `1..=lifts` (`M` rows).
    pub lifts: usize,
    /// R1CS rows (circuit rows + the constant row).
    pub rows: usize,
    /// Rows with `A = 0` or `B = 0`.
    pub linear_rows: usize,
    /// Nonzeros of `A, B, C` (after compaction).
    pub nnz: [usize; 3],
    /// Gate bits; every gate holds `2^SLOT_VARS` bit slots of `h`.
    pub gate_vars: usize,
    /// Block selector bits (see [`block_range`]).
    pub selector_vars: usize,
    /// `L`: byte lanes with bit views (bit slots `0..8L`).
    pub bit_lanes: usize,
    /// Placed groups: `[64-bit limbs, bytes]`.
    pub words: [usize; 2],
    /// Lifts with a bit copy (the constant copy of `f[0]` included).
    pub bit_copies: usize,
    pub f_layout: IntegerMatrixLayout,
    pub h_layout: IntegerMatrixLayout,
    /// `h ← f` over F2 (statement-independent).
    pub map: PreparedVirtualMap,
    pub(crate) skeleton: ConstraintMatricesSkeleton<SpartanBitzField, AvCoefficient>,
    /// `⌈log2⌉` bound on `|A z ∘ B z − C z|` over the assignments the
    /// blocks allow (bits, bytes, 64-bit limbs).
    pub defect_bits: u32,
    pub index_bytes: Vec<u8>,
}

/// Bit length of `sum |c| · |z|` over a row from `(max magnitude bits,
/// nonzero count)`, bounded by `max bits + ⌈log2 count⌉`.
fn norm_bits((max, len): (u32, usize)) -> u32 {
    if len == 0 {
        return 0;
    }
    max + usize::BITS - (len - 1).leading_zeros()
}

/// The map `h ← f` as a CSC matrix: column `j` of `f` lists the `h` cells
/// whose `M` row contains `j` (every position of lift `i`, the cells of
/// `M` row `i`), plus the bit copy of `f[0]` (integer column `lifts + 1`).
fn map_csc(
    mm: &CsrMatrix<ImplicitOnes>,
    h: &IntegerMatrixLayout,
    pl: &Placement,
    lifts: usize,
    f_cells: usize,
) -> Result<CscMatrix<ImplicitOnes>, AvError> {
    let g = pl.gate_vars;
    let mut offsets = vec![0usize; f_cells + 1];
    for (i, row) in mm.rows().enumerate().skip(1) {
        let copies = pl.positions(i).count();
        for &j in row.indices() {
            offsets[j + 1] += copies;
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
        for p in pl.positions(i) {
            let cell = position_cell(h, g, p);
            for &j in row.indices() {
                indices[fill[j]] = cell;
                fill[j] += 1;
            }
        }
    }
    indices[fill[0]] = position_cell(h, g, pl.bit_pos[lifts + 1] as usize);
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

/// The compacted rows of an integer CSR matrix as a CSC matrix over the
/// Spartan columns, appending `extra` as one more row; returns per-row
/// `(max magnitude bits of c · z, nonzeros)` (`z` below `2^width`).
#[allow(clippy::type_complexity)]
fn transpose(
    mat: &CsrMatrix<IntegerTable>,
    toks: &Tokens,
    pl: &Placement,
    columns: usize,
    extra: &[(usize, AvCoefficient)],
    cache: &mut HashMap<Box<[u64]>, AvCoefficient>,
) -> Result<(CscMatrix<Box<[AvCoefficient]>>, Vec<(u32, usize)>), AvError> {
    let coefs = mat.coefficients();
    let mut offsets = vec![0usize; columns + 1];
    for &(t, _) in &toks.terms {
        offsets[pl.column(t) + 1] += 1;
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
    let mut put = |r: usize, j: usize, c: AvCoefficient, width: u32, st: &mut (u32, usize)| {
        st.0 = st.0.max(c.magnitude_bits() + width);
        st.1 += 1;
        indices[fill[j]] = r;
        values[fill[j]] = c;
        fill[j] += 1;
    };
    for (r, row) in toks.rows().enumerate() {
        let mut st = (0u32, 0usize);
        for &(t, e) in row {
            let width = if t.width == 1 { 0 } else { u32::from(t.width) };
            put(r, pl.column(t), coefficient(&coefs[e], cache), width, &mut st);
        }
        stats.push(st);
    }
    let mut st = (0u32, 0usize);
    for (j, c) in extra {
        put(mat.row_count(), *j, c.clone(), 0, &mut st);
    }
    stats.push(st);
    drop(fill);
    let m = CscMatrix::try_from_parts(mat.row_count() + 1, offsets, indices, values.into_boxed_slice())
        .map_err(err)?;
    Ok((m, stats))
}

impl CompiledCircuit {
    /// Generates and prepares the matrices and the base map (once per index).
    ///
    /// Runs of lifts that the rows read as `c · Σ_k 2^k z_{j+k}` are placed
    /// as one byte lane or one 64-bit limb half of a gate, so the row reads
    /// them through one byte / limb block column (the bit slots of a gate
    /// are shared by overlapping blocks). Lifts a row reads alone also get
    /// a bit copy: another `h` position with the same `M` row, hence the
    /// same value, so nothing more is committed or constrained.
    pub fn compile(c: &dyn AvCircuit) -> Result<Self, AvError> {
        let mut g = ConstraintGenerator::new(c.input_bits());
        let inputs: Vec<_> = (0..c.input_bits()).map(|i| g.input(i)).collect();
        c.build_constraints(&mut g, &inputs);
        let m = g.into_matrices();
        drop(inputs);
        let bool_witness = m.m.column_count() - 1;
        let lifts = m.m.row_count() - 1;
        let f_bits = MIN_SOURCE_BITS.max((bool_witness + 1).next_power_of_two().trailing_zeros() as usize);
        let f_layout = layout(f_bits);
        // Partial moves: each matrix is dropped once transposed (peak memory).
        let (mm, ma, mb, mc) = (m.m, m.a, m.b, m.c);

        // Integer columns 0 (constant), 1..=lifts, and lifts + 1: the bit
        // copy of f[0] that the constant row reads.
        let columns_z = lifts + 2;
        let words = Words::find(&[&ma, &mb, &mc], columns_z);
        let toks = [Tokens::new(&ma, &words), Tokens::new(&mb, &words), Tokens::new(&mc, &words)];
        let mut needs_bit = vec![false; columns_z];
        for &(t, _) in toks.iter().flat_map(|t| &t.terms) {
            if t.width == 1 && t.col != 0 {
                needs_bit[t.col as usize] = true;
            }
        }
        needs_bit[lifts + 1] = true;
        let pl = Placement::new(&words, &needs_bit)?;
        let h_layout = layout(pl.gate_vars + SLOT_VARS);

        let csc = map_csc(&mm, &h_layout, &pl, lifts, 1 << f_bits)?;
        drop(mm);
        let map = PreparedVirtualMap::from_implicit(csc).map_err(err)?;

        // Constant row `r`: (bit copy of f[0]) − 1 = 0.
        let columns = 1usize << (pl.gate_vars + pl.selector_vars);
        let r = ma.row_count();
        let mut cache = HashMap::new();
        let [ta, tb, tc] = toks;
        let (a, sa) = transpose(&ma, &ta, &pl, columns, &[], &mut cache)?;
        drop((ma, ta));
        let (b, sb) = transpose(&mb, &tb, &pl, columns, &[], &mut cache)?;
        drop((mb, tb));
        let one_copy = pl.column(Tok { col: (lifts + 1) as u32, width: 1 });
        let constant_row = [(0, AvCoefficient::Small(-1)), (one_copy, AvCoefficient::Small(1))];
        let (cc, sc) = transpose(&mc, &tc, &pl, columns, &constant_row, &mut cache)?;
        drop((mc, tc));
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
        let limbs = words.groups.iter().filter(|g| g.1 == LIMB_BITS).count();
        Ok(Self {
            input_bits: c.input_bits(),
            public_bits: c.public_bits(),
            bool_witness,
            lifts,
            rows: r + 1,
            linear_rows,
            nnz,
            gate_vars: pl.gate_vars,
            selector_vars: pl.selector_vars,
            bit_lanes: pl.bit_lanes,
            words: [limbs, words.groups.len() - limbs],
            bit_copies: needs_bit.iter().filter(|&&b| b).count(),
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

    /// Bit positions of `h` (`2^(gate_vars + SLOT_VARS)`).
    pub fn positions(&self) -> usize {
        1usize << (self.gate_vars + SLOT_VARS)
    }

    /// Spartan columns (`2^(selector_vars + gate_vars)`).
    pub fn spartan_columns(&self) -> usize {
        1usize << (self.selector_vars + self.gate_vars)
    }

    /// Slot range of a block code.
    pub fn block(&self, code: usize) -> Option<SlotRange> {
        block_range(code, self.bit_lanes)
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
            || c.h_layout.row_vars + c.h_layout.col_vars != c.gate_vars + SLOT_VARS
            || c.h_layout.col_vars > c.gate_vars
            || BIT_CODE + LANE_BITS * c.bit_lanes > 1 << c.selector_vars
            || c.bit_lanes > LIMB_LANES
        {
            return Err(ProtocolError::InvalidBitzParameters);
        }
        Ok(())
    }

    fn block_table(&self) -> BlockTable {
        let s = self.circuit.selector_vars;
        let blocks = (0..1usize << s).map(|code| self.circuit.block(code)).collect();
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
                SLOT_VARS,
                c.bit_lanes,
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
        let c = &self.circuit;
        let g = c.gate_vars;
        let residue: Vec<u128> = (0..1u64 << LANE_BITS).map(|v| config.native_residue(v)).collect();
        let mut assignment = vec![residue[0]; c.spartan_columns()];
        assignment[0] = config.one_raw();
        // Every block column is its slot range read with little-endian
        // weights (the reconstruction the opening checks).
        for code in 1..1usize << c.selector_vars {
            let Some(r) = c.block(code) else { continue };
            for q in 0..1usize << g {
                let v = (0..r.bit_count).fold(0u64, |v, k| {
                    v | (u64::from(w.h_bits[((r.bit_slot_start + k) << g) | q]) << k)
                });
                assignment[(code << g) | q] =
                    if r.bit_count <= LANE_BITS { residue[v as usize] } else { config.native_residue(v) };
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
