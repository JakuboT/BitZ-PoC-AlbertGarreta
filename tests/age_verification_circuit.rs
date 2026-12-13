#![cfg(feature = "age-verification")]
//! Satisfiability / tamper tests and layout statistics of the age-verification
//! circuits (gadgets in `age_verification::gadgets`, composites in
//! `age_verification::circuit`).  Run with `--nocapture` for the stats tables.

use std::iter::Sum;
use std::ops::{Add, AddAssign, Mul, Neg, Sub, SubAssign};
use std::panic::{AssertUnwindSafe, catch_unwind};

use bitz::piop::spartan::age_verification::{
    circuit::*,
    gadgets::window::window_cost,
    reference::*,
    vectors::{MdocAgeVector, ValidUntilVector, load_mdoc_age, load_valid_until, parse_iso_unix},
};
use circuit::constraints::ConstraintGenerator;
use circuit::stats::Dummy;
use circuit::witgen::{ProductWitgen, Witgen};
use circuit::{Circuit, HintResult, PackedBits, ScalarBits, WitnessContext};
use num_bigint::BigInt;
use num_traits::Zero;

const PERIOD: u64 = 1 << 40;

fn data(name: &str) -> String {
    format!("{}/tests/data/longfellow/{name}", env!("CARGO_MANIFEST_DIR"))
}

fn mdoc_vectors() -> Vec<MdocAgeVector> {
    load_mdoc_age(data("mdoc_age_vectors.txt")).unwrap()
}

fn vu_vectors() -> Vec<ValidUntilVector> {
    load_valid_until(data("valid_until_vectors.txt")).unwrap()
}

// ------------------------------------------------------------ checking

fn stored(words: &[u64]) -> BigInt {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    BigInt::from_signed_bytes_le(&bytes)
}

/// Runs witness generation (hints computed honestly from `inputs`) and checks
/// every rank-1 row exactly over Z.  A panicking hint counts as rejection.
fn witgen_ok(inputs: &[bool], build: impl Fn(&mut ProductWitgen, &[bool])) -> Result<(), String> {
    let res = catch_unwind(AssertUnwindSafe(|| {
        let mut w = ProductWitgen::with_inputs(inputs);
        build(&mut w, inputs);
        let p = w.products();
        for (row, ((a, b), c)) in p.a_mw.iter().zip(p.b_mw.iter()).zip(p.c_mw.iter()).enumerate() {
            if stored(a) * stored(b) != stored(c) {
                return Err(format!("row {row} unsatisfied"));
            }
        }
        Ok(())
    }));
    res.unwrap_or_else(|_| Err("hint panicked".into()))
}

/// Builds the sparse matrices and checks the Witgen witness against them.
fn matrices_ok(
    inputs: &[bool],
    gen_build: impl Fn(&mut ConstraintGenerator, &[<ConstraintGenerator as Circuit>::Bool]),
    wit_build: impl Fn(&mut Witgen, &[bool]),
) -> Result<(), String> {
    let mut g = ConstraintGenerator::new(inputs.len());
    let sym: Vec<_> = (0..inputs.len()).map(|i| g.input(i)).collect();
    gen_build(&mut g, &sym);
    let m = g.into_matrices();
    let mut w = Witgen::with_inputs(inputs);
    wit_build(&mut w, inputs);
    m.check_witness(w.witness()).map_err(|e| e.to_string())
}

// ------------------------------------------------------------ stats backend

/// Z placeholder tracking whether an expression is the literal zero.
#[derive(Clone, Copy, Debug)]
struct Zt(bool);
impl Zero for Zt {
    fn zero() -> Self {
        Zt(true)
    }
    fn is_zero(&self) -> bool {
        self.0
    }
}
impl From<Dummy> for Zt {
    fn from(_: Dummy) -> Self {
        Zt(false)
    }
}
impl Add for Zt {
    type Output = Self;
    fn add(self, r: Self) -> Self {
        Zt(self.0 && r.0)
    }
}
impl AddAssign for Zt {
    fn add_assign(&mut self, r: Self) {
        self.0 &= r.0;
    }
}
impl Sub for Zt {
    type Output = Self;
    fn sub(self, r: Self) -> Self {
        Zt(self.0 && r.0)
    }
}
impl SubAssign for Zt {
    fn sub_assign(&mut self, r: Self) {
        self.0 &= r.0;
    }
}
impl Neg for Zt {
    type Output = Self;
    fn neg(self) -> Self {
        self
    }
}
impl Mul<Dummy> for Zt {
    type Output = Self;
    fn mul(self, _: Dummy) -> Self {
        self
    }
}
impl Sum for Zt {
    fn sum<I: Iterator<Item = Self>>(i: I) -> Self {
        i.fold(Zt(true), Add::add)
    }
}

/// Counts Boolean witnesses, lifts and linear (`a = 0` or `b = 0`) vs.
/// rank-1 rows.
#[derive(Clone, Copy, Debug, Default)]
struct RowStats {
    bits: usize,
    bitz: usize,
    lin: usize,
    nonlin: usize,
}

impl Circuit for RowStats {
    type Bool = Dummy;
    type Coefficient<const L: usize> = Dummy;
    type Z<const L: usize> = Zt;
    fn xor(&mut self, _: Dummy, _: Dummy) -> Dummy {
        Dummy
    }
    fn hint<const L: usize, const N: usize, const M: usize, H>(&mut self, _: H) -> ScalarBits<Dummy, N>
    where
        H: Fn(&dyn WitnessContext<Zt, Dummy, Dummy>) -> HintResult<PackedBits<N, M>>
            + Send
            + Sync
            + 'static,
    {
        self.bits += N;
        ScalarBits([Dummy; N])
    }
    fn bitz<const L: usize>(&mut self, _: Dummy) -> Zt {
        self.bitz += 1;
        Zt(false)
    }
    fn bitz_unsigned<const L: usize, const N: usize, const M: usize, const LOW: usize>(
        &mut self,
        _: &ScalarBits<Dummy, N>,
    ) -> (Zt, Zt) {
        self.bitz += N;
        (Zt(false), Zt(false))
    }
    fn assert_r1c<const L: usize>(&mut self, a: Zt, b: Zt, _: Zt) {
        if a.0 || b.0 {
            self.lin += 1;
        } else {
            self.nonlin += 1;
        }
    }
    fn sign_extend_z<const F: usize, const T: usize>(&mut self, v: Zt) -> Zt {
        v
    }
}

fn print_sections(title: &str, inputs: usize, sections: &[(&'static str, RowStats)]) {
    eprintln!("== {title}: {inputs} input bits");
    eprintln!("{:<14} {:>9} {:>9} {:>7} {:>7}", "section", "hint bits", "bitz", "lin", "rank1");
    let mut prev = RowStats::default();
    for (name, s) in sections {
        eprintln!(
            "{:<14} {:>9} {:>9} {:>7} {:>7}",
            name,
            s.bits - prev.bits,
            s.bitz - prev.bitz,
            s.lin - prev.lin,
            s.nonlin - prev.nonlin
        );
        prev = *s;
    }
    eprintln!(
        "{:<14} {:>9} {:>9} {:>7} {:>7}",
        "TOTAL", prev.bits, prev.bitz, prev.lin, prev.nonlin
    );
}

// ------------------------------------------------------------ validUntil

fn vu_setup(v: &ValidUntilVector) -> (ValidUntilIndex, ValidUntilStatement, ValidUntilWitness) {
    let i = ValidUntilIndex { m: v.mso.len(), prefix: VALID_UNTIL_PREFIX.to_vec() };
    let x = ValidUntilStatement {
        validity_period: PERIOD,
        current_unix_time: parse_iso_unix(&v.now).unwrap() as u64,
    };
    let w = generate_valid_until_witness(&i, &v.mso, v.off_valid_until).unwrap();
    (i, x, w)
}

fn vu_ok(i: &ValidUntilIndex, x: &ValidUntilStatement, w: &ValidUntilWitness) -> Result<(), String> {
    let inputs = valid_until_inputs(i, x, w);
    witgen_ok(&inputs, |cs, inp| valid_until_circuit(cs, i, inp))
}

#[test]
fn valid_until_vectors_match_reference() {
    for v in &vu_vectors() {
        let (i, x, w) = vu_setup(v);
        let expected = check_valid_until(&i, &x, &w).is_ok();
        assert_eq!(expected, v.now_le_valid_until);
        assert_eq!(vu_ok(&i, &x, &w).is_ok(), expected, "idx {}", v.idx);
    }
}

#[test]
fn valid_until_matrices_accept_honest_witness() {
    let vs = vu_vectors();
    let v = vs.iter().find(|v| v.now_le_valid_until).unwrap();
    let (i, x, w) = vu_setup(v);
    let inputs = valid_until_inputs(&i, &x, &w);
    matrices_ok(&inputs, |g, s| valid_until_circuit(g, &i, s), |cs, inp| valid_until_circuit(cs, &i, inp))
        .unwrap();
    // A flipped MSO bit in a separator of the window is rejected.
    let mut bad = inputs.clone();
    let l = ValidUntilLayout::new(&i);
    bad[l.mso() + 8 * (w.addr0 + VALID_UNTIL_PREFIX.len() + 2 + 4) + 7] ^= true;
    assert!(
        matrices_ok(&bad, |g, s| valid_until_circuit(g, &i, s), |cs, inp| valid_until_circuit(cs, &i, inp))
            .is_err()
    );
}

#[test]
fn valid_until_tamper() {
    let vs = vu_vectors();
    let v = vs.iter().find(|v| v.now_le_valid_until).unwrap();
    let (i, x, w) = vu_setup(v);
    assert_eq!(vu_ok(&i, &x, &w), Ok(()));
    let date = w.addr0 + VALID_UNTIL_PREFIX.len() + 2;
    let unix = parse_iso_unix(&v.valid_until).unwrap() as u64;
    let mut cases: Vec<(&str, ValidUntilStatement, ValidUntilWitness)> = Vec::new();
    // non-digit in the year
    let mut t = w.clone();
    t.mso[date + 2] = b'a';
    cases.push(("digit", x, t));
    // digit > 9 with high nibble 0x3
    let mut t = w.clone();
    t.mso[date + 3] = 0x3c;
    cases.push(("digit>9", x, t));
    // month 13 / 00
    let mut t = w.clone();
    t.mso[date + 5..date + 7].copy_from_slice(b"13");
    cases.push(("month13", x, t));
    let mut t = w.clone();
    t.mso[date + 5..date + 7].copy_from_slice(b"00");
    cases.push(("month00", x, t));
    // separator
    let mut t = w.clone();
    t.mso[date + 10] = b' ';
    cases.push(("separator", x, t));
    // year 1999 (< 2000)
    let mut t = w.clone();
    t.mso[date..date + 4].copy_from_slice(b"1999");
    cases.push(("year1999", ValidUntilStatement { current_unix_time: 0, validity_period: u64::MAX }, t));
    // now after validUntil / exactly period away
    cases.push(("now>vu", ValidUntilStatement { current_unix_time: unix + 1, ..x }, w.clone()));
    cases.push((
        "period",
        ValidUntilStatement { current_unix_time: x.current_unix_time, validity_period: unix - x.current_unix_time },
        w.clone(),
    ));
    // offset shifted
    let mut t = w.clone();
    t.addr0 += 1;
    cases.push(("offset", x, t));
    for (name, x, t) in &cases {
        assert!(check_valid_until(&i, x, t).is_err(), "{name}: reference accepts");
        assert!(vu_ok(&i, x, t).is_err(), "{name}: circuit accepts");
    }
    // boundary: UNIX - now = period - 1 is accepted, = 0 accepted
    let ok1 = ValidUntilStatement { current_unix_time: x.current_unix_time, validity_period: unix - x.current_unix_time + 1 };
    assert_eq!(vu_ok(&i, &ok1, &w), Ok(()));
    let ok2 = ValidUntilStatement { current_unix_time: unix, validity_period: 1 };
    assert_eq!(vu_ok(&i, &ok2, &w), Ok(()));
}

#[test]
fn valid_until_stats() {
    let v = &vu_vectors()[0];
    let (i, _, _) = vu_setup(v);
    let l = ValidUntilLayout::new(&i);
    let mut s = RowStats::default();
    let mut sections = Vec::new();
    let inputs = vec![Dummy; l.input_bits()];
    valid_until_circuit_with_hook(&mut s, &i, &inputs, &mut |name, cs: &RowStats| sections.push((name, *cs)));
    print_sections(&format!("validUntil m={}", i.m), l.input_bits(), &sections);
    let (rows, bytes) = window_cost(i.m, l.offset_bits, l.window_len);
    eprintln!("window: {rows} rank-1 rows, {bytes} hinted bytes");
    assert!(s.nonlin <= rows + 1);
}

// ------------------------------------------------------------ mdoc age

fn mdoc_setup(v: &MdocAgeVector) -> (MdocAgeIndex, MdocAgeStatement, MdocAgeWitness) {
    let i = MdocAgeIndex::from_vector(v);
    let x = MdocAgeStatement::from_vector(v, PERIOD).unwrap();
    let w = generate_mdoc_age_witness(&i, v).unwrap();
    (i, x, w)
}

fn mdoc_ok(i: &MdocAgeIndex, x: &MdocAgeStatement, w: &MdocAgeWitness) -> Result<(), String> {
    let inputs = mdoc_age_inputs(i, x, w);
    witgen_ok(&inputs, |cs, inp| mdoc_age_circuit(cs, i, inp))
}

#[test]
fn mdoc_age_vectors_satisfy() {
    circuit::p256::prepare();
    for v in &mdoc_vectors() {
        let (i, x, w) = mdoc_setup(v);
        assert_eq!(check_mdoc_age(&i, &x, &w), Ok(()), "reference idx {}", v.idx);
        assert_eq!(mdoc_ok(&i, &x, &w), Ok(()), "circuit idx {}", v.idx);
    }
}

#[test]
fn mdoc_age_tamper() {
    circuit::p256::prepare();
    let vs = mdoc_vectors();
    let (i, x, w) = mdoc_setup(&vs[0]);
    let date = w.addr[0] + VALID_UNTIL_PREFIX.len() + 2;
    let vu_unix = parse_iso_unix(std::str::from_utf8(&w.mso_buf[date..date + 20]).unwrap()).unwrap() as u64;
    let mut cases: Vec<(&str, MdocAgeStatement, MdocAgeWitness)> = Vec::new();
    let mut t = w.clone();
    t.mso_buf[date + 3] ^= 1;
    cases.push(("date byte", x.clone(), t));
    cases.push(("now>vu", MdocAgeStatement { current_unix_time: vu_unix + 1, ..x.clone() }, w.clone()));
    let mut t = w.clone();
    t.addr[0] += 1;
    cases.push(("offset vu", x.clone(), t));
    let mut t = w.clone();
    t.addr[1] -= 1;
    cases.push(("offset dk", x.clone(), t));
    let mut t = w.clone();
    t.addr[2] = w.m - (i.digest_id_len + 34) + 1;
    cases.push(("window beyond m", x.clone(), t));
    let mut t = w.clone();
    t.m -= 1;
    cases.push(("m", x.clone(), t));
    let mut t = w.clone();
    t.mso_buf[w.m] = 0;
    cases.push(("padding 0x80", x.clone(), t));
    let mut t = w.clone();
    let end = (w.m + 9).div_ceil(64) * 64;
    t.mso_buf[end - 1] ^= 8;
    cases.push(("length", x.clone(), t));
    let mut t = w.clone();
    t.mso_buf[w.m + 1] = 1;
    cases.push(("padding zero", x.clone(), t));
    let mut t = w.clone();
    t.salt[0] ^= 1;
    cases.push(("salt", x.clone(), t));
    // (digestID is not a separate circuit witness: the element reads it from
    // the MSO digest window, so equality holds by wiring.)
    let mut t = w.clone();
    t.issuer_sig.rs[63] ^= 1;
    cases.push(("issuer sig", x.clone(), t));
    let mut t = w.clone();
    t.issuer_sig.r_inv[31] ^= 1;
    cases.push(("inverse", x.clone(), t));
    let mut t = w.clone();
    t.challenge_sig = w.issuer_sig;
    cases.push(("device sig", x.clone(), t));
    let mut x2 = x.clone();
    x2.verifier_challenge[0] ^= 1;
    cases.push(("challenge", x2, w.clone()));
    let mut x2 = x.clone();
    x2.issuer_pk.0[31] ^= 1;
    cases.push(("issuer key", x2, w.clone()));
    let mut t = w.clone();
    t.mso_buf[vs[0].off_dk_x] ^= 1;
    cases.push(("device key", x.clone(), t));
    for (name, x, t) in &cases {
        let r = check_mdoc_age(&i, x, t);
        assert!(r.is_err(), "{name}: reference accepts");
        let c = mdoc_ok(&i, x, t);
        eprintln!("{name:<16} reference {r:?}, circuit {c:?}");
        assert!(c.is_err(), "{name}: circuit accepts");
    }
}

#[test]
#[ignore = "builds the full sparse matrices (~1 GB); run explicitly"]
fn mdoc_age_matrices_accept_honest_witness() {
    circuit::p256::prepare();
    let (i, x, w) = mdoc_setup(&mdoc_vectors()[0]);
    let inputs = mdoc_age_inputs(&i, &x, &w);
    matrices_ok(&inputs, |g, s| mdoc_age_circuit(g, &i, s), |cs, inp| mdoc_age_circuit(cs, &i, inp)).unwrap();
}

#[test]
fn mdoc_age_stats() {
    let vs = mdoc_vectors();
    let i = MdocAgeIndex::from_vector(&vs[0]);
    let l = MdocAgeLayout::new(&i);
    let mut s = RowStats::default();
    let mut sections = Vec::new();
    let inputs = vec![Dummy; l.input_bits()];
    mdoc_age_circuit_with_hook(&mut s, &i, &inputs, &mut |name, cs: &RowStats| sections.push((name, *cs)));
    print_sections(&format!("mdoc-age msoMaxLen={}", i.mso_max_len), l.input_bits(), &sections);
    for len in l.window_len {
        let (rows, bytes) = window_cost(l.buf_len, l.offset_bits, len);
        eprintln!("window len {len}: {rows} rank-1 rows, {bytes} hinted bytes");
    }
}

// ------------------------------------------------------------ sha_pad alone

/// `sha_pad` without the signature: honest buffers give SHA-256(mso) and
/// padding tampers violate its own rows.
#[test]
fn sha_pad_gadget() {
    use bitz::piop::spartan::age_verification::gadgets::{
        Bytes, NonNegSum,
        sha_pad::{M_BITS, sha_pad},
    };
    use sha2::{Digest, Sha256};
    const NB: usize = 3;
    let max_len = NB * 64 - 9;
    let build = |cs: &mut ProductWitgen, inp: &[bool]| -> Vec<bool> {
        let buf = Bytes::lift(cs, inp[M_BITS..].to_vec());
        let mut acc = NonNegSum::default();
        let out = sha_pad(cs, &mut acc, &buf, &inp[..M_BITS], max_len);
        acc.finish(cs);
        out.digest
    };
    let padded = |msg: &[u8]| -> Vec<u8> {
        let m = msg.len();
        let mut buf = vec![0xa5u8; NB * 64];
        buf[..m].copy_from_slice(msg);
        let end = (m + 9).div_ceil(64) * 64;
        buf[m..end].fill(0);
        buf[m] = 0x80;
        buf[end - 8..end].copy_from_slice(&(8 * m as u64).to_be_bytes());
        buf
    };
    let inputs = |m: usize, buf: &[u8]| {
        let mut v = le_bits(m as u64, M_BITS);
        v.extend(stream_bits(buf));
        v
    };
    for m in [1, 55, 56, 63, 64, 119, 120, max_len] {
        let msg: Vec<u8> = (0..m).map(|j| (j * 7 + 3) as u8).collect();
        let buf = padded(&msg);
        let inp = inputs(m, &buf);
        let digest = std::cell::RefCell::new(Vec::new());
        witgen_ok(&inp, |cs, i| *digest.borrow_mut() = build(cs, i)).unwrap();
        let want: [u8; 32] = Sha256::digest(&msg).into();
        assert_eq!(digest.into_inner(), stream_bits(&want), "m = {m}");
        // tampers: marker, zero zone, length, wrong m
        let end = (m + 9).div_ceil(64) * 64;
        let mut bad = buf.clone();
        bad[m] = 0x81;
        assert!(witgen_ok(&inputs(m, &bad), |cs, i| drop(build(cs, i))).is_err(), "marker m={m}");
        if m + 1 < end - 8 {
            let mut bad = buf.clone();
            bad[m + 1] = 0x01;
            assert!(witgen_ok(&inputs(m, &bad), |cs, i| drop(build(cs, i))).is_err(), "zero m={m}");
        }
        let mut bad = buf.clone();
        bad[end - 2] ^= 0x40;
        assert!(witgen_ok(&inputs(m, &bad), |cs, i| drop(build(cs, i))).is_err(), "length m={m}");
        assert!(witgen_ok(&inputs(m - 1, &buf), |cs, i| drop(build(cs, i))).is_err(), "m-1 m={m}");
    }
    // m beyond max_len
    let buf = padded(&[0; 10]);
    assert!(witgen_ok(&inputs(max_len + 1, &buf), |cs, i| drop(build(cs, i))).is_err());
}
