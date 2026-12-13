//! Circuit gadgets of the age-verification relations, generic over
//! [`circuit::Circuit`].
//!
//! Conventions
//! * Byte strings are [`Bytes`]: 8 Boolean witnesses per byte in stream order
//!   (MSB first, `bits(b)` of the PDF), plus the Z lift of every bit.  Bits are
//!   lifted LSB first, so the 128 consecutive `bitz` columns of an aligned
//!   16-byte group form one little-endian 128-bit "word variable"
//!   `W = sum_t 256^t byte_t` ([`Bytes::group`]); T4 can map such a group to a
//!   single Spartan variable (`BlockTable` block with `bit_count = 128`).
//! * Bit-level conjunctions use the identity `2 (x AND y) = x + y - (x XOR y)`:
//!   with free F2 XORs, `x AND y = 0` is a *linear* condition.  Many
//!   non-negative conditions are summed into one linear row ([`NonNegSum`]).
//! * Rows are linear when `a = b = 0` (`c = 0` asserted), otherwise rank-1.

pub mod date;
pub mod element;
pub mod sha_pad;
pub mod window;

use std::sync::Arc;

use circuit::{BoolRepresentation, Circuit, PackedBits};
use num_traits::Zero;

/// Limb width of small integer rows (values well below `2^62`).
pub const SL: usize = 1;
/// Limb width of rows over 128-bit word variables or 64-bit public inputs.
pub const WL: usize = 3;

/// Small Z witness.
pub type ZS<CS> = <CS as Circuit>::Z<SL>;
/// Wide Z witness.
pub type ZW<CS> = <CS as Circuit>::Z<WL>;

/// Coefficient `v` (possibly negative) at the small width.
pub fn ks<CS: Circuit>(v: i64) -> CS::Coefficient<SL> {
    let c = CS::Coefficient::<SL>::from(v.unsigned_abs());
    if v < 0 { -c } else { c }
}

/// Coefficient `v` at the wide width.
pub fn kw<CS: Circuit>(v: i64) -> CS::Coefficient<WL> {
    let c = CS::Coefficient::<WL>::from(v.unsigned_abs());
    if v < 0 { -c } else { c }
}

/// Coefficient `2^e` (`e < 128`) at the wide width.
pub fn pow2_w<CS: Circuit>(e: usize) -> CS::Coefficient<WL> {
    assert!(e < 128);
    let mut w = [0u64; 2];
    w[e / 64] = 1 << (e % 64);
    CS::coefficient_from_le_words::<WL>(&w)
}

/// Constant small Z.
pub fn cs_<CS: Circuit>(v: i64) -> ZS<CS> {
    ZS::<CS>::from(ks::<CS>(v))
}

/// Constant wide Z.
pub fn cw<CS: Circuit>(v: i64) -> ZW<CS> {
    ZW::<CS>::from(kw::<CS>(v))
}

/// Linear row `value = 0` at the small width.
pub fn assert_zero_s<CS: Circuit>(cs: &mut CS, value: ZS<CS>) {
    cs.assert_r1c::<SL>(ZS::<CS>::zero(), ZS::<CS>::zero(), value);
}

/// Linear row `value = 0` at the wide width.
pub fn assert_zero_w<CS: Circuit>(cs: &mut CS, value: ZW<CS>) {
    cs.assert_r1c::<WL>(ZW::<CS>::zero(), ZW::<CS>::zero(), value);
}

/// Lifts a Boolean expression (one integer witness column).
pub fn lift<CS: Circuit>(cs: &mut CS, b: &CS::Bool) -> ZS<CS> {
    cs.bitz::<SL>(b.clone())
}

/// Lifts little-endian bits and returns `sum 2^i b_i` (small width, `< 63` bits).
pub fn lift_uint<CS: Circuit>(cs: &mut CS, bits_le: &[CS::Bool]) -> ZS<CS> {
    assert!(bits_le.len() < 63);
    bits_le
        .iter()
        .enumerate()
        .fold(ZS::<CS>::zero(), |acc, (i, b)| acc + lift(cs, b) * ks::<CS>(1 << i))
}

/// Lifts little-endian bits and returns `sum 2^i b_i` at the wide width.
pub fn lift_uint_w<CS: Circuit>(cs: &mut CS, bits_le: &[CS::Bool]) -> ZW<CS> {
    assert!(bits_le.len() < 128);
    bits_le.iter().enumerate().fold(ZW::<CS>::zero(), |acc, (i, b)| {
        let z = lift(cs, b);
        acc + cs.sign_extend_z::<SL, WL>(z) * pow2_w::<CS>(i)
    })
}

/// Unpacks evaluated stream-order bits into bytes.
pub fn pack_bytes(bits: &[bool]) -> Vec<u8> {
    bits.chunks(8)
        .map(|c| c.iter().fold(0u8, |a, &b| (a << 1) | u8::from(b)))
        .collect()
}

/// Little-endian bits of `v` as integer.
pub fn le_value(bits: &[bool]) -> u64 {
    bits.iter().rev().fold(0u64, |a, &b| (a << 1) | u64::from(b))
}

/// Evaluated dependency values passed to a hint.
pub type HintFn = dyn Fn(&[bool]) -> u64 + Send + Sync;

/// Allocates one byte whose value `f(deps)` is computed at witness generation.
/// Returns its bits in stream order (MSB first).
pub fn hint_byte<CS, F>(cs: &mut CS, deps: Vec<CS::Bool>, f: F) -> [CS::Bool; 8]
where
    CS: Circuit,
    F: Fn(&[bool]) -> u8 + Send + Sync + 'static,
{
    let r = cs.hint::<SL, 8, 1, _>(move |ctx| {
        let v: Vec<bool> = deps.iter().map(|b| ctx.eval_bool(b)).collect();
        Ok(PackedBits::from_u64(u64::from(f(&v))))
    });
    std::array::from_fn(|k| r.bit(7 - k))
}

/// Allocates `nbits <= 64` little-endian bits of `f(deps)` (one hint per bit;
/// hints never fail, wrong values just violate a constraint).
pub fn hint_uint<CS: Circuit>(
    cs: &mut CS,
    nbits: usize,
    deps: &Arc<Vec<CS::Bool>>,
    f: &Arc<HintFn>,
) -> Vec<CS::Bool> {
    assert!(nbits <= 64);
    (0..nbits)
        .map(|i| {
            let (deps, f) = (Arc::clone(deps), Arc::clone(f));
            let r = cs.hint::<SL, 1, 1, _>(move |ctx| {
                let v: Vec<bool> = deps.iter().map(|b| ctx.eval_bool(b)).collect();
                Ok(PackedBits::from_u64((f(&v) >> i) & 1))
            });
            r.bit(0)
        })
        .collect()
}

/// A byte string: stream-order bits and their lifts.
pub struct Bytes<CS: Circuit> {
    bits: Vec<CS::Bool>,
    z: Vec<ZW<CS>>,
}

impl<CS: Circuit> Clone for Bytes<CS> {
    fn clone(&self) -> Self {
        Self { bits: self.bits.clone(), z: self.z.clone() }
    }
}

impl<CS: Circuit> Bytes<CS> {
    /// Lifts stream-order bits (8 per byte), LSB first within each byte.
    pub fn lift(cs: &mut CS, bits: Vec<CS::Bool>) -> Self {
        assert!(bits.len().is_multiple_of(8));
        let mut z = vec![ZW::<CS>::zero(); bits.len()];
        for j in 0..bits.len() / 8 {
            for k in (0..8).rev() {
                let zs = lift(cs, &bits[8 * j + k]);
                z[8 * j + k] = cs.sign_extend_z::<SL, WL>(zs);
            }
        }
        Self { bits, z }
    }

    /// Constant bytes (no witnesses).
    pub fn constant(bytes: &[u8]) -> Self {
        let mut bits = Vec::with_capacity(bytes.len() * 8);
        let mut z = Vec::with_capacity(bytes.len() * 8);
        for &b in bytes {
            for k in 0..8 {
                let v = (b >> (7 - k)) & 1 == 1;
                bits.push(CS::Bool::from(v));
                z.push(cw::<CS>(i64::from(v)));
            }
        }
        Self { bits, z }
    }

    pub fn len(&self) -> usize {
        self.bits.len() / 8
    }

    pub fn is_empty(&self) -> bool {
        self.bits.is_empty()
    }

    /// Bit `k` (MSB first) of byte `j`; constant 0 beyond the end.
    pub fn bit(&self, j: usize, k: usize) -> CS::Bool {
        self.bits.get(8 * j + k).cloned().unwrap_or_else(|| CS::Bool::from(false))
    }

    /// Lift of bit `k` of byte `j`; 0 beyond the end.
    pub fn bit_z(&self, j: usize, k: usize) -> ZW<CS> {
        self.z.get(8 * j + k).cloned().unwrap_or_else(ZW::<CS>::zero)
    }

    /// Stream-order bits of bytes `[a, a + n)`.
    pub fn bits(&self, a: usize, n: usize) -> Vec<CS::Bool> {
        (8 * a..8 * (a + n)).map(|i| self.bit(i / 8, i % 8)).collect()
    }

    /// Value of byte `j`.
    pub fn byte(&self, j: usize) -> ZW<CS> {
        (0..8).fold(ZW::<CS>::zero(), |acc, k| acc + self.bit_z(j, k) * kw::<CS>(1 << (7 - k)))
    }

    /// Word variable `sum_{t < n} 256^t byte(a + t)`, `n <= 16`.
    pub fn group(&self, a: usize, n: usize) -> ZW<CS> {
        assert!(n <= 16);
        let mut acc = ZW::<CS>::zero();
        for t in 0..n {
            for k in 0..8 {
                if 8 * (a + t) + k < self.z.len() {
                    acc += self.bit_z(a + t, k) * pow2_w::<CS>(8 * t + 7 - k);
                }
            }
        }
        acc
    }

    /// Sub-range `[a, a + n)` (no new witnesses).
    pub fn slice(&self, a: usize, n: usize) -> Self {
        assert!(a + n <= self.len());
        Self { bits: self.bits[8 * a..8 * (a + n)].to_vec(), z: self.z[8 * a..8 * (a + n)].to_vec() }
    }
}

/// Accumulates integer terms that are non-negative for every Boolean
/// assignment; `finish` asserts their sum is zero with one linear row, which
/// forces every term to vanish (the sum is far below `q` and `2^62`).
pub struct NonNegSum<CS: Circuit> {
    sum: ZW<CS>,
    terms: usize,
}

impl<CS: Circuit> Default for NonNegSum<CS> {
    fn default() -> Self {
        Self { sum: ZW::<CS>::zero(), terms: 0 }
    }
}

impl<CS: Circuit> NonNegSum<CS> {
    /// Adds a term known to be `>= 0` (e.g. a lifted bit).
    pub fn add(&mut self, term: ZW<CS>) {
        self.sum += term;
        self.terms += 2;
    }

    /// Bit with lift `z` must equal `expected`.
    pub fn bit_eq(&mut self, z: &ZW<CS>, expected: bool) {
        if expected {
            self.add(cw::<CS>(1) - z.clone());
        } else {
            self.add(z.clone());
        }
    }

    /// `x AND y = 0`, given the lifts of `x` and `y`: adds `x + y - (x XOR y)`.
    pub fn and_zero(&mut self, cs: &mut CS, x: &CS::Bool, xz: &ZW<CS>, y: &CS::Bool, yz: &ZW<CS>) {
        let x_xor_y = cs.xor(x.clone(), y.clone());
        let l = lift(cs, &x_xor_y);
        let l = cs.sign_extend_z::<SL, WL>(l);
        self.add(xz.clone() + yz.clone() - l);
    }

    /// Bytes `[a, a + expected.len())` of `bytes` equal the constants.
    pub fn bytes_eq(&mut self, bytes: &Bytes<CS>, a: usize, expected: &[u8]) {
        for (t, &e) in expected.iter().enumerate() {
            for k in 0..8 {
                self.bit_eq(&bytes.bit_z(a + t, k), (e >> (7 - k)) & 1 == 1);
            }
        }
    }

    /// Asserts the accumulated sum is zero (no row if nothing was added).
    pub fn finish(self, cs: &mut CS) {
        assert!(self.terms < 1 << 60);
        if self.terms > 0 {
            assert_zero_w(cs, self.sum);
        }
    }
}

/// `a + len <= m`: linear row `m - a - len = sum 2^i slack_i` with
/// `slack_bits` hinted bits.  `m` and `a` are given as lifted values; the
/// hint recomputes them from `deps` via `value`.
pub fn assert_le<CS: Circuit>(
    cs: &mut CS,
    m: ZW<CS>,
    a: ZW<CS>,
    len: usize,
    slack_bits: usize,
    deps: &Arc<Vec<CS::Bool>>,
    slack: &Arc<HintFn>,
) {
    let s = hint_uint(cs, slack_bits, deps, slack);
    let sz = lift_uint_w(cs, &s);
    assert_zero_w(cs, m - a - cw::<CS>(len as i64) - sz);
}

/// Number of bits needed to represent `v`.
pub const fn bit_len(v: usize) -> usize {
    (usize::BITS - v.leading_zeros()) as usize
}
