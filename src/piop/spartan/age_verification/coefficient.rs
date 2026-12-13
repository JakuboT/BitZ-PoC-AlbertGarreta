//! Integer R1CS coefficients of the age-verification circuits with a
//! modulus-independent encoding, so the Spartan matrices are prepared once
//! per index as a [`ConstraintMatricesSkeleton`] and only the runtime prime is
//! spliced into their digest per proof.
//!
//! Encoding (length-prefixed in the matrix digest):
//! * `0 <= v < 2^99`: the field's canonical 16-byte little-endian encoding
//!   (exact under every accepted Spartan field, which is at least 100 bits
//!   wide); in particular `1` encodes as the field's one;
//! * otherwise `sign (1 byte) || |v|` as `k` little-endian `u64` words with no
//!   high zero word: `1 + 8k` bytes, never 16, so it is injective and never
//!   collides with a canonical field encoding.
//!
//! [`ConstraintMatricesSkeleton`]: crate::piop::spartan::matrix::ConstraintMatricesSkeleton

use std::borrow::Cow;
use std::sync::Arc;

use field::RingOps;

use crate::piop::spartan::SpartanField;
use crate::piop::spartan::matrix::{
    ModulusIndependentCoefficient, SpartanMatrixCoefficient, SpartanMatrixError,
};
use crate::piop::spartan::protocol::{FieldConfig, SpartanBitzField as F};
use crate::sumcheck::bridge::native::RawMontyCoefficient;
use crate::sumcheck::inner::native::RawFieldStorage;

/// Most `u64` words of a coefficient magnitude (P-256 declares 9 limbs).
pub const MAX_COEFFICIENT_WORDS: usize = 10;

/// A nonzero-or-zero signed integer coefficient.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AvCoefficient {
    /// `|v| < 2^127`.
    Small(i128),
    /// Larger magnitudes: sign and normalized little-endian words.
    Big(Arc<(bool, Box<[u64]>)>),
}

impl AvCoefficient {
    /// From a two's-complement little-endian word slice.
    pub fn from_twos_complement(words: &[u64]) -> Self {
        let neg = words.last().is_some_and(|w| w >> 63 == 1);
        let mut mag: Vec<u64> = words.to_vec();
        if neg {
            // magnitude = !w + 1
            let mut carry = true;
            for w in &mut mag {
                let (v, c) = (!*w).overflowing_add(u64::from(carry));
                *w = v;
                carry = c;
            }
        }
        Self::from_sign_magnitude(neg, mag)
    }

    /// From a sign and little-endian magnitude words.
    pub fn from_sign_magnitude(neg: bool, mut mag: Vec<u64>) -> Self {
        while mag.last() == Some(&0) {
            mag.pop();
        }
        assert!(mag.len() <= MAX_COEFFICIENT_WORDS, "coefficient too wide");
        if mag.len() <= 2 {
            let v = u128::from(mag.first().copied().unwrap_or(0))
                | (u128::from(mag.get(1).copied().unwrap_or(0)) << 64);
            if v < 1u128 << 127 {
                let v = v as i128;
                return Self::Small(if neg { -v } else { v });
            }
        }
        Self::Big(Arc::new((neg && !mag.is_empty(), mag.into_boxed_slice())))
    }

    /// Sign and magnitude words.
    pub fn sign_magnitude(&self) -> (bool, Vec<u64>) {
        match self {
            Self::Small(v) => {
                let m = v.unsigned_abs();
                let mut w = vec![m as u64, (m >> 64) as u64];
                while w.last() == Some(&0) {
                    w.pop();
                }
                (*v < 0, w)
            }
            Self::Big(b) => (b.0, b.1.to_vec()),
        }
    }

    /// Bit length of `|v|`.
    pub fn magnitude_bits(&self) -> u32 {
        let (_, w) = self.sign_magnitude();
        match w.last() {
            None => 0,
            Some(top) => 64 * (w.len() as u32 - 1) + 64 - top.leading_zeros(),
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        if let Self::Small(v) = self {
            if (0..1i128 << 99).contains(v) {
                out.extend_from_slice(&(*v as u128).to_le_bytes());
                return;
            }
        }
        let (neg, w) = self.sign_magnitude();
        out.push(u8::from(neg));
        for word in w {
            out.extend_from_slice(&word.to_le_bytes());
        }
    }

    /// The coefficient as a field element.
    pub fn to_field(&self, cfg: &FieldConfig) -> F {
        let (neg, w) = self.sign_magnitude();
        let base = F::from_with_cfg(1u128 << 64, cfg);
        let mut acc = F::zero_with_cfg(cfg);
        for word in w.iter().rev() {
            acc = cfg.mul(&acc, &base);
            acc = cfg.add(&acc, &F::from_with_cfg(u128::from(*word), cfg));
        }
        if neg { cfg.sub(&F::zero_with_cfg(cfg), &acc) } else { acc }
    }
}

impl SpartanMatrixCoefficient<F> for AvCoefficient {
    fn validate(&self, _field_modulus_encoding: &[u8]) -> Result<(), SpartanMatrixError> {
        Ok(())
    }

    fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    fn canonical_field_encoding<'a>(
        &'a self,
        _field_config: &FieldConfig,
        _field_one_encoding: &'a [u8],
    ) -> Cow<'a, [u8]> {
        let mut out = Vec::with_capacity(17);
        self.encode(&mut out);
        Cow::Owned(out)
    }

    fn scale(&self, value: &F, field_config: &FieldConfig) -> F {
        match self {
            Self::Small(1) => value.clone(),
            _ => field_config.mul(value, &self.to_field(field_config)),
        }
    }
}

impl ModulusIndependentCoefficient<F> for AvCoefficient {
    fn write_modulus_independent_encoding(&self, out: &mut Vec<u8>) {
        self.encode(out);
    }

    fn is_unit(&self) -> bool {
        matches!(self, Self::Small(1))
    }
}

impl RawMontyCoefficient for AvCoefficient {
    /// Montgomery residues of `2^(64 k)`, `k < MAX_COEFFICIENT_WORDS`.
    type Prepared = [u128; MAX_COEFFICIENT_WORDS];

    fn prepare_raw(ctx: &field::FpCtx<2>) -> Self::Prepared {
        let base = ctx.native_residue_u128(1u128 << 64);
        let mut out = [0u128; MAX_COEFFICIENT_WORDS];
        out[0] = ctx.one_raw();
        for k in 1..MAX_COEFFICIENT_WORDS {
            out[k] = ctx.mul_raw(out[k - 1], base);
        }
        out
    }

    #[inline]
    fn raw_scale(&self, prepared: &Self::Prepared, value: u128, ctx: &field::FpCtx<2>) -> u128 {
        match self {
            Self::Small(1) => value,
            Self::Small(-1) => ctx.neg_raw(value),
            Self::Small(v) => {
                let r = ctx.mul_raw(ctx.native_residue_u128(v.unsigned_abs()), value);
                if *v < 0 { ctx.neg_raw(r) } else { r }
            }
            Self::Big(b) => {
                let mut c = 0u128;
                for (k, &w) in b.1.iter().enumerate() {
                    c = ctx.add_raw(c, ctx.mul_raw(ctx.native_residue(w), prepared[k]));
                }
                let r = ctx.mul_raw(c, value);
                if b.0 { ctx.neg_raw(r) } else { r }
            }
        }
    }
}
