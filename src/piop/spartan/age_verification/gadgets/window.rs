//! Window: `len` consecutive bytes of a buffer at a secret offset `a`.
//!
//! Barrel shifter over the offset bits, most significant first.  Stage `k`
//! keeps `len + 2^k - 1` bytes (all that later stages can still reach) and
//! sets `out[j] = s_k ? in[j + 2^k] : in[j]`.  The output bytes are hinted and
//! lifted; the mux is checked with ONE rank-1 row per 16 output bytes:
//! `s_k * (W(in, j + 2^k) - W(in, j)) = W(out, j) - W(in, j)` over the word
//! variables `W(x, j) = sum_{t<16} 256^t x[j + t]`.  Every byte difference is
//! in `[-255, 255]`, so the packed row holds over Z iff each byte matches.
//! Stages with `2^k >= 16` act on aligned word variables (whole-word shifts);
//! the last four stages shift by `1..8` bytes on the narrow `len + 15`-byte
//! window.  Cost: `sum_k (len + 2^k - 1)` bytes of hints/lifts and
//! `sum_k ceil((len + 2^k - 1) / 16)` rank-1 rows (≈ `(4095 + 12 len) / 16`
//! rows for a 12-bit offset; 283 at `len = 33`).  A one-hot word selector
//! needs a hinted product word `P_w = sel_w * W_{w+i}` per candidate word and
//! output word: `buf_len / 16 * ceil((len + 15) / 16)` rows and words (480
//! at `buf_len = 2560`, `len = 33`) plus the same 4 byte stages, so the
//! barrel shifter is ~1.7x cheaper in both rows and word variables.
//!
//! The caller must bound the offset (`a + len <= m`, see [`super::assert_le`]).

use super::{Bytes, SL, WL, hint_byte, pack_bytes};
use circuit::Circuit;

/// Extracts `src[a .. a + len]` where `a = sum 2^k offset[k]`.
/// `offset` holds each offset bit with its lift.
pub fn window<CS: Circuit>(
    cs: &mut CS,
    src: &Bytes<CS>,
    offset: &[(CS::Bool, CS::Z<SL>)],
    len: usize,
) -> Bytes<CS> {
    assert!(len > 0 && src.len() >= len);
    let mut cur = src.clone();
    for k in (0..offset.len()).rev() {
        let d = 1usize << k;
        let out_len = (len + d - 1).min(cur.len());
        let (s, sz) = &offset[k];
        let mut bits = Vec::with_capacity(out_len * 8);
        for j in 0..out_len {
            let mut deps = Vec::with_capacity(17);
            deps.push(s.clone());
            deps.extend(cur.bits(j, 1));
            deps.extend(cur.bits(j + d, 1));
            let byte = hint_byte(cs, deps, |v| {
                let src = if v[0] { &v[9..17] } else { &v[1..9] };
                pack_bytes(src)[0]
            });
            bits.extend(byte);
        }
        let out = Bytes::lift(cs, bits);
        let szw = cs.sign_extend_z::<SL, WL>(sz.clone());
        for g in (0..out_len).step_by(16) {
            let n = 16.min(out_len - g);
            let lo = cur.group(g, n);
            let hi = cur.group(g + d, n);
            cs.assert_r1c::<WL>(szw.clone(), hi - lo.clone(), out.group(g, n) - lo);
        }
        cur = out;
    }
    if cur.len() > len { cur.slice(0, len) } else { cur }
}

/// Rows/bytes of [`window`] for a source of `src_len` bytes.
pub fn window_cost(src_len: usize, offset_bits: usize, len: usize) -> (usize, usize) {
    let (mut rows, mut bytes, mut cur) = (0, 0, src_len);
    for k in (0..offset_bits).rev() {
        let out = (len + (1 << k) - 1).min(cur);
        rows += out.div_ceil(16);
        bytes += out;
        cur = out;
    }
    (rows, bytes)
}
