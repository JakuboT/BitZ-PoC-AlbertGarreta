//! SHA-256 of `mso[0..m]` with secret `m`, over a buffer of `NB` blocks.
//!
//! Witness: the buffer (lifted [`Bytes`], `64 NB` bytes) and the 12-bit `m`.
//! Hinted: `u_j = [j < m]` (`j < max_len`, `u_{max_len} = 0`), the block
//! indicator `c_b = [b <= b_last]` (`b_last = ceil((m + 9) / 64) - 1`), and the
//! selected digest.  All structure checks are linear:
//! * `u_0 = 1`, exactly one transition `sum_j (u_j XOR u_{j+1}) = 1` (so `u`
//!   is a step), at position `m`: `sum_j (j + 1) (u_j XOR u_{j+1}) = m`.
//! * Same for `c` (`c_0 = 1`, one transition, `c_NB = 0`); the transition
//!   bits are the one-hot block selector `sel_b = c_b XOR c_{b+1}` and
//!   `64 sum_b (b + 1) sel_b - 9 - m in [0, 64)` (6 slack bits).
//! * Byte `j = 64 b + p` lies in the zero zone `[m, end - 8)` iff
//!   `z_j = v_j XOR u_j = 1` with `v_j = c_b` (`p < 56`) / `c_{b+1}` (`p >= 56`);
//!   expected value `0x80 [j = m]` (`[j = m] = u_{j-1} XOR u_j`).  Length
//!   bytes (`p >= 56` of block `b_last`, indicator `sel_b`) must equal
//!   `BE64(8 m)`, whose bits are bits of `m`.  Each `zone AND (bit XOR
//!   expected) = 0` is a [`NonNegSum`] term.
//! * The chain runs [`circuit::sha256::compress`] over all `NB` blocks; the
//!   digest `d` (hinted) equals the state after block `b_last`: one rank-1
//!   row per block, `sel_b * sum_i (state_{b,i} XOR d_i) = 0` (vs. 256
//!   products/block for a mux of the outputs, or a muxed pass-through state).
//! Bytes after block `b_last` are unconstrained.

use std::sync::Arc;

use super::{
    Bytes, HintFn, NonNegSum, SL, WL, ZW, assert_zero_w, cw, hint_uint, kw, le_value, lift,
    lift_uint_w,
};
use circuit::sha256::{Word, compress, initial_state};
use circuit::{BoolRepresentation, Circuit, PackedBits};
use num_traits::Zero;

/// Bits of `m` (enough for `max_len <= 4095`).
pub const M_BITS: usize = 12;

/// Output of [`sha_pad`].
pub struct ShaPadOut<CS: Circuit> {
    /// SHA-256 digest of `buf[0..m]`, stream order (MSB first).
    pub digest: Vec<CS::Bool>,
    /// `m` as a wide linear combination.
    pub m: ZW<CS>,
}

fn lift_w<CS: Circuit>(cs: &mut CS, b: &CS::Bool) -> ZW<CS> {
    let z = lift(cs, b);
    cs.sign_extend_z::<SL, WL>(z)
}

/// `b_last` for message length `m`.
pub const fn last_block(m: usize) -> usize {
    (m + 9).div_ceil(64) - 1
}

/// Constrains the padding of `buf` for the secret length `m_bits` (LE) and
/// returns the digest of `buf[0..m]`.
pub fn sha_pad<CS: Circuit>(
    cs: &mut CS,
    acc: &mut NonNegSum<CS>,
    buf: &Bytes<CS>,
    m_bits: &[CS::Bool],
    max_len: usize,
) -> ShaPadOut<CS> {
    assert_eq!(m_bits.len(), M_BITS);
    assert!(buf.len().is_multiple_of(64));
    let nb = buf.len() / 64;
    assert!(max_len < 1 << M_BITS && last_block(max_len) < nb);
    let f = || -> CS::Bool { CS::Bool::from(false) };
    let deps = Arc::new(m_bits.to_vec());
    let m_lift = lift_uint_w(cs, m_bits);

    // u_j = [j < m].
    let mut u = Vec::with_capacity(max_len + 1);
    for j in 0..max_len {
        let h: Arc<HintFn> = Arc::new(move |v: &[bool]| u64::from((j as u64) < le_value(v)));
        u.push(hint_uint(cs, 1, &deps, &h).remove(0));
    }
    u.push(f());
    let u0 = lift_w(cs, &u[0]);
    acc.bit_eq(&u0, true);
    let (mut count, mut pos) = (ZW::<CS>::zero(), ZW::<CS>::zero());
    for j in 0..max_len {
        let x = cs.xor(u[j].clone(), u[j + 1].clone());
        let xz = lift_w(cs, &x);
        count += xz.clone();
        pos += xz * kw::<CS>(j as i64 + 1);
    }
    assert_zero_w(cs, count - cw::<CS>(1));
    assert_zero_w(cs, pos - m_lift.clone());

    // c_b = [b <= b_last]; sel_b = c_b XOR c_{b+1}.
    let mut c = Vec::with_capacity(nb + 1);
    for b in 0..nb {
        let h: Arc<HintFn> =
            Arc::new(move |v: &[bool]| u64::from(b <= last_block(le_value(v) as usize)));
        c.push(hint_uint(cs, 1, &deps, &h).remove(0));
    }
    c.push(f());
    let c0 = lift_w(cs, &c[0]);
    acc.bit_eq(&c0, true);
    let mut sel = Vec::with_capacity(nb);
    let mut sel_z = Vec::with_capacity(nb);
    let (mut count, mut blocks) = (ZW::<CS>::zero(), ZW::<CS>::zero());
    for b in 0..nb {
        let s = cs.xor(c[b].clone(), c[b + 1].clone());
        let sz = lift_w(cs, &s);
        count += sz.clone();
        blocks += sz.clone() * kw::<CS>(b as i64 + 1);
        sel.push(s);
        sel_z.push(sz);
    }
    assert_zero_w(cs, count - cw::<CS>(1));
    let hr: Arc<HintFn> = Arc::new(|v: &[bool]| {
        let m = le_value(v);
        (64 * (last_block(m as usize) as u64 + 1)).wrapping_sub(9 + m) & 63
    });
    let r = hint_uint(cs, 6, &deps, &hr);
    let rz = lift_uint_w(cs, &r);
    assert_zero_w(cs, blocks * kw::<CS>(64) - cw::<CS>(9) - m_lift.clone() - rz);

    // Zero zone (with the 0x80 marker) and length field.
    let get_u = |j: usize| -> CS::Bool { u.get(j).cloned().unwrap_or_else(f) };
    for j in 0..buf.len() {
        let (b, p) = (j / 64, j % 64);
        let v = if p < 56 { c[b].clone() } else { c[b + 1].clone() };
        if !(p >= 56 && b + 1 == nb && j >= max_len) {
            let z = cs.xor(v, get_u(j));
            let zz = lift_w(cs, &z);
            let boundary = if j == 0 {
                cs.xor(u[0].clone(), CS::Bool::from(true))
            } else {
                cs.xor(get_u(j - 1), get_u(j))
            };
            for k in 0..8 {
                let (e, ez) = if k == 0 {
                    let e = cs.xor(buf.bit(j, 0), boundary.clone());
                    let ez = lift_w(cs, &e);
                    (e, ez)
                } else {
                    (buf.bit(j, k), buf.bit_z(j, k))
                };
                acc.and_zero(cs, &z, &zz, &e, &ez);
            }
        }
        if p >= 56 {
            for k in 0..8 {
                let t = (63 - p) * 8 + (7 - k);
                let (e, ez) = if (3..3 + M_BITS).contains(&t) {
                    let e = cs.xor(buf.bit(j, k), m_bits[t - 3].clone());
                    let ez = lift_w(cs, &e);
                    (e, ez)
                } else {
                    (buf.bit(j, k), buf.bit_z(j, k))
                };
                acc.and_zero(cs, &sel[b], &sel_z[b], &e, &ez);
            }
        }
    }

    // Chain over all blocks; candidates after each block.
    let mut state = initial_state::<CS::Bool>();
    let mut candidates: Vec<Vec<CS::Bool>> = Vec::with_capacity(nb);
    for b in 0..nb {
        let block = std::array::from_fn(|w| {
            Word::new(std::array::from_fn(|i| {
                let s = 64 * 8 * b + 32 * w + 31 - i;
                buf.bit(s / 8, s % 8)
            }))
        });
        let out = compress(cs, block, state);
        candidates.push((0..256).map(|i| out[i / 32].word.bit(31 - i % 32)).collect());
        state = out.map(|w| w.word);
    }
    let mut hdeps: Vec<CS::Bool> = sel.clone();
    for cand in &candidates {
        hdeps.extend(cand.iter().cloned());
    }
    let d = cs.hint::<SL, 256, 4, _>(move |ctx| {
        let b = (0..nb).find(|&b| ctx.eval_bool(&hdeps[b])).unwrap_or(0);
        Ok(PackedBits::from_fn(|i| ctx.eval_bool(&hdeps[nb + 256 * b + i])))
    });
    let digest: Vec<CS::Bool> = (0..256).map(|i| d.bit(i)).collect();
    for b in 0..nb {
        let mut diff = ZW::<CS>::zero();
        for i in 0..256 {
            let x = cs.xor(candidates[b][i].clone(), digest[i].clone());
            diff += lift_w(cs, &x);
        }
        cs.assert_r1c::<WL>(sel_z[b].clone(), diff, ZW::<CS>::zero());
    }
    ShaPadOut { digest, m: m_lift }
}
