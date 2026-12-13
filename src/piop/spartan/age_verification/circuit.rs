//! Composite circuits of the validUntil relation (3) and the mdoc age-over-18
//! relation (4)/(5), generic over [`circuit::Circuit`].
//!
//! Inputs are flat Boolean vectors; public inputs come first (the adapter
//! binds them to the statement).  Bit conventions:
//! * byte strings: stream order, MSB first (`bits(b)` of the PDF);
//! * integers (`now`, `period`, `m`, offsets): little-endian bits;
//! * P-256 words (digest, `Q.x`, `Q.y`, `r`, `s`, `r^-1`, `s^-1`): 256-bit
//!   little-endian words as consumed by [`circuit::p256::verify_digest_circuit`];
//!   a big-endian 32-byte string maps to it by bit `i = 8 (31 - t) + (7 - k)`
//!   for bit `k` (MSB first) of byte `t` (a pure bit permutation).

use std::sync::Arc;

use super::gadgets::{
    Bytes, HintFn, NonNegSum, SL, WL, ZW, assert_le, bit_len, cw, date::date_gadget,
    element::{element_gadget, element_template},
    lift,
    sha_pad::{M_BITS, sha_pad},
    window::window,
};
use super::reference::{
    DEVICE_KEY_MID, DEVICE_KEY_PREFIX, DEVICE_KEY_WINDOW, MdocAgeIndex, MdocAgeStatement,
    MdocAgeWitness, SigWitness, TAIL_BYTES, VALID_UNTIL_PREFIX, ValidUntilIndex,
    ValidUntilStatement, ValidUntilWitness,
};
use circuit::Circuit;
use circuit::p256::{VERIFY_DIGEST_INPUT_BITS, verify_digest_circuit};
use num_traits::Zero;
use sha2::{Digest, Sha256};

/// Section hook: called with a section name after each gadget.
pub type Hook<'a, CS> = &'a mut dyn FnMut(&'static str, &CS);

fn noop<CS>(_: &'static str, _: &CS) {}

/// Little-endian bits of `v` (`n` bits).
pub fn le_bits(v: u64, n: usize) -> Vec<bool> {
    (0..n).map(|i| i < 64 && (v >> i) & 1 == 1).collect()
}

/// Stream-order bits of bytes.
pub fn stream_bits(bytes: &[u8]) -> Vec<bool> {
    bytes.iter().flat_map(|&b| (0..8).map(move |k| (b >> (7 - k)) & 1 == 1)).collect()
}

/// P-256 LE word bits of a big-endian 32-byte string.
pub fn be32_to_le_bits(bytes: &[u8; 32]) -> Vec<bool> {
    (0..256).map(|i| (bytes[31 - i / 8] >> (i % 8)) & 1 == 1).collect()
}

/// LE word index of bit `k` (MSB first) of byte `t` of a big-endian 32-byte string.
fn be_le_index(t: usize, k: usize) -> usize {
    8 * (31 - t) + (7 - k)
}

fn lifted_bits<CS: Circuit>(cs: &mut CS, bits: &[CS::Bool]) -> (Vec<(CS::Bool, CS::Z<SL>)>, ZW<CS>) {
    let mut v = Vec::with_capacity(bits.len());
    let mut val = ZW::<CS>::zero();
    for (i, b) in bits.iter().enumerate() {
        let z = lift(cs, b);
        val += cs.sign_extend_z::<SL, WL>(z.clone()) * super::gadgets::pow2_w::<CS>(i);
        v.push((b.clone(), z));
    }
    (v, val)
}

fn slack_hint(m: Option<usize>, len: usize) -> Arc<HintFn> {
    // deps = [m bits (if m is secret)] ++ offset bits; slack = m - a - len.
    Arc::new(move |v: &[bool]| {
        let (mv, a) = match m {
            Some(m) => (m as u64, super::gadgets::le_value(v)),
            None => (super::gadgets::le_value(&v[..M_BITS]), super::gadgets::le_value(&v[M_BITS..])),
        };
        mv.wrapping_sub(a).wrapping_sub(len as u64)
    })
}

// ---------------------------------------------------------------- validUntil

/// Input layout of [`valid_until_circuit`]:
/// `now (64) | period (64) | mso (8 m) | addr0 (offset_bits)`.
#[derive(Clone, Copy, Debug)]
pub struct ValidUntilLayout {
    pub m: usize,
    pub window_len: usize,
    pub offset_bits: usize,
}

impl ValidUntilLayout {
    pub fn new(i: &ValidUntilIndex) -> Self {
        let window_len = i.window_len();
        assert!(i.m >= window_len);
        Self { m: i.m, window_len, offset_bits: bit_len(i.m - window_len).max(1) }
    }
    pub const PUBLIC_BITS: usize = 128;
    pub fn mso(&self) -> usize {
        Self::PUBLIC_BITS
    }
    pub fn offset(&self) -> usize {
        self.mso() + 8 * self.m
    }
    pub fn input_bits(&self) -> usize {
        self.offset() + self.offset_bits
    }
}

/// Boolean inputs of [`valid_until_circuit`].
pub fn valid_until_inputs(
    i: &ValidUntilIndex,
    x: &ValidUntilStatement,
    w: &ValidUntilWitness,
) -> Vec<bool> {
    let l = ValidUntilLayout::new(i);
    assert_eq!(w.mso.len(), i.m);
    let mut v = le_bits(x.current_unix_time, 64);
    v.extend(le_bits(x.validity_period, 64));
    v.extend(stream_bits(&w.mso));
    v.extend(le_bits(w.addr0 as u64, l.offset_bits));
    assert_eq!(v.len(), l.input_bits());
    v
}

/// The validUntil relation (3).
pub fn valid_until_circuit<CS: Circuit>(cs: &mut CS, i: &ValidUntilIndex, inputs: &[CS::Bool]) {
    valid_until_circuit_with_hook(cs, i, inputs, &mut noop::<CS>);
}

/// [`valid_until_circuit`] with a section hook.
pub fn valid_until_circuit_with_hook<CS: Circuit>(
    cs: &mut CS,
    i: &ValidUntilIndex,
    inputs: &[CS::Bool],
    hook: Hook<'_, CS>,
) {
    let l = ValidUntilLayout::new(i);
    assert_eq!(inputs.len(), l.input_bits());
    let (now, period) = (&inputs[..64], &inputs[64..128]);
    let mso = Bytes::lift(cs, inputs[l.mso()..l.offset()].to_vec());
    hook("lift", cs);
    let off_bits = &inputs[l.offset()..];
    let (offset, a) = lifted_bits(cs, off_bits);
    let deps = Arc::new(off_bits.to_vec());
    assert_le(cs, cw::<CS>(i.m as i64), a, l.window_len, l.offset_bits, &deps, &slack_hint(Some(i.m), l.window_len));
    let win = window(cs, &mso, &offset, l.window_len);
    hook("window", cs);
    let mut acc = NonNegSum::default();
    let p = i.prefix.len();
    acc.bytes_eq(&win, 0, &i.prefix);
    date_gadget(cs, &mut acc, &win.slice(p, TAIL_BYTES), now, period);
    acc.finish(cs);
    hook("date", cs);
}

// ----------------------------------------------------------------- mdoc age

/// Input layout of [`mdoc_age_circuit`] (bit offsets):
/// public `now (64) | period (64) | Q_issuer.x | Q_issuer.y | SHA-256(challenge)`
/// (P-256 LE words), then witness `m (12) | buffer (8 buf_len) |
/// addr[3] (12 each) | issuer r,s,r^-1,s^-1 | device r,s,r^-1,s^-1 | salt`.
#[derive(Clone, Debug)]
pub struct MdocAgeLayout {
    pub buf_len: usize,
    pub offset_bits: usize,
    pub salt_len: usize,
    /// Window lengths: validUntil, deviceKey, digest entry.
    pub window_len: [usize; 3],
}

impl MdocAgeLayout {
    pub const PUBLIC_BITS: usize = 128 + 3 * 256;
    pub fn new(i: &MdocAgeIndex) -> Self {
        Self {
            buf_len: i.buf_len(),
            offset_bits: M_BITS,
            salt_len: i.salt_len,
            window_len: [VALID_UNTIL_PREFIX.len() + TAIL_BYTES, DEVICE_KEY_WINDOW, i.digest_id_len + 34],
        }
    }
    pub fn m(&self) -> usize {
        Self::PUBLIC_BITS
    }
    pub fn buf(&self) -> usize {
        self.m() + M_BITS
    }
    pub fn addr(&self, w: usize) -> usize {
        self.buf() + 8 * self.buf_len + w * self.offset_bits
    }
    /// Signature words of signer `s` (0 = issuer, 1 = device).
    pub fn sig(&self, s: usize) -> usize {
        self.addr(3) + s * 4 * 256
    }
    pub fn salt(&self) -> usize {
        self.sig(2)
    }
    pub fn input_bits(&self) -> usize {
        self.salt() + 8 * self.salt_len
    }
}

fn sig_bits(s: &SigWitness) -> Vec<bool> {
    let mut v = be32_to_le_bits(s.rs[..32].try_into().unwrap());
    v.extend(be32_to_le_bits(s.rs[32..].try_into().unwrap()));
    v.extend(be32_to_le_bits(&s.r_inv));
    v.extend(be32_to_le_bits(&s.s_inv));
    v
}

/// Boolean inputs of [`mdoc_age_circuit`].
pub fn mdoc_age_inputs(i: &MdocAgeIndex, x: &MdocAgeStatement, w: &MdocAgeWitness) -> Vec<bool> {
    let l = MdocAgeLayout::new(i);
    assert_eq!(w.mso_buf.len(), l.buf_len);
    let mut v = le_bits(x.current_unix_time, 64);
    v.extend(le_bits(x.validity_period, 64));
    v.extend(be32_to_le_bits(&x.issuer_pk.0));
    v.extend(be32_to_le_bits(&x.issuer_pk.1));
    let h: [u8; 32] = Sha256::digest(&x.verifier_challenge).into();
    v.extend(be32_to_le_bits(&h));
    v.extend(le_bits(w.m as u64, M_BITS));
    v.extend(stream_bits(&w.mso_buf));
    for a in w.addr {
        v.extend(le_bits(a as u64, l.offset_bits));
    }
    v.extend(sig_bits(&w.issuer_sig));
    v.extend(sig_bits(&w.challenge_sig));
    v.extend(stream_bits(&w.salt));
    assert_eq!(v.len(), l.input_bits());
    v
}

/// P-256 verification of a digest (LE word bits) with `rest` = Q.x, Q.y, r,
/// s, r^-1, s^-1 (LE words).
fn ecdsa<CS: Circuit>(cs: &mut CS, digest_le: Vec<CS::Bool>, rest: Vec<CS::Bool>) {
    let mut v = digest_le;
    v.extend(rest);
    let inputs: Box<[CS::Bool; VERIFY_DIGEST_INPUT_BITS]> = v
        .into_boxed_slice()
        .try_into()
        .unwrap_or_else(|_| panic!("P-256 input width"));
    verify_digest_circuit(cs, &inputs);
}

/// The mdoc age-over-18 relation (4)/(5).
pub fn mdoc_age_circuit<CS: Circuit>(cs: &mut CS, i: &MdocAgeIndex, inputs: &[CS::Bool]) {
    mdoc_age_circuit_with_hook(cs, i, inputs, &mut noop::<CS>);
}

/// [`mdoc_age_circuit`] with a section hook.
pub fn mdoc_age_circuit_with_hook<CS: Circuit>(
    cs: &mut CS,
    i: &MdocAgeIndex,
    inputs: &[CS::Bool],
    hook: Hook<'_, CS>,
) {
    let l = MdocAgeLayout::new(i);
    assert_eq!(inputs.len(), l.input_bits());
    let (now, period) = (&inputs[..64], &inputs[64..128]);
    let (qx, qy, challenge) = (&inputs[128..384], &inputs[384..640], &inputs[640..896]);
    let m_bits = &inputs[l.m()..l.buf()];
    let buf = Bytes::lift(cs, inputs[l.buf()..l.addr(0)].to_vec());
    hook("lift", cs);
    let mut acc = NonNegSum::default();

    // 1) SHA-256 over the secret-length MSO + issuer signature.
    let sha = sha_pad(cs, &mut acc, &buf, m_bits, i.mso_max_len);
    hook("sha_pad", cs);
    let mut rest = qx.to_vec();
    rest.extend_from_slice(qy);
    rest.extend_from_slice(&inputs[l.sig(0)..l.sig(1)]);
    ecdsa(cs, (0..256).map(|j| sha.digest[255 - j].clone()).collect(), rest);
    hook("ecdsa_issuer", cs);

    // 2) Windows inside [0, m).
    let mut wins = Vec::with_capacity(3);
    for (w, &len) in l.window_len.iter().enumerate() {
        let off_bits = &inputs[l.addr(w)..l.addr(w) + l.offset_bits];
        let (offset, a) = lifted_bits(cs, off_bits);
        let mut deps = m_bits.to_vec();
        deps.extend_from_slice(off_bits);
        assert_le(cs, sha.m.clone(), a, len, M_BITS, &Arc::new(deps), &slack_hint(None, len));
        wins.push(window(cs, &buf, &offset, len));
    }
    hook("windows", cs);

    // 3) validUntil.
    let p = VALID_UNTIL_PREFIX.len();
    acc.bytes_eq(&wins[0], 0, VALID_UNTIL_PREFIX);
    date_gadget(cs, &mut acc, &wins[0].slice(p, TAIL_BYTES), now, period);
    hook("date", cs);

    // 4) deviceKey window and device signature over SHA-256(challenge).
    let dk = &wins[1];
    let px = DEVICE_KEY_PREFIX.len();
    acc.bytes_eq(dk, 0, DEVICE_KEY_PREFIX);
    acc.bytes_eq(dk, px + 32, &DEVICE_KEY_MID);
    let coord = |start: usize| -> Vec<CS::Bool> {
        let mut v = vec![CS::Bool::from(false); 256];
        for t in 0..32 {
            for k in 0..8 {
                v[be_le_index(t, k)] = dk.bit(start + t, k);
            }
        }
        v
    };
    let mut rest = coord(px);
    rest.extend(coord(px + 35));
    rest.extend_from_slice(&inputs[l.sig(1)..l.sig(2)]);
    ecdsa(cs, challenge.to_vec(), rest);
    hook("ecdsa_device", cs);

    // 5) digest entry `did 58 20 digest` and the element.
    let dg = &wins[2];
    let dl = i.digest_id_len;
    match dl {
        1 => {
            // major type 0, value <= 23
            for k in 0..3 {
                acc.bit_eq(&dg.bit_z(0, k), false);
            }
            acc.and_zero(cs, &dg.bit(0, 3), &dg.bit_z(0, 3), &dg.bit(0, 4), &dg.bit_z(0, 4));
        }
        2 => acc.bytes_eq(dg, 0, &[0x18]),
        _ => acc.bytes_eq(dg, 0, &[0x19]),
    }
    acc.bytes_eq(dg, dl, &[0x58, 0x20]);
    let template = element_template(&i.item_key_order, dl, i.salt_len);
    element_gadget(cs, &mut acc, &template, &dg.bits(0, dl), &inputs[l.salt()..], &dg.slice(dl + 2, 32));
    hook("element", cs);
    acc.finish(cs);
}
