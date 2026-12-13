//! `SHA-256(tag24(IssuerSignedItem))` for `age_over_18 = true`.
//!
//! The item is a fixed template given the index (key order, digest-id length,
//! salt length): only the digest-id value bytes and the salt are witnesses.
//! The message length is fixed, so the SHA-256 padding is constant and the
//! chain is plain [`circuit::sha256::compress`] calls.

use super::{Bytes, NonNegSum, SL, WL, lift};
use crate::piop::spartan::age_verification::vectors::ItemKey;
use circuit::Circuit;
use circuit::sha256::{Word, compress, initial_state};

/// One byte of the hashed message.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Src {
    Const(u8),
    /// Byte `i` of the digest-id encoding (including the CBOR header).
    DigestId(usize),
    /// Byte `i` of the salt.
    Salt(usize),
}

/// CBOR header of a byte/text string of length `n < 65536` (`major << 5`).
pub fn cbor_header(major: u8, n: usize) -> Vec<u8> {
    let m = major << 5;
    match n {
        0..=23 => vec![m | n as u8],
        24..=0xff => vec![m | 24, n as u8],
        _ => vec![m | 25, (n >> 8) as u8, n as u8],
    }
}

/// The hashed message `d8 18 bstr(item)` as a template.
pub fn element_template(order: &[ItemKey; 4], digest_id_len: usize, salt_len: usize) -> Vec<Src> {
    assert!((1..=3).contains(&digest_id_len));
    let c = |bytes: &[u8]| bytes.iter().map(|&b| Src::Const(b)).collect::<Vec<_>>();
    let mut item = c(&[0xa4]);
    for k in order {
        match k {
            ItemKey::DigestId => {
                item.extend(c(b"\x68digestID"));
                item.extend((0..digest_id_len).map(Src::DigestId));
            }
            ItemKey::Random => {
                item.extend(c(b"\x66random"));
                item.extend(c(&cbor_header(2, salt_len)));
                item.extend((0..salt_len).map(Src::Salt));
            }
            ItemKey::ElementIdentifier => item.extend(c(b"\x71elementIdentifier\x6bage_over_18")),
            ItemKey::ElementValue => item.extend(c(b"\x6celementValue\xf5")),
        }
    }
    let mut msg = c(&[0xd8, 0x18]);
    msg.extend(c(&cbor_header(2, item.len())));
    msg.extend(item);
    msg
}

/// Hashes the element and asserts (via `acc`) that its digest equals the 32
/// bytes `expected` (stream order).  `digest_id` are the stream bits of the
/// digest-id encoding (taken from the MSO window), `salt` the salt bits.
pub fn element_gadget<CS: Circuit>(
    cs: &mut CS,
    acc: &mut NonNegSum<CS>,
    template: &[Src],
    digest_id: &[CS::Bool],
    salt: &[CS::Bool],
    expected: &Bytes<CS>,
) {
    assert_eq!(expected.len(), 32);
    let n = template.len();
    let total = (n + 9).div_ceil(64) * 64;
    let len_bits = 8 * n as u64;
    let bit = |s: usize| -> CS::Bool {
        let (j, k) = (s / 8, s % 8);
        let cbit = |b: u8| CS::Bool::from((b >> (7 - k)) & 1 == 1);
        if j < n {
            match template[j] {
                Src::Const(b) => cbit(b),
                Src::DigestId(i) => digest_id[8 * i + k].clone(),
                Src::Salt(i) => salt[8 * i + k].clone(),
            }
        } else if j == n {
            cbit(0x80)
        } else if j >= total - 8 {
            cbit((len_bits >> (8 * (total - 1 - j))) as u8)
        } else {
            CS::Bool::from(false)
        }
    };
    let mut state = initial_state::<CS::Bool>();
    for b in 0..total / 64 {
        let block = std::array::from_fn(|w| {
            Word::new(std::array::from_fn(|i| bit(512 * b + 32 * w + 31 - i)))
        });
        state = compress(cs, block, state).map(|w| w.word);
    }
    for i in 0..256 {
        let x = cs.xor(state[i / 32].bit(31 - i % 32), expected.bit(i / 8, i % 8));
        let z = lift(cs, &x);
        acc.add(cs.sign_extend_z::<SL, WL>(z));
    }
}
