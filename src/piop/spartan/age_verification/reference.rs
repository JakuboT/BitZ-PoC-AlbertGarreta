//! Native (proof-free) reference oracles of the validUntil relation (3) and the
//! mdoc age-over-18 relation (4)/(5), used to test the circuits built later.
//!
//! Conventions
//! * `bits(b)` is MSB-first with 1-based positions, so the low nibble of a
//!   byte is `Z_5 * 8 + Z_6 * 4 + Z_7 * 2 + Z_8`.
//! * Approved deviations from the literal PDF: the 14 date characters must be
//!   ASCII digits (`0x3_` with low nibble `<= 9`), the separators `- - T : : Z`
//!   and the CBOR tag `c0 74` are constants, the month lies in `[1, 12]` and
//!   the year is `>= 2000`.
//! * ECDSA witnesses carry the hints `r^-1`, `s^-1` mod n, which are checked
//!   (`r * r^-1 = 1`, `s * s^-1 = 1`) and used for verification.
//! * `mso` is the COSE `Sig_structure`.  The device message is
//!   `SHA-256(verifier_challenge)`, with `verifier_challenge` public.
//! * SHA-256 of `mso[0..m]` is checked through an explicit padded buffer of
//!   [`MdocAgeIndex::buf_len`] bytes; bytes after the last real block are
//!   unconstrained.

use super::vectors::{ItemKey, MdocAgeVector};
use p256::{
    AffinePoint, EncodedPoint, FieldBytes, ProjectivePoint, Scalar,
    elliptic_curve::{
        Field, Group, PrimeField, ops::Reduce, point::AffineCoordinates, sec1::FromEncodedPoint,
    },
};
use sha2::{Digest, Sha256};

/// Number of date bytes `YYYY-MM-DDThh:mm:ssZ`.
pub const DATE_BYTES: usize = 20;
/// `0xc0 0x74` followed by the date.
pub const TAIL_BYTES: usize = DATE_BYTES + 2;
/// Offsets (inside the date) of the digit characters
/// `Y1 Y2 Y3 Y4 M1 M2 D1 D2 h1 h2 m1 m2 s1 s2`.
pub const DIGIT_POSITIONS: [usize; 14] = [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18];
/// Offsets and values of the constant separator characters.
pub const SEPARATORS: [(usize, u8); 6] = [
    (4, b'-'),
    (7, b'-'),
    (10, b'T'),
    (13, b':'),
    (16, b':'),
    (19, b'Z'),
];
/// Cumulative days before month `j` (`j = 1..=12`).
pub const CUMULATIVE_DAYS: [i128; 12] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334];
/// `0x6a "validUntil"`: the mdoc prefix of the validUntil window.
pub const VALID_UNTIL_PREFIX: &[u8] = b"\x6avalidUntil";
/// `0x69 "deviceKey"` followed by `a4 01 02 20 01 21 58 20`, preceding x.
pub const DEVICE_KEY_PREFIX: &[u8] = b"\x69deviceKey\xa4\x01\x02\x20\x01\x21\x58\x20";
/// Bytes between x and y of the COSE_Key: `22 58 20`.
pub const DEVICE_KEY_MID: [u8; 3] = [0x22, 0x58, 0x20];
/// Length of the device-key window.
pub const DEVICE_KEY_WINDOW: usize = 10 + 8 + 32 + 3 + 32;
/// `msoMaxLen`: the largest MSO among the vectors is 2394 bytes (38 blocks);
/// we allow 40 SHA-256 blocks, i.e. `40 * 64 - 9` message bytes.
pub const MSO_MAX_LEN: usize = 40 * 64 - 9;

/// The violated constraint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Violation {
    BadLength(&'static str),
    WindowOutOfRange(&'static str),
    PrefixMismatch,
    DateFormat,
    MonthRange,
    YearRange,
    Division(&'static str),
    TimeWindow,
    ShaPadding,
    SignatureRange(Signer),
    InverseHint(Signer),
    PointNotOnCurve(Signer),
    Signature(Signer),
    DeviceKeyWindow,
    DigestWindow,
    ElementLayout,
    ElementDigest,
}

/// Which signature failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Signer {
    Issuer,
    Device,
}

// ---------------------------------------------------------------- validUntil

/// Index of the validUntil relation: `(m, prefix)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValidUntilIndex {
    pub m: usize,
    pub prefix: Vec<u8>,
}

impl ValidUntilIndex {
    /// `prefixLen + 22`.
    pub fn window_len(&self) -> usize {
        self.prefix.len() + TAIL_BYTES
    }
}

/// Public input: `validUntil - now` must lie in `[0, validity_period)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ValidUntilStatement {
    pub validity_period: u64,
    pub current_unix_time: u64,
}

/// Quotients/remainders: `Y = 4 q4 + r4` etc. and the tilde divisions
/// `Y - 1972 = 4 qt4 + rt4`, `Y - 2000 = 100 qt100 + rt100`,
/// `Y - 2000 = 400 qt400 + rt400`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct DivWitness {
    pub q4: u64,
    pub q100: u64,
    pub q400: u64,
    pub r4: u64,
    pub r100: u64,
    pub r400: u64,
    pub qt4: u64,
    pub qt100: u64,
    pub qt400: u64,
    pub rt4: u64,
    pub rt100: u64,
    pub rt400: u64,
}

impl DivWitness {
    /// Euclidean divisions of year `y` (quotients clamped to 0 below 2000,
    /// where the relation is unsatisfiable anyway).
    pub fn from_year(y: i128) -> Self {
        let dm = |v: i128, d: i128| (v.div_euclid(d).max(0) as u64, v.rem_euclid(d) as u64);
        let (q4, r4) = dm(y, 4);
        let (q100, r100) = dm(y, 100);
        let (q400, r400) = dm(y, 400);
        let (qt4, rt4) = dm(y - 1972, 4);
        let (qt100, rt100) = dm(y - 2000, 100);
        let (qt400, rt400) = dm(y - 2000, 400);
        Self { q4, q100, q400, r4, r100, r400, qt4, qt100, qt400, rt4, rt100, rt400 }
    }
}

/// Witness: the MSO, the window start `addr0` (`addr[j] = addr0 + j`) and the
/// division values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValidUntilWitness {
    pub mso: Vec<u8>,
    pub addr0: usize,
    pub div: DivWitness,
}

/// Decoded date fields `P_year .. P_second`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DateFields {
    pub year: i128,
    pub month: i128,
    pub day: i128,
    pub hour: i128,
    pub minute: i128,
    pub second: i128,
}

/// MSB-first bits of a byte (`Z_1 .. Z_8`).
fn bits(b: u8) -> [u8; 8] {
    std::array::from_fn(|i| (b >> (7 - i)) & 1)
}

/// `Z_5 * 8 + Z_6 * 4 + Z_7 * 2 + Z_8`.
fn nibble(b: u8) -> i128 {
    let z = bits(b);
    (0..4).map(|i| i128::from(z[4 + i]) << (3 - i)).sum()
}

/// Decodes the date from the window values `vals` (`prefix ++ c0 74 ++ date`).
/// Requires `vals.len() == prefix_len + 22`.
pub fn date_fields(prefix_len: usize, vals: &[u8]) -> DateFields {
    let base = prefix_len + 2;
    let d = |k: usize| nibble(vals[base + DIGIT_POSITIONS[k]]);
    DateFields {
        year: 1000 * d(0) + 100 * d(1) + 10 * d(2) + d(3),
        month: 10 * d(4) + d(5),
        day: 10 * d(6) + d(7),
        hour: 10 * d(8) + d(9),
        minute: 10 * d(10) + d(11),
        second: 10 * d(12) + d(13),
    }
}

/// `UNIX(Y, M, D, h, m, s, ...)` of the specification (indicators as `==`
/// tests); `M` must lie in `[1, 12]`.
pub fn unix_from_fields(f: &DateFields, w: &DivWitness) -> i128 {
    let is = |x: u64| i128::from(x == 0);
    let leap = is(w.r4) - is(w.r100) + is(w.r400);
    let c = leap * i128::from(f.month <= 2);
    let leap_years =
        (i128::from(w.qt4) + 1) - (i128::from(w.qt100) + 1) + (i128::from(w.qt400) + 1) - c;
    f.second
        + 60 * f.minute
        + 3600 * f.hour
        + 86_400 * (f.day - 1)
        + 86_400 * CUMULATIVE_DAYS[(f.month - 1) as usize]
        + 365 * 86_400 * (f.year - 1970)
        + leap_years * 86_400
}

/// Constraints 2-10 on a window already known to lie inside `[0, m)`.
fn check_window(
    prefix: &[u8],
    vals: &[u8],
    x: &ValidUntilStatement,
    div: &DivWitness,
) -> Result<(), Violation> {
    let p = prefix.len();
    if vals[..p] != *prefix {
        return Err(Violation::PrefixMismatch);
    }
    let date = &vals[p + 2..];
    if vals[p..p + 2] != [0xc0, 0x74]
        || SEPARATORS.iter().any(|&(o, c)| date[o] != c)
        || DIGIT_POSITIONS.iter().any(|&o| date[o] >> 4 != 3 || date[o] & 15 > 9)
    {
        return Err(Violation::DateFormat);
    }
    let f = date_fields(p, vals);
    if !(1..=12).contains(&f.month) {
        return Err(Violation::MonthRange);
    }
    if f.year < 2000 {
        return Err(Violation::YearRange);
    }
    let dv = |name, value: i128, d: i128, q: u64, r: u64| {
        if i128::from(r) < d && value == d * i128::from(q) + i128::from(r) {
            Ok(())
        } else {
            Err(Violation::Division(name))
        }
    };
    let y = f.year;
    dv("4", y, 4, div.q4, div.r4)?;
    dv("100", y, 100, div.q100, div.r100)?;
    dv("400", y, 400, div.q400, div.r400)?;
    dv("t4", y - 1972, 4, div.qt4, div.rt4)?;
    dv("t100", y - 2000, 100, div.qt100, div.rt100)?;
    dv("t400", y - 2000, 400, div.qt400, div.rt400)?;
    let diff = unix_from_fields(&f, div) - i128::from(x.current_unix_time);
    if 0 <= diff && diff < i128::from(x.validity_period) {
        Ok(())
    } else {
        Err(Violation::TimeWindow)
    }
}

/// The validUntil relation (3), constraints 1-10 plus the approved format
/// checks.
pub fn check_valid_until(
    i: &ValidUntilIndex,
    x: &ValidUntilStatement,
    w: &ValidUntilWitness,
) -> Result<(), Violation> {
    if w.mso.len() != i.m {
        return Err(Violation::BadLength("mso"));
    }
    let l = i.window_len();
    if w.addr0.checked_add(l).is_none_or(|e| e > i.m) {
        return Err(Violation::WindowOutOfRange("validUntil"));
    }
    check_window(&i.prefix, &w.mso[w.addr0..w.addr0 + l], x, &w.div)
}

/// Honest witness whose window starts at `addr0`; `None` if the window does
/// not fit or the MSO length differs from `i.m`.
pub fn generate_valid_until_witness(
    i: &ValidUntilIndex,
    mso: &[u8],
    addr0: usize,
) -> Option<ValidUntilWitness> {
    let l = i.window_len();
    if mso.len() != i.m || addr0.checked_add(l)? > i.m {
        return None;
    }
    let vals = &mso[addr0..addr0 + l];
    let p = i.prefix.len();
    if DIGIT_POSITIONS.iter().any(|&o| vals[p + 2 + o] & 0xf0 != 0x30) {
        return None;
    }
    let y = date_fields(p, vals).year;
    Some(ValidUntilWitness { mso: mso.to_vec(), addr0, div: DivWitness::from_year(y) })
}

// ----------------------------------------------------------------- mdoc age

/// Index of the mdoc-age relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MdocAgeIndex {
    pub mso_max_len: usize,
    /// Length in bytes of the CBOR encoding of the digest id (1, 2 or 3).
    pub digest_id_len: usize,
    /// Length of the `random` salt (bstr).
    pub salt_len: usize,
    /// Key order of the `IssuerSignedItem` map.
    pub item_key_order: [ItemKey; 4],
}

impl MdocAgeIndex {
    /// Index matching a vector, with `mso_max_len = MSO_MAX_LEN`.
    pub fn from_vector(v: &MdocAgeVector) -> Self {
        Self {
            mso_max_len: MSO_MAX_LEN,
            digest_id_len: v.dg_key_len,
            salt_len: v.salt_len,
            item_key_order: v.item_key_order,
        }
    }
    /// Length of the padded SHA-256 buffer: whole blocks covering
    /// `mso_max_len + 9` bytes.
    pub fn buf_len(&self) -> usize {
        (self.mso_max_len + 9).div_ceil(64) * 64
    }
}

/// Public input of the mdoc-age relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MdocAgeStatement {
    pub validity_period: u64,
    pub current_unix_time: u64,
    /// The device-signed bytes; the signed message is their SHA-256.
    pub verifier_challenge: Vec<u8>,
    /// Issuer public key `(x, y)`, big-endian.
    pub issuer_pk: ([u8; 32], [u8; 32]),
}

impl MdocAgeStatement {
    /// Statement for a vector (`now` from the vector) and a validity period.
    pub fn from_vector(v: &MdocAgeVector, validity_period: u64) -> Result<Self, String> {
        Ok(Self {
            validity_period,
            current_unix_time: u64::try_from(super::vectors::parse_iso_unix(&v.now)?)
                .map_err(|_| "negative time".to_owned())?,
            verifier_challenge: v.challenge.clone(),
            issuer_pk: (v.issuer_pkx, v.issuer_pky),
        })
    }
}

/// An ECDSA signature `r || s` (big-endian) with the hints `r^-1`, `s^-1`
/// mod n (big-endian).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SigWitness {
    pub rs: [u8; 64],
    pub r_inv: [u8; 32],
    pub s_inv: [u8; 32],
}

impl SigWitness {
    /// Computes the hints; `None` if `r` or `s` is not in `[1, n-1]`.
    pub fn with_hints(rs: [u8; 64]) -> Option<Self> {
        let (r, s) = scalars(&rs)?;
        let inv = |x: Scalar| -> Option<[u8; 32]> {
            Option::<Scalar>::from(x.invert()).map(|i| i.to_bytes().into())
        };
        Some(Self { rs, r_inv: inv(r)?, s_inv: inv(s)? })
    }
}

/// Witness of the mdoc-age relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MdocAgeWitness {
    /// SHA-256 padded buffer of length `MdocAgeIndex::buf_len()`:
    /// `mso ++ 0x80 ++ 0.. ++ bitlen_be64`, remaining bytes free.
    pub mso_buf: Vec<u8>,
    /// Length of the MSO.
    pub m: usize,
    /// Window starts: validUntil, deviceKey, digest entry.
    pub addr: [usize; 3],
    pub issuer_sig: SigWitness,
    pub challenge_sig: SigWitness,
    pub digest_id: u64,
    pub salt: Vec<u8>,
    pub div: DivWitness,
}

fn scalars(rs: &[u8; 64]) -> Option<(Scalar, Scalar)> {
    let g = |b: &[u8]| -> Option<Scalar> {
        let s = Option::<Scalar>::from(Scalar::from_repr(FieldBytes::clone_from_slice(b)))?;
        (!bool::from(s.is_zero())).then_some(s)
    };
    Some((g(&rs[..32])?, g(&rs[32..])?))
}

/// ECDSA-P256 verification with inverse hints: `u1 = e s^-1`, `u2 = r s^-1`,
/// `R = u1 G + u2 Q`, `R.x mod n = r`.
fn ecdsa_check(
    who: Signer,
    pk: (&[u8; 32], &[u8; 32]),
    digest: &[u8; 32],
    sig: &SigWitness,
) -> Result<(), Violation> {
    let (r, s) = scalars(&sig.rs).ok_or(Violation::SignatureRange(who))?;
    let hint = |b: &[u8; 32]| Option::<Scalar>::from(Scalar::from_repr(FieldBytes::from(*b)));
    let (r_inv, s_inv) = hint(&sig.r_inv)
        .zip(hint(&sig.s_inv))
        .ok_or(Violation::InverseHint(who))?;
    if r * r_inv != Scalar::ONE || s * s_inv != Scalar::ONE {
        return Err(Violation::InverseHint(who));
    }
    let point = EncodedPoint::from_affine_coordinates(
        &FieldBytes::from(*pk.0),
        &FieldBytes::from(*pk.1),
        false,
    );
    let q = Option::<AffinePoint>::from(AffinePoint::from_encoded_point(&point))
        .ok_or(Violation::PointNotOnCurve(who))?;
    let e = <Scalar as Reduce<p256::U256>>::reduce_bytes(&FieldBytes::from(*digest));
    let big_r = ProjectivePoint::GENERATOR * (e * s_inv) + ProjectivePoint::from(q) * (r * s_inv);
    if bool::from(big_r.is_identity()) {
        return Err(Violation::Signature(who));
    }
    let rx = <Scalar as Reduce<p256::U256>>::reduce_bytes(&big_r.to_affine().x());
    if rx == r { Ok(()) } else { Err(Violation::Signature(who)) }
}

/// CBOR encoding of an unsigned integer.
fn cbor_uint(v: u64) -> Vec<u8> {
    match v {
        0..=23 => vec![v as u8],
        24..=0xff => vec![0x18, v as u8],
        0x100..=0xffff => [&[0x19][..], &(v as u16).to_be_bytes()].concat(),
        _ => [&[0x1a][..], &(v as u32).to_be_bytes()].concat(),
    }
}

/// CBOR header of a byte string of length `n < 65536`.
fn bstr_header(n: usize) -> Vec<u8> {
    match n {
        0..=23 => vec![0x40 + n as u8],
        24..=0xff => vec![0x58, n as u8],
        _ => [&[0x59][..], &(n as u16).to_be_bytes()].concat(),
    }
}

/// The `IssuerSignedItem` map for `age_over_18 = true`, entries in `order`.
pub fn build_item(order: &[ItemKey; 4], digest_id: u64, salt: &[u8]) -> Vec<u8> {
    let mut out = vec![0xa4];
    for k in order {
        match k {
            ItemKey::DigestId => {
                out.extend_from_slice(b"\x68digestID");
                out.extend(cbor_uint(digest_id));
            }
            ItemKey::Random => {
                out.extend_from_slice(b"\x66random");
                out.extend(bstr_header(salt.len()));
                out.extend_from_slice(salt);
            }
            ItemKey::ElementIdentifier => {
                out.extend_from_slice(b"\x71elementIdentifier\x6bage_over_18");
            }
            ItemKey::ElementValue => out.extend_from_slice(b"\x6celementValue\xf5"),
        }
    }
    out
}

/// `SHA-256(tag24(bstr(item)))`: the digest stored in the MSO.
pub fn element_digest(item: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update([0xd8, 0x18]);
    h.update(bstr_header(item.len()));
    h.update(item);
    h.finalize().into()
}

/// Checks the SHA-256 padding constraints of `buf` for message length `m`.
fn check_padding(i: &MdocAgeIndex, buf: &[u8], m: usize) -> Result<(), Violation> {
    if buf.len() != i.buf_len() {
        return Err(Violation::BadLength("mso_buf"));
    }
    if m > i.mso_max_len {
        return Err(Violation::BadLength("m"));
    }
    let end = (m + 9).div_ceil(64) * 64;
    let ok = buf[m] == 0x80
        && buf[m + 1..end - 8].iter().all(|&b| b == 0)
        && buf[end - 8..end] == (8 * m as u64).to_be_bytes();
    if ok { Ok(()) } else { Err(Violation::ShaPadding) }
}

/// Returns `buf[a..a+l]` if it lies inside `[0, m)`.
fn window<'a>(buf: &'a [u8], m: usize, a: usize, l: usize, name: &'static str)
    -> Result<&'a [u8], Violation> {
    match a.checked_add(l) {
        Some(e) if e <= m => Ok(&buf[a..e]),
        _ => Err(Violation::WindowOutOfRange(name)),
    }
}

/// The mdoc-age relation (4)/(5): constraints 1-5c with the approved changes.
pub fn check_mdoc_age(
    i: &MdocAgeIndex,
    x: &MdocAgeStatement,
    w: &MdocAgeWitness,
) -> Result<(), Violation> {
    // 1) SHA-256 padding over the secret-length MSO, issuer signature.
    check_padding(i, &w.mso_buf, w.m)?;
    let mso = &w.mso_buf[..w.m];
    let h: [u8; 32] = Sha256::digest(mso).into();
    ecdsa_check(Signer::Issuer, (&x.issuer_pk.0, &x.issuer_pk.1), &h, &w.issuer_sig)?;

    // 2) validUntil window and time range.
    let vu_len = VALID_UNTIL_PREFIX.len() + TAIL_BYTES;
    let vu = window(&w.mso_buf, w.m, w.addr[0], vu_len, "validUntil")?;
    let vx = ValidUntilStatement {
        validity_period: x.validity_period,
        current_unix_time: x.current_unix_time,
    };
    check_window(VALID_UNTIL_PREFIX, vu, &vx, &w.div)?;

    // 3) device key window: fixed structure, (x, y) at fixed offsets.
    let dk = window(&w.mso_buf, w.m, w.addr[1], DEVICE_KEY_WINDOW, "deviceKey")?;
    let px = DEVICE_KEY_PREFIX.len();
    if dk[..px] != *DEVICE_KEY_PREFIX || dk[px + 32..px + 35] != DEVICE_KEY_MID {
        return Err(Violation::DeviceKeyWindow);
    }
    let dkx: [u8; 32] = dk[px..px + 32].try_into().unwrap();
    let dky: [u8; 32] = dk[px + 35..].try_into().unwrap();

    // 4) element: item layout, its digest equals the digest entry of the MSO.
    let did = cbor_uint(w.digest_id);
    if did.len() != i.digest_id_len || w.salt.len() != i.salt_len {
        return Err(Violation::ElementLayout);
    }
    let item = build_item(&i.item_key_order, w.digest_id, &w.salt);
    let digest = element_digest(&item);
    let entry = window(&w.mso_buf, w.m, w.addr[2], did.len() + 2 + 32, "digest")?;
    if entry[..did.len()] != did[..] || entry[did.len()..did.len() + 2] != [0x58, 0x20] {
        return Err(Violation::DigestWindow);
    }
    if entry[did.len() + 2..] != digest {
        return Err(Violation::ElementDigest);
    }

    // 5) device signature over SHA-256(verifier_challenge) with the key from the MSO.
    let msg: [u8; 32] = Sha256::digest(&x.verifier_challenge).into();
    ecdsa_check(Signer::Device, (&dkx, &dky), &msg, &w.challenge_sig)
}

/// Honest witness for a vector (offsets from the vector; hints computed).
pub fn generate_mdoc_age_witness(
    i: &MdocAgeIndex,
    v: &MdocAgeVector,
) -> Result<MdocAgeWitness, String> {
    let m = v.mso.len();
    if m > i.mso_max_len {
        return Err(format!("mso length {m} exceeds {}", i.mso_max_len));
    }
    let mut buf = vec![0u8; i.buf_len()];
    buf[..m].copy_from_slice(&v.mso);
    buf[m] = 0x80;
    let end = (m + 9).div_ceil(64) * 64;
    buf[end - 8..end].copy_from_slice(&(8 * m as u64).to_be_bytes());
    let date_off = v.off_valid_until + VALID_UNTIL_PREFIX.len() + 2;
    let iso = std::str::from_utf8(v.mso.get(date_off..date_off + DATE_BYTES).ok_or("date range")?)
        .map_err(|e| e.to_string())?;
    let year: i128 = iso[..4].parse().map_err(|_| "year".to_owned())?;
    let sig = |rs: &[u8; 64]| SigWitness::with_hints(*rs).ok_or("signature r/s out of range");
    Ok(MdocAgeWitness {
        mso_buf: buf,
        m,
        addr: [v.off_valid_until, v.off_device_key, v.dg_key_off],
        issuer_sig: sig(&v.issuer_sig)?,
        challenge_sig: sig(&v.device_sig)?,
        digest_id: v.digest_id,
        salt: v.item[v.item_salt_off..v.item_salt_off + v.salt_len].to_vec(),
        div: DivWitness::from_year(year),
    })
}
