//! Loader for the Longfellow-derived test vectors in `tests/data/longfellow/`.
//!
//! Both files are whitespace-separated, one vector per line; lines starting
//! with `#` are comments (the header documents the columns).  All offsets are
//! 0-based byte offsets into `mso`.

use std::path::Path;

/// Number of whitespace-separated columns of an mdoc-age vector line.
const MDOC_AGE_COLUMNS: usize = 24;
/// Number of whitespace-separated columns of a validUntil vector line.
const VALID_UNTIL_COLUMNS: usize = 6;

/// Keys of the `IssuerSignedItem` map (CBOR text keys).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ItemKey {
    DigestId,
    Random,
    ElementIdentifier,
    ElementValue,
}

impl ItemKey {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "digestID" => Ok(Self::DigestId),
            "random" => Ok(Self::Random),
            "elementIdentifier" => Ok(Self::ElementIdentifier),
            "elementValue" => Ok(Self::ElementValue),
            _ => Err(format!("unknown item key {s:?}")),
        }
    }
}

/// One validUntil vector.
#[derive(Clone, Debug)]
pub struct ValidUntilVector {
    pub idx: usize,
    /// `now`, ISO-8601 UTC.
    pub now: String,
    /// The validUntil text of the MSO, ISO-8601 UTC.
    pub valid_until: String,
    pub now_le_valid_until: bool,
    /// COSE `Sig_structure` bytes.
    pub mso: Vec<u8>,
    /// Offset of the `0x6a` header of the text key `validUntil`.
    pub off_valid_until: usize,
}

/// One mdoc-age vector.
#[derive(Clone, Debug)]
pub struct MdocAgeVector {
    pub idx: usize,
    pub now: String,
    pub doc_type: String,
    pub issuer_pkx: [u8; 32],
    pub issuer_pky: [u8; 32],
    pub mso: Vec<u8>,
    /// `r || s`, big-endian.
    pub issuer_sig: [u8; 64],
    /// The device-signed `Sig_structure` bytes (its SHA-256 is signed).
    pub challenge: Vec<u8>,
    /// `r || s`, big-endian.
    pub device_sig: [u8; 64],
    pub off_valid_until: usize,
    pub off_device_key: usize,
    pub off_dk_x: usize,
    pub off_dk_y: usize,
    pub digest_id: u64,
    /// Offset of the encoded digest id; the digest follows `58 20` after it.
    pub dg_key_off: usize,
    pub dg_key_len: usize,
    pub digest: [u8; 32],
    pub namespace: String,
    pub item_key_order: [ItemKey; 4],
    pub salt_len: usize,
    /// Offsets into `item`.
    pub item_salt_off: usize,
    pub item_eid_off: usize,
    pub item_ev_off: usize,
    /// The raw `IssuerSignedItem` map (without the tag-24 wrapper).
    pub item: Vec<u8>,
}

fn hex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err(format!("odd hex length {}", s.len()));
    }
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|e| format!("bad hex: {e}")))
        .collect()
}

fn hex_array<const N: usize>(s: &str) -> Result<[u8; N], String> {
    hex(s)?
        .try_into()
        .map_err(|v: Vec<u8>| format!("expected {N} bytes, got {}", v.len()))
}

fn num<T: std::str::FromStr>(s: &str) -> Result<T, String> {
    s.parse().map_err(|_| format!("bad number {s:?}"))
}

/// Days since 1970-01-01 of a proleptic Gregorian civil date.
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// UNIX time of the civil date (independent of the relation's formula).
pub fn civil_to_unix(y: i64, mo: i64, d: i64, h: i64, mi: i64, s: i64) -> i64 {
    days_from_civil(y, mo, d) * 86_400 + h * 3600 + mi * 60 + s
}

/// Parses `YYYY-MM-DDThh:mm:ssZ` into UNIX time.
pub fn parse_iso_unix(s: &str) -> Result<i64, String> {
    let b = s.as_bytes();
    let fmt_ok = b.len() == 20
        && b[4] == b'-'
        && b[7] == b'-'
        && b[10] == b'T'
        && b[13] == b':'
        && b[16] == b':'
        && b[19] == b'Z';
    if !fmt_ok {
        return Err(format!("bad ISO-8601 timestamp {s:?}"));
    }
    let f = |a: usize, z: usize| -> Result<i64, String> { num(&s[a..z]) };
    Ok(civil_to_unix(f(0, 4)?, f(5, 7)?, f(8, 10)?, f(11, 13)?, f(14, 16)?, f(17, 19)?))
}

fn data_lines(path: &Path) -> Result<Vec<Vec<String>>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(text
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| l.split_whitespace().map(str::to_owned).collect())
        .collect())
}

/// Loads `valid_until_vectors.txt`.
pub fn load_valid_until(path: impl AsRef<Path>) -> Result<Vec<ValidUntilVector>, String> {
    data_lines(path.as_ref())?
        .into_iter()
        .map(|c| {
            if c.len() != VALID_UNTIL_COLUMNS {
                return Err(format!("validUntil line has {} columns", c.len()));
            }
            Ok(ValidUntilVector {
                idx: num(&c[0])?,
                now: c[1].clone(),
                valid_until: c[2].clone(),
                now_le_valid_until: c[3] == "1",
                mso: hex(&c[4])?,
                off_valid_until: num(&c[5])?,
            })
        })
        .collect()
}

/// Loads `mdoc_age_vectors.txt`.
pub fn load_mdoc_age(path: impl AsRef<Path>) -> Result<Vec<MdocAgeVector>, String> {
    data_lines(path.as_ref())?
        .into_iter()
        .map(|c| {
            if c.len() != MDOC_AGE_COLUMNS {
                return Err(format!("mdoc-age line has {} columns", c.len()));
            }
            let order = c[18]
                .split(',')
                .map(ItemKey::parse)
                .collect::<Result<Vec<_>, _>>()?;
            let item_key_order: [ItemKey; 4] = order
                .try_into()
                .map_err(|_| "item_key_order must have 4 keys".to_owned())?;
            Ok(MdocAgeVector {
                idx: num(&c[0])?,
                now: c[1].clone(),
                doc_type: c[2].clone(),
                issuer_pkx: hex_array(&c[3])?,
                issuer_pky: hex_array(&c[4])?,
                mso: hex(&c[5])?,
                issuer_sig: hex_array(&c[6])?,
                challenge: hex(&c[7])?,
                device_sig: hex_array(&c[8])?,
                off_valid_until: num(&c[9])?,
                off_device_key: num(&c[10])?,
                off_dk_x: num(&c[11])?,
                off_dk_y: num(&c[12])?,
                digest_id: num(&c[13])?,
                dg_key_off: num(&c[14])?,
                dg_key_len: num(&c[15])?,
                digest: hex_array(&c[16])?,
                namespace: c[17].clone(),
                item_key_order,
                salt_len: num(&c[19])?,
                item_salt_off: num(&c[20])?,
                item_eid_off: num(&c[21])?,
                item_ev_off: num(&c[22])?,
                item: hex(&c[23])?,
            })
        })
        .collect()
}
