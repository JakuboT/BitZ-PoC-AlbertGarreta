#![cfg(feature = "age-verification")]
//! Tests of the native reference oracles on the Longfellow-derived vectors.

use bitz::piop::spartan::age_verification::{
    reference::*,
    vectors::{
        MdocAgeVector, ValidUntilVector, civil_to_unix, load_mdoc_age, load_valid_until,
        parse_iso_unix,
    },
};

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

fn vu_setup(v: &ValidUntilVector) -> (ValidUntilIndex, ValidUntilStatement) {
    (
        ValidUntilIndex { m: v.mso.len(), prefix: VALID_UNTIL_PREFIX.to_vec() },
        ValidUntilStatement {
            validity_period: PERIOD,
            current_unix_time: parse_iso_unix(&v.now).unwrap() as u64,
        },
    )
}

#[test]
fn valid_until_vectors() {
    let vs = vu_vectors();
    assert_eq!(vs.len(), 26);
    for v in &vs {
        let (i, x) = vu_setup(v);
        let w = generate_valid_until_witness(&i, &v.mso, v.off_valid_until).unwrap();
        let d = v.off_valid_until + VALID_UNTIL_PREFIX.len() + 2;
        assert_eq!(&v.mso[d..d + 20], v.valid_until.as_bytes(), "idx {}", v.idx);
        // the PDF's UNIX formula agrees with the independent civil-date conversion
        let f = date_fields(VALID_UNTIL_PREFIX.len(), &v.mso[v.off_valid_until..][..i.window_len()]);
        assert_eq!(unix_from_fields(&f, &w.div), i128::from(parse_iso_unix(&v.valid_until).unwrap()));
        let res = check_valid_until(&i, &x, &w);
        if v.now_le_valid_until {
            assert_eq!(res, Ok(()), "idx {}", v.idx);
        } else {
            assert_eq!(res, Err(Violation::TimeWindow), "idx {}", v.idx);
        }
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

fn days_in_month(y: u64, m: u64) -> u64 {
    match m {
        2 if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

#[test]
fn unix_formula_random_dates() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let prefix = VALID_UNTIL_PREFIX.to_vec();
    for _ in 0..3000 {
        let y = 2000 + rng.next(100);
        let mo = 1 + rng.next(12);
        let d = 1 + rng.next(days_in_month(y, mo));
        let (h, mi, s) = (rng.next(24), rng.next(60), rng.next(60));
        let iso = format!("{y:04}-{mo:02}-{d:02}T{h:02}:{mi:02}:{s:02}Z");
        let mut mso = vec![0xaa; 7];
        mso.extend_from_slice(&prefix);
        mso.extend_from_slice(&[0xc0, 0x74]);
        mso.extend_from_slice(iso.as_bytes());
        mso.extend_from_slice(&[0xbb; 5]);
        let i = ValidUntilIndex { m: mso.len(), prefix: prefix.clone() };
        let u = civil_to_unix(y as i64, mo as i64, d as i64, h as i64, mi as i64, s as i64);
        let w = generate_valid_until_witness(&i, &mso, 7).unwrap();
        // exact boundaries: now = u (diff 0, period 1) ok; now = u+1 fails; now = u-1, period 1 fails
        let ok = |now: i64, period: u64| {
            let x = ValidUntilStatement { validity_period: period, current_unix_time: now as u64 };
            check_valid_until(&i, &x, &w)
        };
        assert_eq!(ok(u, 1), Ok(()), "{iso}");
        assert_eq!(ok(u - 5, 6), Ok(()), "{iso}");
        assert_eq!(ok(u - 5, 5), Err(Violation::TimeWindow), "{iso}");
        assert_eq!(ok(u + 1, PERIOD), Err(Violation::TimeWindow), "{iso}");
    }
}

#[test]
fn valid_until_tamper() {
    let vs = vu_vectors();
    let v = vs.iter().find(|v| v.now_le_valid_until).unwrap();
    let (i, x) = vu_setup(v);
    let w = generate_valid_until_witness(&i, &v.mso, v.off_valid_until).unwrap();
    let d = v.off_valid_until + VALID_UNTIL_PREFIX.len() + 2;
    let tweak = |f: &dyn Fn(&mut ValidUntilWitness)| {
        let mut t = w.clone();
        f(&mut t);
        check_valid_until(&i, &x, &t)
    };
    // non-digit in a digit position, wrong separator, wrong tag
    assert_eq!(tweak(&|t| t.mso[d + 3] = b'a'), Err(Violation::DateFormat));
    assert_eq!(tweak(&|t| t.mso[d + 4] = b'/'), Err(Violation::DateFormat));
    assert_eq!(tweak(&|t| t.mso[d - 1] = 0x75), Err(Violation::DateFormat));
    assert_eq!(tweak(&|t| t.mso[d - 12] = b'x'), Err(Violation::PrefixMismatch));
    // month 13 / 00, year 1999
    assert_eq!(tweak(&|t| { t.mso[d + 5] = b'0'; t.mso[d + 6] = b'0' }), Err(Violation::MonthRange));
    assert_eq!(tweak(&|t| { t.mso[d + 5] = b'1'; t.mso[d + 6] = b'3' }), Err(Violation::MonthRange));
    assert_eq!(tweak(&|t| { t.mso[d + 2] = b'9'; t.mso[d + 3] = b'9'; t.mso[d + 1] = b'9'; t.mso[d] = b'1' }),
        Err(Violation::YearRange));
    // a changed year with stale quotients, a wrong remainder
    assert!(matches!(tweak(&|t| t.mso[d + 3] = b'0'), Err(Violation::Division(_))));
    assert_eq!(tweak(&|t| t.div.r4 += 4), Err(Violation::Division("4")));
    assert_eq!(tweak(&|t| t.div.qt400 += 1), Err(Violation::Division("t400")));
    // window / length
    assert_eq!(tweak(&|t| t.addr0 = i.m), Err(Violation::WindowOutOfRange("validUntil")));
    assert_eq!(tweak(&|t| t.addr0 -= 1), Err(Violation::PrefixMismatch));
    assert_eq!(tweak(&|t| { t.mso.pop(); }), Err(Violation::BadLength("mso")));
    // now outside the window
    let late = ValidUntilStatement { current_unix_time: x.current_unix_time + PERIOD, ..x };
    assert_eq!(check_valid_until(&i, &late, &w), Err(Violation::TimeWindow));
}

fn mdoc_setup(v: &MdocAgeVector) -> (MdocAgeIndex, MdocAgeStatement, MdocAgeWitness) {
    let i = MdocAgeIndex::from_vector(v);
    let x = MdocAgeStatement::from_vector(v, PERIOD).unwrap();
    let w = generate_mdoc_age_witness(&i, v).unwrap();
    (i, x, w)
}

#[test]
fn mdoc_age_vectors() {
    let vs = mdoc_vectors();
    assert_eq!(vs.len(), 20);
    assert!(vs.iter().all(|v| v.mso.len() <= MSO_MAX_LEN));
    for v in &vs {
        let (i, x, w) = mdoc_setup(v);
        // reconstructed item matches the vector's bytes, offsets and digest
        let item = build_item(&i.item_key_order, v.digest_id, &w.salt);
        assert_eq!(item, v.item, "idx {}", v.idx);
        assert_eq!(element_digest(&item), v.digest, "idx {}", v.idx);
        assert_eq!(&item[v.item_ev_off..=v.item_ev_off], [0xf5]);
        assert_eq!(&item[v.item_eid_off..][..12], b"\x6bage_over_18");
        assert_eq!(check_mdoc_age(&i, &x, &w), Ok(()), "idx {}", v.idx);
    }
}

#[test]
fn mdoc_age_tamper() {
    let vs = mdoc_vectors();
    let v = &vs[0];
    let (i, x, w) = mdoc_setup(v);
    let run = |f: &dyn Fn(&MdocAgeIndex, &mut MdocAgeStatement, &mut MdocAgeWitness)| {
        let (mut ti, mut tx, mut tw) = (i.clone(), x.clone(), w.clone());
        f(&ti, &mut tx, &mut tw);
        let _ = &mut ti;
        check_mdoc_age(&ti, &tx, &tw)
    };
    // time
    assert_eq!(run(&|_, x, _| x.current_unix_time += PERIOD), Err(Violation::TimeWindow));
    assert_eq!(run(&|_, x, _| x.validity_period = 1), Err(Violation::TimeWindow));
    // MSO content changed -> issuer signature fails
    assert_eq!(run(&|_, _, w| w.mso_buf[w.addr[0] + 20] ^= 1), Err(Violation::Signature(Signer::Issuer)));
    // wrong m / padding
    assert_eq!(run(&|_, _, w| w.m += 1), Err(Violation::ShaPadding));
    assert_eq!(run(&|_, _, w| w.m -= 1), Err(Violation::ShaPadding));
    assert_eq!(run(&|_, _, w| w.mso_buf[w.m] = 0), Err(Violation::ShaPadding));
    let last = (v.mso.len() + 9).div_ceil(64) * 64 - 1;
    assert_eq!(run(&|_, _, w| w.mso_buf[last] ^= 1), Err(Violation::ShaPadding));
    assert_eq!(run(&|i, _, w| w.m = i.mso_max_len + 1), Err(Violation::BadLength("m")));
    // bytes after the last real block are unconstrained
    assert_eq!(run(&|_, _, w| *w.mso_buf.last_mut().unwrap() = 7), Ok(()));
    // windows
    assert_eq!(run(&|_, _, w| w.addr[0] -= 1), Err(Violation::PrefixMismatch));
    assert_eq!(run(&|_, _, w| w.addr[1] += 1), Err(Violation::DeviceKeyWindow));
    assert_eq!(run(&|_, _, w| w.addr[2] += 1), Err(Violation::DigestWindow));
    assert_eq!(run(&|_, _, w| w.addr[1] = w.m), Err(Violation::WindowOutOfRange("deviceKey")));
    // element: wrong salt / digest id / key order
    assert_eq!(run(&|_, _, w| w.salt[0] ^= 1), Err(Violation::ElementDigest));
    assert_eq!(run(&|_, _, w| w.digest_id += 1), Err(Violation::DigestWindow));
    assert_eq!(run(&|_, _, w| { w.salt.pop(); }), Err(Violation::ElementLayout));
    // issuer signature: wrong s (hints recomputed), wrong inverse, wrong key
    assert_eq!(
        run(&|_, _, w| {
            let mut rs = w.issuer_sig.rs;
            rs[63] ^= 1;
            w.issuer_sig = SigWitness::with_hints(rs).unwrap();
        }),
        Err(Violation::Signature(Signer::Issuer))
    );
    assert_eq!(run(&|_, _, w| w.issuer_sig.r_inv[31] ^= 1), Err(Violation::InverseHint(Signer::Issuer)));
    assert_eq!(run(&|_, _, w| w.challenge_sig.s_inv[0] ^= 1), Err(Violation::InverseHint(Signer::Device)));
    assert_eq!(run(&|_, x, _| x.issuer_pk.0[0] ^= 1), Err(Violation::PointNotOnCurve(Signer::Issuer)));
    assert_eq!(run(&|_, x, _| x.issuer_pk = (vs[2].issuer_pkx, vs[2].issuer_pky)),
        Err(Violation::Signature(Signer::Issuer)));
    assert_eq!(run(&|_, _, w| w.issuer_sig.rs[..32].fill(0)), Err(Violation::SignatureRange(Signer::Issuer)));
    // device signature: wrong challenge, swapped signature
    assert_eq!(run(&|_, x, _| x.verifier_challenge[0] ^= 1), Err(Violation::Signature(Signer::Device)));
    assert_eq!(
        run(&|_, _, w| w.challenge_sig = SigWitness::with_hints(vs[1].device_sig).unwrap()),
        Err(Violation::Signature(Signer::Device))
    );
}
