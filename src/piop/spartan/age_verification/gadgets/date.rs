//! validUntil date: `c0 74 "YYYY-MM-DDThh:mm:ssZ"` -> UNIX time and the time
//! window `0 <= UNIX - now < period` (relation (3), constraints 4-10, with the
//! approved format checks).
//!
//! * Constant bytes (`c0 74`, separators, high nibble `0x3` of the 14 digits)
//!   and `digit <= 9` (`b8 AND b4 = 0`, `b8 AND b2 = 0`) go into the caller's
//!   [`NonNegSum`] row.
//! * `P_year .. P_second` are linear in the lifted nibble bits.
//! * Month: one-hot `mu_1..mu_12` (`sum mu = 1`, `sum j mu_j = M`), so
//!   `M in [1, 12]` and `L(M) = sum CUM[j] mu_j` is linear.
//! * Six divisions `v = d q + r` with hinted bit-decomposed `q, r`, and
//!   `d - 1 - r >= 0` via slack bits when `d` is not a power of two; the
//!   tilde divisions force `Y >= 2000`.
//! * `f_d = [r_d = 0]` (`d = 4, 100, 400`): hint bit, `f AND r_i = 0` (sum
//!   row) and `r - 1 + f >= 0` (slack bits).
//! * `c = (f4 - f100 + f400) * (mu_1 + mu_2)`: the only rank-1 row.
//! * `UNIX - now` and `period - 1 - (UNIX - now)` are 64-bit decompositions.
//!
//! `now` and `period` are 64-bit little-endian Boolean inputs (the adapter
//! binds them to the public statement).

use std::sync::Arc;

use super::{
    Bytes, HintFn, NonNegSum, SL, WL, ZW, assert_zero_w, cw, hint_uint, kw, le_value, lift,
    lift_uint_w, pack_bytes,
};
use crate::piop::spartan::age_verification::reference::{
    CUMULATIVE_DAYS, DATE_BYTES, DIGIT_POSITIONS, DateFields, DivWitness, SEPARATORS, TAIL_BYTES,
    unix_from_fields,
};
use circuit::Circuit;
use num_traits::Zero;

/// Native values derived from the 20 date bytes (for hints).
#[derive(Clone, Copy, Debug)]
pub struct DateNative {
    pub fields: DateFields,
    pub div: DivWitness,
    pub flags: [bool; 3],
    pub c: bool,
    pub unix: i128,
}

/// Decodes the date natively; never panics (garbage in, garbage out).
pub fn date_native(date: &[u8]) -> DateNative {
    let d = |i: usize| i128::from(date[DIGIT_POSITIONS[i]] & 15);
    let fields = DateFields {
        year: 1000 * d(0) + 100 * d(1) + 10 * d(2) + d(3),
        month: 10 * d(4) + d(5),
        day: 10 * d(6) + d(7),
        hour: 10 * d(8) + d(9),
        minute: 10 * d(10) + d(11),
        second: 10 * d(12) + d(13),
    };
    let div = DivWitness::from_year(fields.year);
    let flags = [div.r4 == 0, div.r100 == 0, div.r400 == 0];
    let leap = i128::from(flags[0]) - i128::from(flags[1]) + i128::from(flags[2]);
    let c = leap == 1 && (1..=2).contains(&fields.month);
    let unix = if (1..=12).contains(&fields.month) { unix_from_fields(&fields, &div) } else { 0 };
    DateNative { fields, div, flags, c, unix }
}

/// Lifted date gadget output (for tests / composition).
pub struct DateOut<CS: Circuit> {
    /// `UNIX(Y, M, D, h, mi, s)` as a wide linear combination.
    pub unix: ZW<CS>,
}

/// Division `value = d q + r`: hint widths and native accessors.
struct Div {
    d: i64,
    qbits: usize,
    rbits: usize,
    /// offset subtracted from `Y`.
    off: i64,
    get: fn(&DivWitness) -> (u64, u64),
}

const DIVS: [Div; 6] = [
    Div { d: 4, qbits: 12, rbits: 2, off: 0, get: |w| (w.q4, w.r4) },
    Div { d: 100, qbits: 7, rbits: 7, off: 0, get: |w| (w.q100, w.r100) },
    Div { d: 400, qbits: 5, rbits: 9, off: 0, get: |w| (w.q400, w.r400) },
    Div { d: 4, qbits: 11, rbits: 2, off: 1972, get: |w| (w.qt4, w.rt4) },
    Div { d: 100, qbits: 7, rbits: 7, off: 2000, get: |w| (w.qt100, w.rt100) },
    Div { d: 400, qbits: 5, rbits: 9, off: 2000, get: |w| (w.qt400, w.rt400) },
];

/// The date gadget on `tail` (22 bytes: `c0 74` + date).  `now`/`period` are
/// 64 little-endian bits each.
pub fn date_gadget<CS: Circuit>(
    cs: &mut CS,
    acc: &mut NonNegSum<CS>,
    tail: &Bytes<CS>,
    now: &[CS::Bool],
    period: &[CS::Bool],
) -> DateOut<CS> {
    assert_eq!(tail.len(), TAIL_BYTES);
    assert_eq!((now.len(), period.len()), (64, 64));
    // Format: constants and digits.
    acc.bytes_eq(tail, 0, &[0xc0, 0x74]);
    let date = tail.slice(2, DATE_BYTES);
    for &(o, ch) in &SEPARATORS {
        acc.bytes_eq(&date, o, &[ch]);
    }
    for &o in &DIGIT_POSITIONS {
        for (k, e) in [false, false, true, true].into_iter().enumerate() {
            acc.bit_eq(&date.bit_z(o, k), e);
        }
        let (b8, b4, b2) = (date.bit(o, 4), date.bit(o, 5), date.bit(o, 6));
        let (z8, z4, z2) = (date.bit_z(o, 4), date.bit_z(o, 5), date.bit_z(o, 6));
        acc.and_zero(cs, &b8, &z8, &b4, &z4);
        acc.and_zero(cs, &b8, &z8, &b2, &z2);
    }
    let digit = |i: usize| -> ZW<CS> {
        let o = DIGIT_POSITIONS[i];
        (4..8).fold(ZW::<CS>::zero(), |a, k| a + date.bit_z(o, k) * kw::<CS>(1 << (7 - k)))
    };
    let two = |i: usize| digit(i) * kw::<CS>(10) + digit(i + 1);
    let year = digit(0) * kw::<CS>(1000) + digit(1) * kw::<CS>(100) + two(2);
    let (month, day, hour, minute, second) = (two(4), two(6), two(8), two(10), two(12));

    let date_bits = Arc::new(date.bits(0, DATE_BYTES));
    let native = |f: fn(&DateNative) -> u64| -> Arc<HintFn> {
        Arc::new(move |v: &[bool]| f(&date_native(&pack_bytes(v))))
    };

    // Month one-hot.
    let mut mu = Vec::with_capacity(12);
    for j in 1..=12u64 {
        let f: Arc<HintFn> =
            Arc::new(move |v: &[bool]| u64::from(date_native(&pack_bytes(v)).fields.month == j as i128));
        let b = hint_uint(cs, 1, &date_bits, &f).remove(0);
        let z = lift(cs, &b);
        mu.push(cs.sign_extend_z::<SL, WL>(z));
    }
    let sum_mu = mu.iter().cloned().fold(ZW::<CS>::zero(), |a, z| a + z);
    assert_zero_w(cs, sum_mu - cw::<CS>(1));
    let weighted = mu.iter().enumerate().fold(ZW::<CS>::zero(), |a, (j, z)| a + z.clone() * kw::<CS>(j as i64 + 1));
    assert_zero_w(cs, weighted - month);
    let cum = mu
        .iter()
        .zip(CUMULATIVE_DAYS)
        .fold(ZW::<CS>::zero(), |a, (z, c)| a + z.clone() * kw::<CS>(c as i64));

    // Divisions.
    let mut qs = Vec::new();
    let mut flags = Vec::new();
    for (idx, dv) in DIVS.iter().enumerate() {
        let get = dv.get;
        let qmask = (1u64 << dv.qbits) - 1;
        let fq: Arc<HintFn> = Arc::new(move |v: &[bool]| get(&date_native(&pack_bytes(v)).div).0 & qmask);
        let fr: Arc<HintFn> = Arc::new(move |v: &[bool]| get(&date_native(&pack_bytes(v)).div).1);
        let q = hint_uint(cs, dv.qbits, &date_bits, &fq);
        let r = hint_uint(cs, dv.rbits, &date_bits, &fr);
        let qz = lift_uint_w(cs, &q);
        let r_lifts: Vec<ZW<CS>> = r
            .iter()
            .map(|b| {
                let z = lift(cs, b);
                cs.sign_extend_z::<SL, WL>(z)
            })
            .collect();
        let rz = r_lifts
            .iter()
            .enumerate()
            .fold(ZW::<CS>::zero(), |a, (i, z)| a + z.clone() * kw::<CS>(1 << i));
        let value = year.clone() - cw::<CS>(dv.off);
        assert_zero_w(cs, value - qz.clone() * kw::<CS>(dv.d) - rz.clone());
        if !(dv.d as u64).is_power_of_two() {
            let d = dv.d as u64;
            let fs: Arc<HintFn> = Arc::new(move |v: &[bool]| d - 1 - get(&date_native(&pack_bytes(v)).div).1);
            let s = hint_uint(cs, dv.rbits, &date_bits, &fs);
            let sz = lift_uint_w(cs, &s);
            assert_zero_w(cs, cw::<CS>(dv.d - 1) - rz.clone() - sz);
        }
        if idx < 3 {
            // f = [r = 0].
            let ff: Arc<HintFn> =
                Arc::new(move |v: &[bool]| u64::from(date_native(&pack_bytes(v)).flags[idx]));
            let f = hint_uint(cs, 1, &date_bits, &ff).remove(0);
            let fz = lift(cs, &f);
            let fz = cs.sign_extend_z::<SL, WL>(fz);
            for (b, z) in r.iter().zip(&r_lifts) {
                acc.and_zero(cs, &f, &fz, b, z);
            }
            let fs: Arc<HintFn> = Arc::new(move |v: &[bool]| {
                let n = date_native(&pack_bytes(v));
                (get(&n.div).1 + u64::from(n.flags[idx])).wrapping_sub(1)
            });
            let s = hint_uint(cs, dv.rbits, &date_bits, &fs);
            let sz = lift_uint_w(cs, &s);
            assert_zero_w(cs, rz - cw::<CS>(1) + fz.clone() - sz);
            flags.push(fz);
        }
        qs.push(qz);
    }

    // c = leap * [M <= 2].
    let c_bit = hint_uint(cs, 1, &date_bits, &native(|n| u64::from(n.c))).remove(0);
    let c = lift(cs, &c_bit);
    let c = cs.sign_extend_z::<SL, WL>(c);
    let leap = flags[0].clone() - flags[1].clone() + flags[2].clone();
    cs.assert_r1c::<WL>(leap, mu[0].clone() + mu[1].clone(), c.clone());

    let leap_years = qs[3].clone() - qs[4].clone() + qs[5].clone() + cw::<CS>(1) - c;
    let unix = second
        + minute * kw::<CS>(60)
        + hour * kw::<CS>(3600)
        + (day - cw::<CS>(1)) * kw::<CS>(86_400)
        + cum * kw::<CS>(86_400)
        + (year - cw::<CS>(1970)) * kw::<CS>(365 * 86_400)
        + leap_years * kw::<CS>(86_400);

    // 0 <= unix - now < period.
    let mut deps = date.bits(0, DATE_BYTES);
    deps.extend_from_slice(now);
    deps.extend_from_slice(period);
    let deps = Arc::new(deps);
    let split = |v: &[bool]| {
        let n = date_native(&pack_bytes(&v[..8 * DATE_BYTES]));
        let now = le_value(&v[8 * DATE_BYTES..8 * DATE_BYTES + 64]);
        let per = le_value(&v[8 * DATE_BYTES + 64..]);
        let diff = (n.unix - i128::from(now)) as u64;
        (diff, per.wrapping_sub(1).wrapping_sub(diff))
    };
    let fd: Arc<HintFn> = Arc::new(move |v: &[bool]| split(v).0);
    let fe: Arc<HintFn> = Arc::new(move |v: &[bool]| split(v).1);
    let diff = hint_uint(cs, 64, &deps, &fd);
    let slack = hint_uint(cs, 64, &deps, &fe);
    let diff = lift_uint_w(cs, &diff);
    let slack = lift_uint_w(cs, &slack);
    let now_z = lift_uint_w(cs, now);
    let per_z = lift_uint_w(cs, period);
    assert_zero_w(cs, unix.clone() - now_z - diff.clone());
    assert_zero_w(cs, per_z - cw::<CS>(1) - diff - slack);
    DateOut { unix }
}
