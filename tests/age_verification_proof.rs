#![cfg(feature = "age-verification")]
//! End-to-end prove/verify of the validUntil relation (3) through the
//! age-verification adapter (`age_verification::{relation, proof}`).

use bitz::piop::spartan::age_verification::{
    circuit::ValidUntilLayout,
    proof::{PreparedValidUntil, prepare_valid_until},
    reference::*,
    relation::AvWitness,
    vectors::{ValidUntilVector, load_valid_until, parse_iso_unix},
};
use bitz::piop::spartan::profile::Lambda100;
use bitz::transcript::Blake3Transcript;

const PERIOD: u64 = 1 << 40;

fn vectors() -> Vec<ValidUntilVector> {
    load_valid_until(format!(
        "{}/tests/data/longfellow/valid_until_vectors.txt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap()
}

fn setup(v: &ValidUntilVector) -> (ValidUntilIndex, ValidUntilStatement, ValidUntilWitness) {
    let i = ValidUntilIndex { m: v.mso.len(), prefix: VALID_UNTIL_PREFIX.to_vec() };
    let x = ValidUntilStatement {
        validity_period: PERIOD,
        current_unix_time: parse_iso_unix(&v.now).unwrap() as u64,
    };
    let w = generate_valid_until_witness(&i, &v.mso, v.off_valid_until).unwrap();
    (i, x, w)
}

fn transcript() -> Blake3Transcript {
    Blake3Transcript::new()
}

fn prove_ok(p: &PreparedValidUntil, x: &ValidUntilStatement, w: &AvWitness) -> Result<(), String> {
    let hint = p.commit(w).map_err(|e| e.to_string())?;
    let proof = p.prove(&mut transcript(), x, w, &hint).map_err(|e| e.to_string())?;
    p.verify(&mut transcript(), x, &hint.commitment, &proof).map_err(|e| e.to_string())
}

/// Honest proofs on accepted vectors: three small ones and the largest `m`.
#[test]
fn valid_until_prove_verify_vectors() {
    let vs: Vec<_> = vectors().into_iter().filter(|v| v.now_le_valid_until).collect();
    assert!(vs.len() >= 4);
    let mut pick: Vec<&ValidUntilVector> = vs.iter().take(3).collect();
    let largest = vs.iter().max_by_key(|v| v.mso.len()).unwrap();
    if !pick.iter().any(|v| v.idx == largest.idx) {
        pick.push(largest);
    }
    for v in pick {
        let (i, x, w) = setup(v);
        assert!(check_valid_until(&i, &x, &w).is_ok());
        let p = prepare_valid_until::<Lambda100>(&i).unwrap();
        let c = p.relation.circuit();
        eprintln!(
            "idx {} m {}: bool {} lifts {} rows {} (linear {}) nnz {:?} gate_vars {} f {:?} h {:?} defect {}",
            v.idx, i.m, c.bool_witness, c.lifts, c.rows, c.linear_rows, c.nnz, c.gate_vars,
            c.f_layout, c.h_layout, c.defect_bits
        );
        let aw = p.witness(&x, &w).unwrap();
        prove_ok(&p, &x, &aw).unwrap_or_else(|e| panic!("idx {}: {e}", v.idx));
    }
}

/// Changed statement, corrupted proof and a wrong witness are rejected.
#[test]
fn valid_until_rejections() {
    let vs = vectors();
    let v = vs.iter().find(|v| v.now_le_valid_until).unwrap();
    let (i, x, w) = setup(v);
    let p = prepare_valid_until::<Lambda100>(&i).unwrap();
    let aw = p.witness(&x, &w).unwrap();
    let hint = p.commit(&aw).unwrap();
    let proof = p.prove(&mut transcript(), &x, &aw, &hint).unwrap();
    p.verify(&mut transcript(), &x, &hint.commitment, &proof).unwrap();

    // Statement changes.
    for x2 in [
        ValidUntilStatement { current_unix_time: x.current_unix_time + 1, ..x },
        ValidUntilStatement { validity_period: x.validity_period + 1, ..x },
        ValidUntilStatement { current_unix_time: x.current_unix_time ^ (1 << 40), ..x },
    ] {
        assert!(p.verify(&mut transcript(), &x2, &hint.commitment, &proof).is_err(), "{x2:?}");
    }

    // Corrupted proofs.
    let mut bad = proof.clone();
    bad.prefix_mut().terminal_nonce ^= 1;
    assert!(p.verify(&mut transcript(), &x, &hint.commitment, &bad).is_err());
    let bytes = proof.bitz().to_bytes();
    let mut flipped = 0;
    for pos in [bytes.len() / 3, bytes.len() / 2, bytes.len() - 9] {
        let mut b = bytes.clone();
        b[pos] ^= 0x10;
        if let Some(op) = bitz::piop::spartan::protocol::bitz_opener::BitZOpeningProof::from_bytes(&b) {
            let mut bad = proof.clone();
            *bad.bitz_mut() = op;
            assert!(p.verify(&mut transcript(), &x, &hint.commitment, &bad).is_err(), "pos {pos}");
            flipped += 1;
        }
    }
    assert!(flipped > 0);

    // Proof for another commitment.
    let other = {
        let mut f = aw.source_bits().to_vec();
        let k = f.len() - 1;
        f[k] ^= true; // a padding cell: same relation, different commitment
        p.commit(&AvWitness::from_source_bits(p.relation.circuit(), f)).unwrap()
    };
    assert!(p.verify(&mut transcript(), &x, &other.commitment, &proof).is_err());

    // Wrong witnesses: a separator byte of the window, and an expired statement.
    let l = ValidUntilLayout::new(&i);
    let mut f = aw.source_bits().to_vec();
    f[1 + l.mso() + 8 * (w.addr0 + VALID_UNTIL_PREFIX.len() + 2 + 4) + 7] ^= true;
    let bad_w = AvWitness::from_source_bits(p.relation.circuit(), f);
    assert!(prove_ok(&p, &x, &bad_w).is_err());

    let unix = parse_iso_unix(&v.valid_until).unwrap() as u64;
    let expired = ValidUntilStatement { current_unix_time: unix + 1, ..x };
    assert!(check_valid_until(&i, &expired, &w).is_err());
    let aw2 = p.witness(&expired, &w).unwrap();
    assert!(prove_ok(&p, &expired, &aw2).is_err());
    // A proof for `x` does not verify for the expired statement either.
    assert!(p.verify(&mut transcript(), &expired, &hint.commitment, &proof).is_err());
}

/// A vector whose credential is expired at `now` has no accepting proof.
#[test]
fn valid_until_expired_vector_rejected() {
    let vs = vectors();
    let Some(v) = vs.iter().find(|v| !v.now_le_valid_until) else { return };
    let (i, x, w) = setup(v);
    let p = prepare_valid_until::<Lambda100>(&i).unwrap();
    let aw = p.witness(&x, &w).unwrap();
    assert!(prove_ok(&p, &x, &aw).is_err());
}
