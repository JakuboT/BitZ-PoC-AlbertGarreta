#![cfg(feature = "age-verification")]
//! End-to-end prove/verify of the mdoc age-over-18 relation (4)/(5) through
//! the age-verification adapter (`age_verification::mdoc`). Heavy (≈3.5 M
//! `bitz` columns per proof): run with `--test-threads=1`.

use bitz::piop::spartan::age_verification::{
    mdoc::{PreparedMdocAge, prepare_mdoc_age},
    reference::*,
    relation::AvWitness,
    vectors::{MdocAgeVector, load_mdoc_age},
};
use bitz::piop::spartan::profile::Lambda100;
use bitz::transcript::Blake3Transcript;

const PERIOD: u64 = 1 << 40;

fn vectors() -> Vec<MdocAgeVector> {
    load_mdoc_age(format!(
        "{}/tests/data/longfellow/mdoc_age_vectors.txt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap()
}

fn setup(v: &MdocAgeVector) -> (MdocAgeIndex, MdocAgeStatement, MdocAgeWitness) {
    let i = MdocAgeIndex::from_vector(v);
    let x = MdocAgeStatement::from_vector(v, PERIOD).unwrap();
    let w = generate_mdoc_age_witness(&i, v).unwrap();
    (i, x, w)
}

fn transcript() -> Blake3Transcript {
    Blake3Transcript::new()
}

fn prove_ok(p: &PreparedMdocAge, x: &MdocAgeStatement, w: &AvWitness) -> Result<(), String> {
    let hint = p.commit(w).map_err(|e| e.to_string())?;
    let proof = p.prove(&mut transcript(), x, w, &hint).map_err(|e| e.to_string())?;
    p.verify(&mut transcript(), x, &hint.commitment, &proof).map_err(|e| e.to_string())
}

/// Honest proofs: two vectors sharing an index (one preparation), the
/// largest `m` (3-byte digest id, 20-byte salt) and a permuted item key order.
#[test]
fn mdoc_age_prove_verify_vectors() {
    let vs = vectors();
    let by_idx = |k: usize| vs.iter().find(|v| v.idx == k).unwrap();
    let largest = vs.iter().max_by_key(|v| v.mso.len()).unwrap();
    let permuted = vs.iter().find(|v| v.idx == 13).unwrap();
    assert_ne!(permuted.item_key_order, by_idx(0).item_key_order);
    for group in [vec![by_idx(0), by_idx(3)], vec![largest], vec![permuted]] {
        let i = MdocAgeIndex::from_vector(group[0]);
        let p = prepare_mdoc_age::<Lambda100>(&i).unwrap();
        let c = p.relation.circuit();
        eprintln!(
            "index {:?}: bool {} lifts {} rows {} (linear {}) nnz {:?} gate_vars {} s {} cols {} f {:?} h {:?} defect {}",
            i, c.bool_witness, c.lifts, c.rows, c.linear_rows, c.nnz, c.gate_vars, c.selector_vars,
            c.spartan_columns(), c.f_layout, c.h_layout, c.defect_bits
        );
        for v in group {
            let (i2, x, w) = setup(v);
            assert_eq!(i2, i);
            assert_eq!(check_mdoc_age(&i, &x, &w), Ok(()));
            let aw = p.witness(&x, &w).unwrap();
            prove_ok(&p, &x, &aw).unwrap_or_else(|e| panic!("idx {}: {e}", v.idx));
            eprintln!("idx {} m {}: ok", v.idx, v.mso.len());
        }
    }
}

/// Changed statements, corrupted proofs, another commitment and a wrong
/// witness are rejected.
#[test]
fn mdoc_age_rejections() {
    let vs = vectors();
    let v = &vs[0];
    let (i, x, w) = setup(v);
    let p = prepare_mdoc_age::<Lambda100>(&i).unwrap();
    let aw = p.witness(&x, &w).unwrap();
    let hint = p.commit(&aw).unwrap();
    let proof = p.prove(&mut transcript(), &x, &aw, &hint).unwrap();
    p.verify(&mut transcript(), &x, &hint.commitment, &proof).unwrap();

    // Statement changes: now, period, challenge, issuer key (x and y).
    let mut changed = vec![
        MdocAgeStatement { current_unix_time: x.current_unix_time + 1, ..x.clone() },
        MdocAgeStatement { validity_period: x.validity_period + 1, ..x.clone() },
    ];
    let mut c = x.clone();
    c.verifier_challenge[0] ^= 1;
    changed.push(c);
    let mut c = x.clone();
    c.verifier_challenge.push(0);
    changed.push(c);
    let mut c = x.clone();
    c.issuer_pk.0[31] ^= 1;
    changed.push(c);
    let mut c = x.clone();
    c.issuer_pk.1[0] ^= 0x80;
    changed.push(c);
    for x2 in &changed {
        assert!(p.verify(&mut transcript(), x2, &hint.commitment, &proof).is_err(), "{x2:?}");
    }

    // Corrupted proofs.
    let mut bad = proof.clone();
    bad.prefix_mut().terminal_nonce ^= 1;
    assert!(p.verify(&mut transcript(), &x, &hint.commitment, &bad).is_err());
    let mut bad = proof.clone();
    bad.prefix_mut().initial_nonce ^= 1;
    assert!(p.verify(&mut transcript(), &x, &hint.commitment, &bad).is_err());
    let bytes = proof.bitz().to_bytes();
    let mut flipped = 0;
    for pos in [bytes.len() / 4, bytes.len() / 2, bytes.len() - 9] {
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

    // Proof for another commitment (a padding cell flipped).
    let mut f = aw.source_bits().to_vec();
    let k = f.len() - 1;
    f[k] ^= true;
    let other = p.commit(&AvWitness::from_source_bits(p.relation.circuit(), f)).unwrap();
    assert!(p.verify(&mut transcript(), &x, &other.commitment, &proof).is_err());

    // Wrong witnesses: a corrupted issuer signature (honest witgen of the
    // rest), and a statement the credential does not satisfy (expired).
    let mut w_bad = w.clone();
    w_bad.issuer_sig.rs[40] ^= 1;
    w_bad.issuer_sig = SigWitness::with_hints(w_bad.issuer_sig.rs).unwrap();
    assert!(check_mdoc_age(&i, &x, &w_bad).is_err());
    if let Ok(aw_bad) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| p.witness(&x, &w_bad).unwrap())) {
        assert!(prove_ok(&p, &x, &aw_bad).is_err());
    }
    let expired = MdocAgeStatement { current_unix_time: x.current_unix_time + PERIOD, validity_period: 1, ..x.clone() };
    assert!(check_mdoc_age(&i, &expired, &w).is_err());
    let aw2 = p.witness(&expired, &w).unwrap();
    assert!(prove_ok(&p, &expired, &aw2).is_err());
}

fn peak_rss_mib() -> f64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<f64>().ok())
        .map_or(f64::NAN, |kb| kb / 1024.0)
}

/// Matrix sizes of the generated circuit and the peak memory of generation.
#[test]
#[ignore = "diagnostic"]
fn mdoc_age_matrix_sizes() {
    use bitz::piop::spartan::age_verification::{circuit::{MdocAgeLayout, mdoc_age_circuit}};
    use circuit::constraints::ConstraintGenerator;
    let v = &vectors()[0];
    let i = MdocAgeIndex::from_vector(v);
    let n = MdocAgeLayout::new(&i).input_bits();
    let mut g = ConstraintGenerator::new(n);
    let inputs: Vec<_> = (0..n).map(|k| g.input(k)).collect();
    mdoc_age_circuit(&mut g, &i, &inputs);
    eprintln!("generated: peak {:.0} MiB", peak_rss_mib());
    let m = g.into_matrices();
    eprintln!(
        "M {}x{} nnz {}; A {} B {} C {}; peak {:.0} MiB",
        m.m.row_count(), m.m.column_count(), m.m.nnz(), m.a.nnz(), m.b.nnz(), m.c.nnz(), peak_rss_mib()
    );
}
