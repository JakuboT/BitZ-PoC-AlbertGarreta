#![cfg(feature = "age-verification")]
//! Per-vector mdoc-age timings in the line format of BitZ-PoC's
//! `examples/mdoc_age.rs` (comparison driver). Optional env `AV_IDX=0,3,14`.
//! `RAYON_NUM_THREADS=1 cargo test --release --features age-verification
//!  --test age_verification_compare -- --ignored --nocapture`

use bitz::piop::spartan::age_verification::{mdoc::prepare_mdoc_age, reference::*, vectors::load_mdoc_age};
use bitz::piop::spartan::profile::Lambda100;
use bitz::transcript::Blake3Transcript;
use std::time::Instant;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

#[test]
#[ignore = "release measurement"]
fn mdoc_age_compare_all() {
    let vs = load_mdoc_age(format!(
        "{}/tests/data/longfellow/mdoc_age_vectors.txt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let only: Vec<usize> = std::env::var("AV_IDX")
        .map(|s| s.split(',').map(|x| x.trim().parse().unwrap()).collect())
        .unwrap_or_default();
    for v in vs.iter().filter(|v| only.is_empty() || only.contains(&v.idx)) {
        let i = MdocAgeIndex::from_vector(v);
        let x = MdocAgeStatement::from_vector(v, 1 << 40).unwrap();
        let w = generate_mdoc_age_witness(&i, v).unwrap();
        let t = Instant::now();
        let p = prepare_mdoc_age::<Lambda100>(&i).unwrap();
        let t_prep = ms(t);
        let t = Instant::now();
        let aw = p.witness(&x, &w).unwrap();
        let t_wit = ms(t);
        let t = Instant::now();
        let hint = p.commit(&aw).unwrap();
        let t_commit = ms(t);
        let t = Instant::now();
        let proof = p.prove(&mut Blake3Transcript::new(), &x, &aw, &hint).unwrap();
        let t_prove = ms(t);
        let t = Instant::now();
        p.verify(&mut Blake3Transcript::new(), &x, &hint.commitment, &proof)
            .expect("honest proof must verify");
        let t_verify = ms(t);
        let c = p.relation.circuit();
        println!(
            "ex{:02} m={} rows={} cols={} s={} prep={t_prep:.0}ms wit={t_wit:.0}ms commit={t_commit:.0}ms \
             prove={t_prove:.0}ms verify={t_verify:.0}ms proof={}B nnz={:?}",
            v.idx,
            v.mso.len(),
            c.rows,
            c.spartan_columns(),
            c.selector_vars,
            proof.size_bytes(p.relation.security()),
            c.nnz,
        );
    }
}
