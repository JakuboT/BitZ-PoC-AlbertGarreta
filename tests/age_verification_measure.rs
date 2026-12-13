#![cfg(all(feature = "age-verification", feature = "span-metrics"))]
//! Release phase measurement of the validUntil relation (3) and the mdoc-age
//! relation (4)/(5) on the largest-m vectors. Run single-threaded:
//! `RAYON_NUM_THREADS=1 cargo test --release --features age-verification,span-metrics
//!  --test age_verification_measure -- --ignored --nocapture`

use bitz::observability::{self, Interval, Recording};
use bitz::piop::spartan::age_verification::{
    mdoc::prepare_mdoc_age,
    proof::prepare_valid_until,
    reference::*,
    vectors::{load_mdoc_age, load_valid_until, parse_iso_unix},
};
use bitz::piop::spartan::profile::{Lambda100, Lambda128, IopSecurityProfile};
use bitz::transcript::Blake3Transcript;
use std::time::Instant;

fn report(label: &str, intervals: &[Interval], phase: &str) {
    let total = observability::duration(intervals, phase).unwrap();
    eprintln!("  {label}: {:.1} ms", total.as_secs_f64() * 1e3);
    for (name, secs) in observability::phase_totals(intervals, phase).unwrap() {
        if name.starts_with("step") || name.starts_with("valid-until") || name.starts_with("mdoc-age") {
            eprintln!("    {name}: {:.1} ms", secs * 1e3);
        }
    }
}

/// Peak resident set of this process (`VmHWM`), MiB.
fn peak_rss_mib() -> f64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<f64>().ok())
        .map_or(f64::NAN, |kb| kb / 1024.0)
}

fn run<P: IopSecurityProfile>(name: &str) {
    let vs = load_valid_until(format!(
        "{}/tests/data/longfellow/valid_until_vectors.txt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let v = vs.iter().filter(|v| v.now_le_valid_until).max_by_key(|v| v.mso.len()).unwrap();
    let i = ValidUntilIndex { m: v.mso.len(), prefix: VALID_UNTIL_PREFIX.to_vec() };
    let x = ValidUntilStatement {
        validity_period: 1 << 40,
        current_unix_time: parse_iso_unix(&v.now).unwrap() as u64,
    };
    let w = generate_valid_until_witness(&i, &v.mso, v.off_valid_until).unwrap();
    eprintln!("{name}: idx {} m {}", v.idx, i.m);

    let t = Instant::now();
    let p = prepare_valid_until::<P>(&i).unwrap();
    eprintln!("  prepare: {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
    let t = Instant::now();
    let aw = p.witness(&x, &w).unwrap();
    eprintln!("  witness: {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
    let t = Instant::now();
    let hint = p.commit(&aw).unwrap();
    eprintln!("  commit: {:.1} ms", t.elapsed().as_secs_f64() * 1e3);

    let rec = Recording::start().unwrap();
    let proof = tracing::info_span!("av:prove")
        .in_scope(|| p.prove(&mut Blake3Transcript::new(), &x, &aw, &hint))
        .unwrap();
    report("prove", &rec.intervals().unwrap(), "av:prove");
    eprintln!("  proof bytes: {}", proof.bitz().to_bytes().len());

    let rec = Recording::start().unwrap();
    tracing::info_span!("av:verify")
        .in_scope(|| p.verify(&mut Blake3Transcript::new(), &x, &hint.commitment, &proof))
        .unwrap();
    report("verify", &rec.intervals().unwrap(), "av:verify");
}

#[test]
#[ignore = "release measurement"]
fn valid_until_measure_largest() {
    let _ = observability::install(); // one global dispatcher per process
    run::<Lambda100>("Lambda100");
    run::<Lambda128>("Lambda128");
}

fn run_mdoc<P: IopSecurityProfile>(name: &str) {
    let vs = load_mdoc_age(format!(
        "{}/tests/data/longfellow/mdoc_age_vectors.txt",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let v = vs.iter().max_by_key(|v| v.mso.len()).unwrap();
    let i = MdocAgeIndex::from_vector(v);
    let x = MdocAgeStatement::from_vector(v, 1 << 40).unwrap();
    let w = generate_mdoc_age_witness(&i, v).unwrap();
    eprintln!("{name}: mdoc idx {} m {}", v.idx, v.mso.len());

    let t = Instant::now();
    let p = prepare_mdoc_age::<P>(&i).unwrap();
    let c = p.relation.circuit();
    eprintln!(
        "  prepare: {:.1} ms (lifts {} s {} cols {} rows {} nnz {:?} f {:?} h {:?}; peak {:.0} MiB)",
        t.elapsed().as_secs_f64() * 1e3, c.lifts, c.selector_vars, c.spartan_columns(), c.rows, c.nnz,
        c.f_layout, c.h_layout, peak_rss_mib()
    );
    let t = Instant::now();
    let aw = p.witness(&x, &w).unwrap();
    eprintln!("  witness: {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
    let t = Instant::now();
    let hint = p.commit(&aw).unwrap();
    eprintln!("  commit: {:.1} ms", t.elapsed().as_secs_f64() * 1e3);

    let rec = Recording::start().unwrap();
    let proof = tracing::info_span!("av:prove")
        .in_scope(|| p.prove(&mut Blake3Transcript::new(), &x, &aw, &hint))
        .unwrap();
    report("prove", &rec.intervals().unwrap(), "av:prove");
    eprintln!(
        "  proof bytes: bitz {} + spartan {} elements (peak {:.0} MiB)",
        proof.bitz().to_bytes().len(),
        proof.spartan().payload_elements(),
        peak_rss_mib()
    );

    let rec = Recording::start().unwrap();
    tracing::info_span!("av:verify")
        .in_scope(|| p.verify(&mut Blake3Transcript::new(), &x, &hint.commitment, &proof))
        .unwrap();
    report("verify", &rec.intervals().unwrap(), "av:verify");
}

#[test]
#[ignore = "release measurement"]
fn mdoc_age_measure_largest() {
    let _ = observability::install(); // one global dispatcher per process
    run_mdoc::<Lambda100>("Lambda100");
    // Lambda128 (single derived prime) does not instantiate for mdoc: the
    // P-256 rows give a defect bound of 536 bits, so the Step-2 projection
    // draw needs 25 grinding bits (cap 24).
    match bitz::piop::spartan::age_verification::mdoc::prepare_mdoc_age::<Lambda128>(&{
        let vs = load_mdoc_age(format!(
            "{}/tests/data/longfellow/mdoc_age_vectors.txt",
            env!("CARGO_MANIFEST_DIR")
        ))
        .unwrap();
        MdocAgeIndex::from_vector(vs.iter().max_by_key(|v| v.mso.len()).unwrap())
    }) {
        Ok(_) => run_mdoc::<Lambda128>("Lambda128"),
        Err(e) => eprintln!("Lambda128: not instantiable: {e}"),
    }
}
