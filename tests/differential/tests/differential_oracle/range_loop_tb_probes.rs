// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Loops over ranges of `usize` under Tree Borrows, compared between Miri and
//! the Lean machine: loops that return a value or access memory through raw
//! pointers, and a step that ends an older shared reference to the range.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::{
    prov_scalar_and_ptr_splice_probes::{
        LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg,
        render_lean_query_literal, scalar_val, slice_arg, width_str,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

const RANGE_DEFS: &str = r#"
pub fn half_open(n: usize) -> u8 {
    let mut s = 1;
    for i in 0..n {
        s = (s << 2) ^ i;
    }
    s as u8
}

pub fn inclusive_rev(n: usize) -> u8 {
    let mut s = 1;
    for i in (0..=n).rev() {
        s = (s << 2) ^ i;
    }
    s as u8
}

pub fn raw_xor(d: &mut [u8], s: &[u8]) -> u8 {
    let n = s.len();
    let dst = d.as_mut_ptr();
    let src = s.as_ptr();
    for i in 0..n {
        unsafe { *dst.add(i) ^= *src.add(i) };
    }
    d[0] ^ d[1]
}

pub fn next_ends_shared_ub() -> u8 {
    let mut r = 0..3usize;
    let start = &r.start as *const usize;
    let _ = r.next();
    unsafe { *start as u8 }
}
"#;

const MIRI_WRAPPERS: &str = r#"
pub fn miri_half_open() -> u8 { half_open(core::hint::black_box(3)) }
pub fn miri_half_open_empty() -> u8 { half_open(core::hint::black_box(0)) }
pub fn miri_inclusive_rev() -> u8 { inclusive_rev(core::hint::black_box(2)) }
pub fn miri_raw_xor() -> u8 {
    raw_xor(&mut core::hint::black_box([1, 2]), &core::hint::black_box([4, 8]))
}
pub fn miri_raw_xor_oob_ub() -> u8 {
    raw_xor(&mut core::hint::black_box([1, 2]), &core::hint::black_box([4, 8, 16]))
}
pub fn miri_next_ends_shared_ub() -> u8 { next_ends_shared_ub() }
"#;

fn bytes(alloc_id: u64, mutability: LeanMutability, data: &[u8]) -> LeanAllocation {
    LeanAllocation {
        alloc_id,
        align_log2: 0,
        mutability,
        bytes: le_bytes_with_prov(data, None),
        live: true,
    }
}

#[test]
fn range_loop_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-range-loop-tb-")
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let source = work_dir.join("range_loop_tb.rs");
    fs::write(&source, RANGE_DEFS).expect("write captured source");
    let selected = ["half_open", "inclusive_rev", "raw_xor", "next_ends_shared_ub"];
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "range_loop_tb", &source, &selected);

    let count =
        |n| LeanQuery { args: vec![scalar_val(LeanIntWidth::Isize, n)], caller_mem: vec![] };
    let xor = |s: &[u8]| LeanQuery {
        args: vec![slice_arg(Some(2), 0, 2), slice_arg(Some(3), 0, s.len() as u64)],
        caller_mem: vec![
            bytes(2, LeanMutability::Mut, &[1, 2]),
            bytes(3, LeanMutability::Shared, s),
        ],
    };
    // The result, or `None` for undefined behavior.
    let probes = [
        ("half_open", "half_open", count(3), Some(70)),
        ("half_open_empty", "half_open", count(0), Some(1)),
        ("inclusive_rev", "inclusive_rev", count(2), Some(100)),
        ("raw_xor", "raw_xor", xor(&[4, 8]), Some(15)),
        ("raw_xor_oob_ub", "raw_xor", xor(&[4, 8, 16]), None),
        (
            "next_ends_shared_ub",
            "next_ends_shared_ub",
            LeanQuery { args: vec![], caller_mem: vec![] },
            None,
        ),
    ];

    let mut lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, function, query, result) in &probes {
        let run = format!("(runCaseTb prog_{function} {})", render_lean_query_literal(query));
        let check = match result {
            Some(bits) => format!("isScalarTb {} {bits} {run}", width_str(LeanIntWidth::I8).0),
            None => format!("isUbTb {run}"),
        };
        lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&work_dir, &compiled.lean_path, "RangeLoopTb.lean", &lean);

    let miri_source = work_dir.join("range_loop_tb_miri.rs");
    fs::write(&miri_source, format!("{RANGE_DEFS}\n{MIRI_WRAPPERS}")).expect("write Miri source");
    let value = |bits: u8| MirValue::Int { int_kind: IntKind::U8, bits: bits.into() };
    let cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, result)| {
            let expected = if result.is_some() { Expectation::Pass } else { Expectation::Ub };
            mk_miri_case(id, &miri_source, &format!("miri_{id}"), expected, result.map(value))
        })
        .collect();
    let outcomes = env.miri_session.run_cases(&cases).expect("run Miri");
    for (id, _, _, result) in &probes {
        let lean = match result {
            Some(bits) => LegOutcome::Ok(canonical_mir_value(&value(*bits))),
            None => LegOutcome::Ub("lean_kernel_tb_ub".into()),
        };
        let miri = observed_to_leg(&outcomes[*id]);
        let mirror = LegOutcome::Unsupported("mir_eval_profile_v3_tb_lag".into());
        let verdict = classify_three_way(&miri, &lean, &mirror, true, false);
        assert!(!verdict.blocks_merge, "{id}: miri={miri:?} lean={lean:?} {verdict:?}");
        assert_eq!(verdict.disposition, ThreeWayDisposition::MirrorLag, "{id}: miri={miri:?}");
    }
}
