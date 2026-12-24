// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Raw pointers into the buffer of a caller's `Vec` under Tree Borrows,
//! compared between Miri and the Lean machine.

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
        LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg,
        render_lean_query_literal, scalar_val, width_str,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

const VEC_DEFS: &str = r#"
pub fn len_keeps_the_pointer(v: &mut Vec<u8>) -> u8 {
    let p = v.as_mut_ptr();
    let n = v.len();
    unsafe {
        *p.add(n - 1) = 7;
        *p + *p.add(n - 1)
    }
}

pub fn last(v: &Vec<u8>) -> u8 {
    let p = v.as_ptr();
    unsafe { *p.add(v.len() - 1) }
}

pub fn pair(v: &mut Vec<u8>, i: usize, j: usize) -> u8 {
    let p = v.as_mut_ptr();
    let (a, b) = unsafe {
        (core::slice::from_raw_parts_mut(p.add(i), 2), core::slice::from_raw_parts(p.add(j), 2))
    };
    a[0] = 10;
    b[0] + b[1]
}

pub fn write_ends_slice_ub(v: &mut Vec<u8>) -> u8 {
    let p = v.as_mut_ptr();
    let s = unsafe { core::slice::from_raw_parts_mut(p, 1) };
    unsafe { *p = 3 };
    s[0]
}
"#;

const MIRI_WRAPPERS: &str = r#"
fn vector() -> Vec<u8> { core::hint::black_box(vec![1, 2, 3, 4]) }
pub fn miri_len_keeps_the_pointer() -> u8 { len_keeps_the_pointer(&mut vector()) }
pub fn miri_last() -> u8 { last(&vector()) }
pub fn miri_pair() -> u8 { pair(&mut vector(), 0, 2) }
pub fn miri_pair_overlap_ub() -> u8 { pair(&mut vector(), 1, 1) }
pub fn miri_pair_oob_ub() -> u8 { pair(&mut vector(), 3, 0) }
pub fn miri_write_ends_slice_ub() -> u8 { write_ends_slice_ub(&mut vector()) }
"#;

#[test]
fn vec_raw_pointers_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-vec-raw-pointers-tb-")
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let source = work_dir.join("vec_raw_pointers_tb.rs");
    fs::write(&source, VEC_DEFS).expect("write captured source");
    let selected = ["len_keeps_the_pointer", "last", "pair", "write_ends_slice_ub"];
    let compiled =
        env.capture_and_compile_v3_tb(&work_dir, "vec_raw_pointers_tb", &source, &selected);

    // A reference to a vector of four bytes, and then `numbers`.
    let vector = |numbers: &[u128]| {
        let allocation = |alloc_id, align_log2, bytes| LeanAllocation {
            alloc_id,
            align_log2,
            mutability: LeanMutability::Mut,
            bytes,
            live: true,
        };
        let word = |n: u64, prov| le_bytes_with_prov(&n.to_le_bytes(), prov);
        let handle = [word(4, None), word(0, Some(3)), word(4, None)].concat();
        let mut args = vec![ptr_arg(Some(2), 0)];
        args.extend(numbers.iter().map(|n| scalar_val(LeanIntWidth::Isize, *n)));
        let buffer = le_bytes_with_prov(&[1, 2, 3, 4], None);
        LeanQuery { args, caller_mem: vec![allocation(2, 3, handle), allocation(3, 0, buffer)] }
    };
    // The result, or `None` for undefined behavior.
    let probes = [
        ("len_keeps_the_pointer", "len_keeps_the_pointer", vector(&[]), Some(8)),
        ("last", "last", vector(&[]), Some(4)),
        ("pair", "pair", vector(&[0, 2]), Some(7)),
        ("pair_overlap_ub", "pair", vector(&[1, 1]), None),
        ("pair_oob_ub", "pair", vector(&[3, 0]), None),
        ("write_ends_slice_ub", "write_ends_slice_ub", vector(&[]), None),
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
    env.check_lean_file(&work_dir, &compiled.lean_path, "VecRawPointersTb.lean", &lean);

    let miri_source = work_dir.join("vec_raw_pointers_tb_miri.rs");
    fs::write(&miri_source, format!("{VEC_DEFS}\n{MIRI_WRAPPERS}")).expect("write Miri source");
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
