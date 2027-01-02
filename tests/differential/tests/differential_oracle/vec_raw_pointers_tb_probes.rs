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
    fn_address_tb_probes::watched_preamble,
    prov_scalar_and_ptr_splice_probes::{
        LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg,
        render_lean_query_literal, scalar_val, width_str,
    },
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

#[derive(Clone, Copy)]
pub struct Byte {
    value: u8,
}

pub fn push(v: &mut Vec<Byte>) -> u8 {
    let p = v.as_mut_ptr();
    v.push(Byte { value: 5 });
    unsafe { (*p).value + (*p.add(4)).value }
}

pub fn push_and_read(v: &mut Vec<Byte>) -> u8 {
    v.push(Byte { value: 5 });
    let p = v.as_ptr();
    unsafe { (*p).value + (*p.add(4)).value }
}

pub fn reserve(v: &mut Vec<u8>) -> u8 {
    let p = v.as_ptr();
    v.reserve(1);
    unsafe { *p.add(3) }
}

pub fn extend(v: &mut Vec<u8>) -> u8 {
    let p = v.as_mut_ptr();
    v.extend_from_slice(&[7]);
    unsafe { *p + *p.add(4) }
}

pub fn first(v: &Vec<u8>) -> u8 {
    unsafe { *v.as_ptr() }
}

pub fn no_bytes(v: &mut Vec<u8>) -> u8 {
    let p = v.as_mut_ptr();
    unsafe { core::slice::from_raw_parts_mut(p, 0) }.len() as u8
}

pub fn units(v: &mut Vec<()>) -> u8 {
    let p = v.as_mut_ptr();
    unsafe { *p.add(1) = () };
    v.len() as u8
}

pub fn write_as_ptr(v: &mut Vec<u8>) -> u8 {
    let p = v.as_ptr() as *mut u8;
    unsafe {
        *p = 7;
        *p
    }
}

pub fn read_written(v: &mut Vec<u8>) -> u8 {
    let p = v.as_ptr();
    unsafe {
        *v.as_mut_ptr() = 7;
        *p
    }
}
"#;

const MIRI_WRAPPERS: &str = r#"
fn vector() -> Vec<u8> { core::hint::black_box(vec![1, 2, 3, 4]) }
fn with_room() -> Vec<u8> {
    let mut v = Vec::with_capacity(8);
    v.extend(vector());
    v
}
fn full() -> Vec<Byte> {
    let mut v = Vec::with_capacity(4);
    v.extend(vector().into_iter().map(|value| Byte { value }));
    v
}
pub fn miri_len_keeps_the_pointer() -> u8 { len_keeps_the_pointer(&mut vector()) }
pub fn miri_last() -> u8 { last(&vector()) }
pub fn miri_pair() -> u8 { pair(&mut vector(), 0, 2) }
pub fn miri_pair_overlap_ub() -> u8 { pair(&mut vector(), 1, 1) }
pub fn miri_pair_oob_ub() -> u8 { pair(&mut vector(), 3, 0) }
pub fn miri_write_ends_slice_ub() -> u8 { write_ends_slice_ub(&mut vector()) }
pub fn miri_push() -> u8 {
    let mut v = Vec::with_capacity(8);
    v.extend(vector().into_iter().map(|value| Byte { value }));
    push(&mut v)
}
pub fn miri_push_moves_ub() -> u8 { push(&mut full()) }
pub fn miri_push_and_read() -> u8 { push_and_read(&mut full()) }
pub fn miri_reserve() -> u8 { reserve(&mut with_room()) }
pub fn miri_reserve_moves_ub() -> u8 { reserve(&mut vector()) }
pub fn miri_extend() -> u8 { extend(&mut with_room()) }
pub fn miri_extend_moves_ub() -> u8 { extend(&mut vector()) }
pub fn miri_first_of_none_ub() -> u8 { first(&Vec::new()) }
pub fn miri_no_bytes() -> u8 { no_bytes(&mut Vec::new()) }
pub fn miri_units() -> u8 { units(&mut vec![(), ()]) }
pub fn miri_write_as_ptr() -> u8 { write_as_ptr(&mut vector()) }
pub fn miri_read_written() -> u8 { read_written(&mut vector()) }
"#;

/// Miri permits these uses of a pointer from `Vec::as_ptr`: a write, and a read
/// of an element that was written in another way since. The documentation does
/// not, and for the model they are undefined behavior.
const ONLY_MIRI_PERMITS: [&str; 2] = ["write_as_ptr", "read_written"];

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
    let selected = [
        "len_keeps_the_pointer",
        "last",
        "pair",
        "write_ends_slice_ub",
        "push",
        "push_and_read",
        "reserve",
        "extend",
        "first",
        "no_bytes",
        "units",
        "write_as_ptr",
        "read_written",
    ];
    let compiled =
        env.capture_and_compile_v3_tb(&work_dir, "vec_raw_pointers_tb", &source, &selected);

    // A reference to a vector of `len` elements with the buffer `buffer`, if it
    // has one, and then `numbers`. The elements have no alignment.
    let handle = |buffer: &[u8], len: u64, numbers: &[u128]| {
        let allocation = |alloc_id, align_log2, bytes| LeanAllocation {
            alloc_id,
            align_log2,
            mutability: LeanMutability::Mut,
            bytes,
            live: true,
        };
        let word = |n: u64, prov| le_bytes_with_prov(&n.to_le_bytes(), prov);
        let pointer = if buffer.is_empty() { word(1, None) } else { word(0, Some(3)) };
        let words = [word(buffer.len() as u64, None), pointer, word(len, None)].concat();
        let mut args = vec![ptr_arg(Some(2), 0)];
        args.extend(numbers.iter().map(|n| scalar_val(LeanIntWidth::Isize, *n)));
        let mut caller_mem = vec![allocation(2, 3, words)];
        if !buffer.is_empty() {
            caller_mem.push(allocation(3, 0, le_bytes_with_prov(buffer, None)));
        }
        LeanQuery { args, caller_mem }
    };
    let vector = |numbers: &[u128]| handle(&[1, 2, 3, 4], 4, numbers);
    let with_room = || handle(&[1, 2, 3, 4, 0, 0, 0, 0], 4, &[]);
    // The result, or `None` for undefined behavior.
    let probes = [
        ("len_keeps_the_pointer", "len_keeps_the_pointer", vector(&[]), Some(8)),
        ("last", "last", vector(&[]), Some(4)),
        ("pair", "pair", vector(&[0, 2]), Some(7)),
        ("pair_overlap_ub", "pair", vector(&[1, 1]), None),
        ("pair_oob_ub", "pair", vector(&[3, 0]), None),
        ("write_ends_slice_ub", "write_ends_slice_ub", vector(&[]), None),
        ("push", "push", with_room(), Some(6)),
        // Without room for more, these calls move the elements to a new buffer,
        // and a pointer from before dangles.
        ("push_moves_ub", "push", vector(&[]), None),
        ("push_and_read", "push_and_read", vector(&[]), Some(6)),
        ("reserve", "reserve", with_room(), Some(4)),
        ("reserve_moves_ub", "reserve", vector(&[]), None),
        ("extend", "extend", with_room(), Some(8)),
        ("extend_moves_ub", "extend", vector(&[]), None),
        ("first_of_none_ub", "first", handle(&[], 0, &[]), None),
        ("no_bytes", "no_bytes", handle(&[], 0, &[]), Some(0)),
        ("units", "units", handle(&[], 2, &[]), Some(2)),
        ("write_as_ptr", "write_as_ptr", vector(&[]), None),
        ("read_written", "read_written", vector(&[]), None),
    ];

    let mut lean = format!("{}\n", watched_preamble());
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
            let result = if ONLY_MIRI_PERMITS.contains(id) { Some(7) } else { *result };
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
        if ONLY_MIRI_PERMITS.contains(id) {
            assert_eq!(miri, LegOutcome::Ok(canonical_mir_value(&value(7))), "{id}");
            continue;
        }
        let mirror = LegOutcome::Unsupported("mir_eval_profile_v3_tb_lag".into());
        let verdict = classify_three_way(&miri, &lean, &mirror, true, false);
        assert!(!verdict.blocks_merge, "{id}: miri={miri:?} lean={lean:?} {verdict:?}");
        assert_eq!(verdict.disposition, ThreeWayDisposition::MirrorLag, "{id}: miri={miri:?}");
    }
}
