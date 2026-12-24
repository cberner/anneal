// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! calls that capture replaces by the body of the library function.
//!
//! Miri protects the places that a call passes to its callee, so a write to one
//! during the call has undefined behavior. The body that replaces the call has
//! no such protection. In these programs, a closure that the library function
//! calls writes to a local whose value the call was given, or whose value its
//! result replaces. `rustc` passes a temporary in its place, so the write is
//! defined, and capture finds no pointer to a place that the call passes.
//!
//! The last test is about a call with a contract, `sort_unstable_by_key`. The
//! library may move an element without the bytes of its padding or with them,
//! and it leaves a slice of one element as it is.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, render_lean_query_literal,
};

const SOURCE: &str = r#"
    pub struct Moved(u32);

    pub fn write_to_argument() -> u32 {
        let mut given = Some(Moved(1));
        let p = &raw mut given;
        given.map_or(0, move |x| { unsafe { *p = Some(Moved(2)); } x.0 })
    }

    pub fn write_to_destination() -> u32 {
        let mut result = 7;
        let p = &raw mut result;
        result = Some(1).map_or(0, move |x| { unsafe { *p = 9; } x });
        result
    }
"#;

#[test]
fn writes_to_places_that_a_library_call_was_given_match_miri_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-library-call-")
        .tempdir()
        .expect("create library call differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("library_call_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("library_call_v2.rs");
    fs::write(&src_path, SOURCE).expect("write library_call_v2.rs");
    let funcs = ["write_to_argument", "write_to_destination"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "library_call_v2", &src_path, &funcs);

    let query = LeanQuery { args: vec![], caller_mem: vec![] };
    let mut lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for func in funcs {
        let query = render_lean_query_literal(&query);
        lean.push_str(&format!(
            "theorem case_{func} : isScalar .i32 1 (runCase prog_{func} {query}) = true := by\n\
             \x20 decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "LibraryCallMatrix.lean", &lean);

    let one = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let miri_cases =
        funcs.map(|f| mk_miri_case(f, &src_path, f, Expectation::Pass, Some(one.clone())));
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for library call probes");
    for func in funcs {
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&one));
        let body_id = compiled.body_ids_by_fn[func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        let expected = match env.mir_eval {
            Some(_) => ThreeWayDisposition::Pass3Way,
            None => ThreeWayDisposition::MirrorLag,
        };
        assert!(
            !v.blocks_merge && v.disposition == expected,
            "{func}: miri={miri_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}

/// A caller writes the padding of each element, sorts, and reads the padding of
/// element `at`.
const SORT: &str = r#"
    #[repr(C)]
    pub struct Entry { pub key: u8, pub value: u16 }

    pub fn sort(v: &mut [Entry]) { v.sort_unstable_by_key(|x| x.key) }

    fn padding_after<const N: usize>(mut v: [Entry; N], at: usize) -> u8 {
        let bytes = (&raw mut v).cast::<u8>();
        for i in 0..N {
            unsafe { bytes.add(4 * i + 1).write(7) };
        }
        sort(&mut v);
        unsafe { bytes.add(4 * at + 1).read() }
    }

    pub fn one() -> u8 { padding_after([Entry { key: 2, value: 3 }], 0) }
    pub fn first() -> u8 {
        padding_after([Entry { key: 2, value: 3 }, Entry { key: 1, value: 5 }], 0)
    }
    pub fn second() -> u8 {
        padding_after([Entry { key: 2, value: 3 }, Entry { key: 1, value: 5 }], 1)
    }
"#;

#[test]
fn a_sort_leaves_the_bytes_of_one_element_alone_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-library-sort-")
        .tempdir()
        .expect("create library sort differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("library_sort_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("library_sort_v2.rs");
    fs::write(&src_path, SORT).expect("write library_sort_v2.rs");
    let compiled = env.capture_and_compile_v2(&cap_dir, "library_sort_v2", &src_path, &["sort"]);

    // The first `len` elements of the arrays above.
    let bytes = [2, 7, 3, 0, 1, 7, 5, 0];
    let query = |len: usize| LeanQuery {
        args: vec![LeanVal::SlicePtr {
            ptr: LeanPtrVal { alloc_id: Some(1), offset_bytes: 0, width: LeanIntWidth::Isize },
            len: len as u64,
        }],
        caller_mem: vec![LeanAllocation {
            alloc_id: 1,
            align_log2: 1,
            mutability: LeanMutability::Mut,
            bytes: le_bytes_with_prov(&bytes[..4 * len], None),
            live: true,
        }],
    };
    let mut lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private def isUnsupported : Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.fault .unsupported) => true\n\
         \x20 | _ => false\n\
         /-- Whether the call returns and leaves the memory of its caller as it is. -/\n\
         private noncomputable def changesNothing (p : Program) (q : Query) : Bool :=\n\
         \x20 match runCase p q with\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.callerMem.allocations, q.callerMem.allocations with\n\
         \x20   | [a], [b] => sameAllocBytesV2 a.bytes b.bytes\n\
         \x20   | _, _ => false\n\
         \x20 | _ => false\n"
    );
    for (len, check) in [(1, "changesNothing prog_sort"), (2, "isUnsupported <| runCase prog_sort")]
    {
        let query = render_lean_query_literal(&query(len));
        lean.push_str(&format!(
            "theorem case_{len} : ({check} {query}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "LibrarySortMatrix.lean", &lean);

    // The sort moves the element that ends up second byte by byte, and the
    // other one by a typed copy. So the padding of the first is gone, and to
    // read it is undefined.
    let seven = MirValue::Int { int_kind: IntKind::U8, bits: 7 };
    let cases = [("one", true), ("first", false), ("second", true)];
    let miri_cases = cases.map(|(func, kept)| {
        let expected = if kept { Expectation::Pass } else { Expectation::Ub };
        mk_miri_case(func, &src_path, func, expected, kept.then(|| seven.clone()))
    });
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for library sort probes");
    for (func, kept) in cases {
        match observed_to_leg(&miri_outcomes[func]) {
            LegOutcome::Ok(value) => assert_eq!((value, kept), (canonical_mir_value(&seven), true)),
            leg => assert!(matches!(leg, LegOutcome::Ub(_)) && !kept, "{func}: {leg:?}"),
        }
    }
    for len in [1, 2] {
        let body_id = compiled.body_ids_by_fn["sort"];
        let leg = env.run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query(len));
        match leg {
            None => assert!(env.mir_eval.is_none()),
            Some(LegOutcome::Unsupported(_)) => assert_eq!(len, 2),
            Some(leg) => assert!(len == 1 && matches!(leg, LegOutcome::Ok(_)), "{len}: {leg:?}"),
        }
    }
}
