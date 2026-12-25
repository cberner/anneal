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

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way},
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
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
