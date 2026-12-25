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

/// The programs of the capture crate, one for each library function whose body
/// it runs.
const METHODS: &str =
    include_str!("../../../../trusted/rustc-capture/src/extract/expand/tests/methods.rs");

/// Check that each of the functions `funcs` of `source`, which have no
/// parameters, returns `expected` in Miri, in Lean, where `lean_test` checks
/// the outcome, and in the evaluator, if the test may run it.
fn check_programs(
    source: &str,
    features: &[&str],
    funcs: &[&str],
    expected: &MirValue,
    lean_test: &str,
) {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-library-call-")
        .tempdir()
        .expect("create library call differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("library_call_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("library_call_v2.rs");
    fs::write(&src_path, source).expect("write library_call_v2.rs");
    let allow: Vec<_> = features.iter().flat_map(|f| ["--allow-unstable-feature", f]).collect();
    let compiled = env.capture_and_compile_with_profile(
        &cap_dir,
        "library_call_v2",
        &src_path,
        funcs,
        2,
        &allow,
    );

    let query = LeanQuery { args: vec![], caller_mem: vec![] };
    let mut lean = format!("{BATCH_LEAN_PREAMBLE}{LEAN_TESTS}\n");
    lean = lean.replace("STEPS", &STEPS.to_string());
    for func in funcs {
        lean.push_str(&format!(
            "theorem case_{func} : {lean_test} (run prog_{func}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "LibraryCallMatrix.lean", &lean);

    let miri_cases: Vec<_> = funcs
        .iter()
        .map(|f| mk_miri_case(f, &src_path, f, Expectation::Pass, Some(expected.clone())))
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for library call probes");
    for &func in funcs {
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        let lean_leg = LegOutcome::Ok(canonical_mir_value(expected));
        let body_id = compiled.body_ids_by_fn[func];
        let mirror_leg = env
            .run_mir_eval_steps(&cap_dir, &compiled.capture_json, body_id, &query, STEPS)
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

/// Enough for every program. [`BATCH_LEAN_PREAMBLE`] stops after fewer.
const STEPS: usize = 4096;

/// What the Lean check needs besides [`BATCH_LEAN_PREAMBLE`].
const LEAN_TESTS: &str = "
private noncomputable def run (p : Program) : Option (StepResult State TerminalOut) :=
  match initStateV2 p { args := [] } with
  | .error k => some (.fault k)
  | .ok s0 => execProgV2 STEPS p s0

private noncomputable def isTrue : Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .bool b => b
    | _ => false
  | _ => false
";

#[test]
fn writes_to_places_that_a_library_call_was_given_match_miri_live() {
    let one = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let funcs = ["write_to_argument", "write_to_destination"];
    check_programs(SOURCE, &[], &funcs, &one, "isScalar .i32 1");
}

/// Each program calls one function on every variant of its arguments, and says
/// whether the results are those of the documentation.
#[test]
fn library_functions_have_their_documented_results_live() {
    let features: Vec<_> = METHODS
        .lines()
        .filter_map(|line| line.strip_prefix("#![feature(")?.strip_suffix(")]"))
        .flat_map(|features| features.split(", "))
        .collect();
    let names = METHODS.lines().filter_map(|line| line.strip_prefix("pub fn ")?.split('(').next());
    let funcs: Vec<_> = names.collect();
    assert_eq!((features.len(), funcs.len()), (6, 72));
    check_programs(METHODS, &features, &funcs, &MirValue::Bool { value: true }, "isTrue");
}
