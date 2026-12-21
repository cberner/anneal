// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for `for` loops over
//! `start..end` with `usize` bounds, which lower to
//! `<Range<usize> as IntoIterator>::into_iter` and
//! `<Range<usize> as Iterator>::next` (`CoreCallOp::RangeIntoIter` and
//! `CoreCallOp::RangeNext`):
//!
//! 1. Each function takes one `usize` and loops over a range built from it,
//!    so the probes cover empty ranges (`end <= start`), ranges of several
//!    elements, a range that ends at `usize::MAX`, nested loops, and an early
//!    `return` out of a loop.
//! 2. Loop bodies that index an array panic once the index passes its
//!    length (`.aborted` in Lean under `-Cpanic=abort`, a panic in live
//!    Miri).
//! 3. One function steps a range by hand with `next` and reads and writes
//!    its `start` and `end` fields, both directly and through a
//!    `&mut Range<usize>`, which projects the fields of a range in memory.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};
use serde_json::{Value, json};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
};

/// Defines the probe functions twice from one source: as the text of the
/// captured Profile v2 crate and the live Miri crate, and as the module
/// `host`, whose results are the expected outcomes.
macro_rules! probe_defs {
    ($($item:item)*) => {
        const RANGE_LOOP_DEFS: &str = stringify!($($item)*);

        mod host {
            $($item)*
        }
    };
}

probe_defs! {
    pub fn xor_upto(n: usize) -> usize {
        let mut s = 0;
        for i in 0..n {
            s ^= i + 1;
        }
        s
    }

    pub fn count_from2(n: usize) -> usize {
        let mut c = 0;
        for i in 2..n {
            c = c * 10 + i;
        }
        c
    }

    pub fn count_to_max(k: usize) -> usize {
        let mut c = 0;
        for i in (usize::MAX - k)..usize::MAX {
            c += usize::MAX - i;
        }
        c
    }

    pub fn nested(n: usize) -> usize {
        let mut c = 0;
        for i in 0..n {
            for j in 0..i {
                c += j + 1;
            }
        }
        c
    }

    pub fn first_square_at_least(n: usize) -> usize {
        for i in 0..4 {
            if i * i >= n {
                return i;
            }
        }
        99
    }

    pub fn fill(n: usize) -> usize {
        let mut a = [0usize; 3];
        for i in 0..n {
            a[i] = i + 5;
        }
        a[0] * 100 + a[1] * 10 + a[2]
    }

    pub fn range_fields(n: usize) -> usize {
        let mut r = 0..n;
        let mut s = 0;
        while let Some(i) = r.next() {
            s = s * 10 + i + 1;
            if i == 0 {
                r.end += 1;
            }
        }
        r.start += 1;
        let p = &mut r;
        p.start += 2;
        p.end += 3;
        s * 100 + r.start * 10 + r.end
    }
}

/// The core calls that the probes check; the functions' other core calls
/// are not checked.
const CHECKED_OPS: [&str; 2] = ["range_into_iter", "range_next"];

/// One function of [`RANGE_LOOP_DEFS`], which returns a `usize` and makes
/// `into_iter` `range_into_iter` calls and `next` `range_next` calls (each
/// `for` loop makes one of each).
struct Func {
    name: &'static str,
    into_iter: usize,
    next: usize,
}

const FUNCS: [Func; 7] = [
    Func { name: "xor_upto", into_iter: 1, next: 1 },
    Func { name: "count_from2", into_iter: 1, next: 1 },
    Func { name: "count_to_max", into_iter: 1, next: 1 },
    Func { name: "nested", into_iter: 2, next: 2 },
    Func { name: "first_square_at_least", into_iter: 1, next: 1 },
    Func { name: "fill", into_iter: 1, next: 1 },
    Func { name: "range_fields", into_iter: 0, next: 1 },
];

/// What a probe's function does on its argument.
#[derive(Clone, Copy, Debug)]
enum Outcome {
    /// It returns this value.
    Returns(u128),
    /// An array index in the loop body panics.
    Panics,
}

/// One probe: call `func` on `arg` and expect `outcome`.
struct Probe {
    id: String,
    func: &'static str,
    arg: usize,
    outcome: Outcome,
}

/// The outcome of the host's run of a probe function on `arg`.
fn host_outcome(f: fn(usize) -> usize, arg: usize) -> Outcome {
    std::panic::catch_unwind(|| f(arg) as u128).map_or(Outcome::Panics, Outcome::Returns)
}

fn probes() -> Vec<Probe> {
    let mut probes = Vec::new();
    let mut push = |func: &'static str, f: fn(usize) -> usize, arg: usize| {
        probes.push(Probe {
            id: format!("{func}_{arg}"),
            func,
            arg,
            outcome: host_outcome(f, arg),
        });
    };
    // `decide +kernel` cost grows steeply with the number of loop
    // iterations (a run of 12 iterations exhausts memory), so, like the other
    // loop probes, these keep each run to a handful of `next` calls.
    for n in 0..=4 {
        push("xor_upto", host::xor_upto, n);
        push("count_from2", host::count_from2, n);
        push("fill", host::fill, n);
    }
    for n in 0..=2 {
        push("nested", host::nested, n);
    }
    for k in 0..=2 {
        push("count_to_max", host::count_to_max, k);
    }
    for n in [0, 2, 5, 10] {
        push("first_square_at_least", host::first_square_at_least, n);
    }
    for n in 0..=3 {
        push("range_fields", host::range_fields, n);
    }
    probes
}

#[test]
fn range_loop_differential_probes_pass_live() {
    let probes = probes();
    // The probes cover empty loops, loops that run to the end, loops left by
    // `return`, and loop bodies that panic.
    let panics = probes.iter().filter(|p| matches!(p.outcome, Outcome::Panics)).count();
    assert_eq!(panics, 1, "panicking probes");
    for (id, expected) in [
        ("xor_upto_0", Outcome::Returns(0)),
        ("xor_upto_4", Outcome::Returns(4)),
        ("count_from2_1", Outcome::Returns(0)),
        ("count_from2_2", Outcome::Returns(0)),
        ("count_from2_4", Outcome::Returns(23)),
        ("count_to_max_0", Outcome::Returns(0)),
        ("count_to_max_2", Outcome::Returns(3)),
        ("nested_2", Outcome::Returns(1)),
        ("first_square_at_least_5", Outcome::Returns(3)),
        ("first_square_at_least_10", Outcome::Returns(99)),
        ("fill_2", Outcome::Returns(560)),
        ("fill_4", Outcome::Panics),
        ("range_fields_0", Outcome::Returns(33)),
        ("range_fields_2", Outcome::Returns(12366)),
        ("range_fields_3", Outcome::Returns(123477)),
    ] {
        let probe = probes.iter().find(|p| p.id == id).expect("probe exists");
        assert_eq!(format!("{:?}", probe.outcome), format!("{expected:?}"), "host outcome of {id}");
    }

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-range-loop-")
        .tempdir()
        .expect("create range_loop differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("range_loop_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("range_loop_v2.rs");
    fs::write(&src_path, RANGE_LOOP_DEFS).expect("write range_loop_v2.rs");
    let selected: Vec<&str> = FUNCS.iter().map(|f| f.name).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "range_loop_v2", &src_path, &selected);

    // Every loop of every body lowers to one `into_iter` and one `next` call
    // over `usize`, and `range_fields` calls `next` once.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let usize_json = json!({ "kind": "int", "width": "isize", "signed": false });
    for func in &FUNCS {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{}", func.name)))
            .unwrap_or_else(|| panic!("missing body {}", func.name));
        let ops: Vec<&Value> = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| blk["terminator"]["kind"] == "core_call")
            .map(|blk| &blk["terminator"]["op"])
            .filter(|op| CHECKED_OPS.contains(&op["kind"].as_str().unwrap_or("")))
            .collect();
        for (kind, calls) in CHECKED_OPS.into_iter().zip([func.into_iter, func.next]) {
            let matching: Vec<&&Value> = ops.iter().filter(|op| op["kind"] == kind).collect();
            assert_eq!(matching.len(), calls, "{}: {kind} calls", func.name);
            for op in matching {
                assert_eq!(**op, json!({ "kind": kind, "elem": usize_json }), "{}", func.name);
            }
        }
    }

    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private noncomputable def isUsize (bits : Nat) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.ret with\n\
         \x20   | .scalar sv =>\n\
         \x20     IntWidth.beq sv.width .isize && !sv.signed &&\n\
         \x20       (sv.bits == BitVec.ofNat 128 bits)\n\
         \x20   | _ => false\n\
         \x20 | _ => false\n\n\
         private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.aborted _)) => true\n\
         \x20 | _ => false\n\n"
    );
    for probe in &probes {
        let query = LeanQuery {
            args: vec![LeanVal::Scalar(LeanScalarVal {
                width: LeanIntWidth::Isize,
                signed: false,
                bits: probe.arg as u128,
            })],
            caller_mem: vec![],
        };
        let run = format!("(runCase prog_{} {})", probe.func, render_lean_query_literal(&query));
        let check = match probe.outcome {
            Outcome::Returns(bits) => format!("isUsize {bits} {run}"),
            Outcome::Panics => format!("isAborted {run}"),
        };
        batch_lean.push_str(&format!(
            "theorem case_{id} : {check} = true := by decide +kernel\n",
            id = probe.id
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "RangeLoopMatrix.lean", &batch_lean);

    let mut miri_src = RANGE_LOOP_DEFS.to_owned();
    for probe in &probes {
        miri_src.push_str(&format!(
            "\npub fn miri_{id}() -> usize {{\n    \
             let x: usize = core::hint::black_box({arg});\n    {func}(x)\n}}\n",
            id = probe.id,
            arg = probe.arg,
            func = probe.func,
        ));
    }
    let miri_src_path = work_dir.join("range_loop_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let ret = |bits: u128| MirValue::Int { int_kind: IntKind::Usize, bits };
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|probe| {
            let miri_fn = format!("miri_{}", probe.id);
            match probe.outcome {
                Outcome::Returns(bits) => mk_miri_case(
                    &probe.id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(ret(bits)),
                ),
                Outcome::Panics => {
                    let mut case = mk_miri_case(
                        &probe.id,
                        &miri_src_path,
                        &miri_fn,
                        Expectation::UnsupportedControl,
                        None,
                    );
                    case.expected_miri = Some(ExpectedMiriOutcome::Panic);
                    case
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for range_loop probes");

    for probe in &probes {
        let miri = &miri_outcomes[probe.id.as_str()];
        let bits = match probe.outcome {
            Outcome::Returns(bits) => bits,
            Outcome::Panics => {
                // A panic under `-Cpanic=unwind` (Miri's harness) is an abort
                // under `-Cpanic=abort`; the Lean theorem above pins
                // `.aborted`.
                assert!(
                    matches!(miri, ObservedOutcome::Panic { .. }),
                    "{}: Miri must panic, got {miri:?}",
                    probe.id
                );
                continue;
            }
        };
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&ret(bits)));
        let miri_leg = observed_to_leg(miri);
        // `tools/anneal-mir-eval` decodes the range ops but does not evaluate
        // them, so the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_range_loop_op_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            probe.id
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::MirrorLag,
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            probe.id
        );
    }
}
