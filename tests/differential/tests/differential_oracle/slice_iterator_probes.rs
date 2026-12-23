// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for loops over an
//! enumerated `ChunksExact` (`CoreCallOp::{SliceChunksExact, SliceEnumerate,
//! SliceIntoIter, SliceNext}`):
//!
//! 1. `bytes` runs over the first `n` bytes of an array, so its probes cover an
//!    empty slice, a slice shorter than a chunk, whole chunks, and a remainder.
//!    The result folds every index with the first and last element of its
//!    chunk, so a wrong count, width, or order changes it.
//! 2. `widths` takes the chunk width as its argument. A width of zero panics.
//! 3. `groups` numbers groups of two arrays, as xxh3 numbers its groups of
//!    64-byte stripes.
//! 4. `second` receives an item through the return value of another function.
//!
//! The kernel's cost grows exponentially with the number of `enumerate` steps,
//! so no probe takes more than three.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
};

/// Defines the probe functions twice from one source: as the text of the
/// captured Profile v2 crate and the live Miri crate, and as the module
/// `host`, whose results are the expected outcomes.
macro_rules! probe_defs {
    ($($item:item)*) => {
        const SLICE_ITERATOR_DEFS: &str = stringify!($($item)*);

        mod host {
            $($item)*
        }
    };
}

probe_defs! {
    pub fn bytes(n: usize) -> u64 {
        let buf = [10u8, 20, 30, 40, 50, 60, 70, 80];
        let mut acc = 1u64;
        for (i, c) in buf[0..n].chunks_exact(3).enumerate() {
            acc = acc << 20 | (i as u64) << 16 | (c[0] as u64) << 8 | c[2] as u64;
        }
        acc
    }

    pub fn widths(w: usize) -> u64 {
        let buf = [1u16, 2, 3];
        let mut acc = 0u64;
        for (i, c) in buf.chunks_exact(w).enumerate() {
            acc = acc << 12 | (i as u64) << 8 | (c.len() as u64) << 4 | c[0] as u64;
        }
        acc
    }

    pub fn groups(n: usize) -> u64 {
        let buf = [[1u8, 2], [3, 4], [5, 6], [7, 8], [9, 10]];
        let mut acc = 0u64;
        for (g, group) in buf.split_at(n).0.chunks_exact(2).enumerate() {
            acc = acc << 20 | (g as u64) << 16 | (group.len() as u64) << 8 | group[1][0] as u64;
        }
        acc
    }

    pub fn second_pair(d: &[u8]) -> Option<(usize, &[u8])> {
        let mut pairs = d.chunks_exact(2).enumerate();
        pairs.next();
        pairs.next()
    }

    pub fn second(n: usize) -> u64 {
        let buf = [10u8, 20, 30, 40, 50];
        match second_pair(&buf[0..n]) {
            Some((i, c)) => (i as u64) << 16 | (c.len() as u64) << 8 | c[1] as u64,
            None => u64::MAX,
        }
    }
}

/// A probe function together with the host's build of it.
struct Func {
    name: &'static str,
    run: fn(usize) -> u64,
    /// The arguments to probe, `0..args`.
    args: usize,
}

const FUNCS: [Func; 4] = [
    Func { name: "bytes", run: host::bytes, args: 9 },
    Func { name: "widths", run: host::widths, args: 5 },
    Func { name: "groups", run: host::groups, args: 6 },
    Func { name: "second", run: host::second, args: 6 },
];

/// One probe: call `func` on `arg` and expect `returns`, or a panic if `None`.
struct Probe {
    id: String,
    func: &'static str,
    arg: usize,
    returns: Option<u64>,
}

fn probes() -> Vec<Probe> {
    FUNCS
        .iter()
        .flat_map(|f| {
            (0..f.args).map(|arg| Probe {
                id: format!("{}_{arg}", f.name),
                func: f.name,
                arg,
                returns: std::panic::catch_unwind(|| (f.run)(arg)).ok(),
            })
        })
        .collect()
}

#[test]
fn enumerated_chunk_loops_pass_live() {
    let probes = probes();
    // The host results pin the count, the width, and the dropped remainder.
    for (id, expected) in [
        ("bytes_2", Some(1)),
        ("bytes_3", Some(0x10_0a1e)),
        ("bytes_8", Some(0x100_a1e1_283c)),
        ("widths_0", None),
        ("widths_1", Some(0x1111_2213)),
        ("widths_2", Some(0x21)),
        ("widths_4", Some(0)),
        ("groups_1", Some(0)),
        ("groups_5", Some(0x2031_0207)),
        ("second_3", Some(u64::MAX)),
        ("second_5", Some(0x1_0228)),
    ] {
        let probe = probes.iter().find(|p| p.id == id).expect("probe exists");
        assert_eq!(probe.returns, expected, "host outcome of {id}");
    }
    assert_eq!(probes.iter().filter(|p| p.returns.is_none()).count(), 1, "panicking probes");

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-slice-iterator-")
        .tempdir()
        .expect("create slice iterator differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("slice_iterator_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("slice_iterator_v2.rs");
    fs::write(&src_path, SLICE_ITERATOR_DEFS).expect("write slice_iterator_v2.rs");
    let selected: Vec<&str> = FUNCS.iter().map(|f| f.name).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "slice_iterator_v2", &src_path, &selected);

    // Every function enumerates `chunks_exact`, `second` through its callee.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for name in ["bytes", "widths", "groups", "second_pair"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        let count = |kind: &str| {
            body["blocks"]
                .as_array()
                .expect("blocks array")
                .iter()
                .filter(|blk| blk["terminator"]["op"]["kind"] == kind)
                .count()
        };
        assert_eq!(count("slice_chunks_exact"), 1, "{name}");
        assert_eq!(count("slice_enumerate"), 1, "{name}");
    }

    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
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
        let check = match probe.returns {
            Some(bits) => format!("isScalar .i64 {bits} {run}"),
            None => format!("isAborted {run}"),
        };
        batch_lean.push_str(&format!(
            "theorem case_{} : {check} = true := by decide +kernel\n",
            probe.id
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SliceIteratorMatrix.lean", &batch_lean);

    let mut miri_src = SLICE_ITERATOR_DEFS.to_owned();
    for Probe { id, func, arg, .. } in &probes {
        miri_src.push_str(&format!(
            "\npub fn miri_{id}() -> u64 {{ {func}(core::hint::black_box({arg})) }}\n"
        ));
    }
    let miri_src_path = work_dir.join("slice_iterator_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let value = |bits: u64| MirValue::Int { int_kind: IntKind::U64, bits: bits.into() };
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|probe| {
            let expectation = match probe.returns {
                Some(_) => Expectation::Pass,
                None => Expectation::UnsupportedControl,
            };
            let mut case = mk_miri_case(
                &probe.id,
                &miri_src_path,
                &format!("miri_{}", probe.id),
                expectation,
                probe.returns.map(value),
            );
            if probe.returns.is_none() {
                case.expected_miri = Some(ExpectedMiriOutcome::Panic);
            }
            case
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for slice iterator probes");

    for probe in &probes {
        let miri = &miri_outcomes[probe.id.as_str()];
        let Some(bits) = probe.returns else {
            // A panic under `-Cpanic=unwind` (Miri's harness) is an abort under
            // `-Cpanic=abort`; the Lean theorem above pins `.aborted`.
            assert!(
                matches!(miri, ObservedOutcome::Panic { .. }),
                "{}: Miri must panic, got {miri:?}",
                probe.id
            );
            continue;
        };
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&value(bits)));
        let miri_leg = observed_to_leg(miri);
        // This harness does not run `tools/anneal-mir-eval`, whose own tests
        // cover the iterator operations, so the mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_slice_iterator_op_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge && v.disposition == ThreeWayDisposition::MirrorLag,
            "{}: miri={miri_leg:?} lean={lean_leg:?} verdict={v:?}",
            probe.id
        );
    }
}
