// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for the slice
//! operations `<[T]>::last` (`CoreCallOp::SliceLast`), `<[T]>::get::<usize>`
//! (`CoreCallOp::SliceGet`), `&d[..n]` on slices and arrays through `Index`
//! and `IndexMut` (`CoreCallOp::SliceIndexRangeTo`),
//! `<[T]>::copy_from_slice` (`CoreCallOp::SliceCopyFromSlice`), and
//! `<[T]>::as_chunks_mut` (`CoreCallOp::SliceAsChunksMut`):
//!
//! 1. Each function takes an index or length `n` and runs its operation on a
//!    local array, so the probes cover `n` in and out of bounds. The returned
//!    scalar encodes the outcome: the element read, the subslice length and
//!    last element, or the array after a write through the result, with a
//!    sentinel that no `Some` result produces for `None`.
//! 2. `&d[..n]` past the end, `copy_from_slice` on slices of unequal
//!    lengths, `as_chunks_mut::<0>`, and `Option::unwrap` on `None` panic
//!    (`.aborted` in Lean under `-Cpanic=abort`, a panic in live Miri).
//! 3. The body of the xxh3 `hash64_1to3`, which reads
//!    `*data.last().unwrap()`, on inputs of zero to three bytes.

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
    render_lean_query_literal, width_str,
};

/// Defines the probe functions twice from one source: as the text of the
/// captured Profile v2 crate and the live Miri crate, and as the module
/// `host`, whose results are the expected outcomes.
macro_rules! probe_defs {
    ($($item:item)*) => {
        const SLICE_API_DEFS: &str = stringify!($($item)*);

        mod host {
            $($item)*
        }
    };
}

probe_defs! {
    pub fn last_of(n: usize) -> u8 {
        let buf = [10u8, 20, 30, 40];
        match buf[0..n].last() {
            Some(x) => *x,
            None => 0xff,
        }
    }

    pub fn last_unwrap(n: usize) -> u16 {
        let buf = [10u16, 20, 30, 40];
        *buf[0..n].last().unwrap()
    }

    pub fn get_at(i: usize) -> u16 {
        let buf = [10u16, 20, 30, 40];
        match buf[0..4].get(i) {
            Some(x) => *x,
            None => 0xffff,
        }
    }

    pub fn prefix(n: usize) -> u32 {
        let buf = [10u8, 20, 30, 40];
        let p = &buf[0..4][..n];
        let last = if p.len() > 0 { p[p.len() - 1] as u32 } else { 0xff };
        (p.len() as u32) << 8 | last
    }

    pub fn prefix_array(n: usize) -> u32 {
        let buf = [10u32, 20, 30, 40];
        let p = &buf[..n];
        let last = if p.len() > 0 { p[p.len() - 1] } else { 0xff };
        (p.len() as u32) << 8 | last
    }

    pub fn prefix_mut(n: usize) -> u32 {
        let mut buf = [10u8, 20, 30, 40];
        let p = &mut buf[..n];
        if p.len() > 0 {
            p[p.len() - 1] = 99;
        }
        u32::from_le_bytes(buf)
    }

    pub fn copy_len(n: usize) -> u32 {
        let mut dst = [0u8; 4];
        let src = [1u8, 2, 3, 4, 5];
        dst[1..3].copy_from_slice(&src[0..n]);
        u32::from_le_bytes(dst)
    }

    pub fn copy_from(n: usize) -> u32 {
        let mut dst = [0u8; 4];
        let src = [1u8, 2, 3, 4, 5, 6];
        dst[0..4].copy_from_slice(&src[n..n + 4]);
        u32::from_le_bytes(dst)
    }

    pub fn chunks_mut3(n: usize) -> u64 {
        let mut buf = [10u8, 20, 30, 40];
        let (c, r) = buf[0..n].as_chunks_mut::<3>();
        let code = (c.len() as u64) << 40 | (r.len() as u64) << 32;
        if c.len() > 0 {
            c[0][2] = 7;
        }
        if r.len() > 0 {
            r[0] = 9;
        }
        code | u32::from_le_bytes(buf) as u64
    }

    pub fn chunks_mut0(n: usize) -> usize {
        let mut buf = [10u8, 20, 30, 40];
        buf[0..n].as_chunks_mut::<0>().1.len()
    }

    pub fn hash64_1to3(n: usize) -> u64 {
        let buf = [0x11u8, 0x22, 0x33];
        let data = &buf[0..n];
        let seed = 0x0123_4567_89ab_cdefu64;
        let x1 = u32::from(data[0]);
        let x2 = u32::from(data[data.len() >> 1]);
        let x3 = u32::from(*data.last().unwrap());
        let x4 = data.len() as u32;
        let combined = u64::from((x1 << 16) | (x2 << 24) | x3 | (x4 << 8));
        seed ^ combined
    }
}

/// A primitive integer return type as the Lean and Miri legs name it.
#[derive(Clone, Copy)]
struct Int {
    rust: &'static str,
    width: LeanIntWidth,
    kind: IntKind,
}

const U8: Int = Int { rust: "u8", width: LeanIntWidth::I8, kind: IntKind::U8 };
const U16: Int = Int { rust: "u16", width: LeanIntWidth::I16, kind: IntKind::U16 };
const U32: Int = Int { rust: "u32", width: LeanIntWidth::I32, kind: IntKind::U32 };
const U64: Int = Int { rust: "u64", width: LeanIntWidth::I64, kind: IntKind::U64 };
const USIZE: Int = Int { rust: "usize", width: LeanIntWidth::Isize, kind: IntKind::Usize };

/// The core calls that [`Func::ops`] lists; the probe functions' other core
/// calls (`Range` indexing, `len`, `from_le_bytes`, `From`) are not checked.
const CHECKED_OPS: [&str; 6] = [
    "slice_last",
    "slice_get",
    "slice_index_range_to",
    "slice_copy_from_slice",
    "slice_as_chunks_mut",
    "option_unwrap",
];

/// One function of [`SLICE_API_DEFS`], returning a `ret`, whose core calls
/// of the [`CHECKED_OPS`] kinds are `ops`, in this order.
struct Func {
    name: &'static str,
    ret: Int,
    ops: &'static [&'static str],
}

const FUNCS: [Func; 11] = [
    Func { name: "last_of", ret: U8, ops: &["slice_last"] },
    Func { name: "last_unwrap", ret: U16, ops: &["slice_last", "option_unwrap"] },
    Func { name: "get_at", ret: U16, ops: &["slice_get"] },
    Func { name: "prefix", ret: U32, ops: &["slice_index_range_to"] },
    Func { name: "prefix_array", ret: U32, ops: &["slice_index_range_to"] },
    Func { name: "prefix_mut", ret: U32, ops: &["slice_index_range_to"] },
    Func { name: "copy_len", ret: U32, ops: &["slice_copy_from_slice"] },
    Func { name: "copy_from", ret: U32, ops: &["slice_copy_from_slice"] },
    Func { name: "chunks_mut3", ret: U64, ops: &["slice_as_chunks_mut"] },
    Func { name: "chunks_mut0", ret: USIZE, ops: &["slice_as_chunks_mut"] },
    Func { name: "hash64_1to3", ret: U64, ops: &["slice_last", "option_unwrap"] },
];

/// What a probe's function does on its argument.
#[derive(Clone, Copy, Debug)]
enum Outcome {
    /// It returns the value with this bit pattern at the return type's width.
    Returns(u128),
    /// An index, `unwrap`, `copy_from_slice`, or `as_chunks_mut::<0>` panics.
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
fn host_outcome<T: Into<u128>>(f: fn(usize) -> T, arg: usize) -> Outcome {
    std::panic::catch_unwind(|| f(arg).into()).map_or(Outcome::Panics, Outcome::Returns)
}

fn probes() -> Vec<Probe> {
    let mut probes = Vec::new();
    let mut push = |func: &'static str, arg: usize, outcome: Outcome| {
        probes.push(Probe { id: format!("{func}_{arg}"), func, arg, outcome });
    };
    let usize_fn = |x: usize| host::chunks_mut0(x) as u64;
    for n in [0, 1, 4] {
        push("last_of", n, host_outcome(host::last_of, n));
        push("last_unwrap", n, host_outcome(host::last_unwrap, n));
    }
    for n in [0, 3, 4] {
        push("get_at", n, host_outcome(host::get_at, n));
    }
    for n in [0, 2, 5] {
        push("prefix", n, host_outcome(host::prefix, n));
        push("prefix_array", n, host_outcome(host::prefix_array, n));
        push("prefix_mut", n, host_outcome(host::prefix_mut, n));
    }
    for n in [1, 2, 3] {
        push("copy_len", n, host_outcome(host::copy_len, n));
    }
    for n in [0, 2, 3] {
        push("copy_from", n, host_outcome(host::copy_from, n));
    }
    for n in [2, 3, 4] {
        push("chunks_mut3", n, host_outcome(host::chunks_mut3, n));
    }
    push("chunks_mut0", 4, host_outcome(usize_fn, 4));
    for n in 0..=3 {
        push("hash64_1to3", n, host_outcome(host::hash64_1to3, n));
    }
    probes
}

#[test]
fn slice_api_differential_probes_pass_live() {
    let probes = probes();
    // The probes must exercise both outcomes of every check: `None`
    // (sentinels), in-bounds results, and panics.
    let panics = probes.iter().filter(|p| matches!(p.outcome, Outcome::Panics)).count();
    assert_eq!(panics, 9, "panicking probes");
    for (id, expected) in [
        ("last_of_0", Outcome::Returns(0xff)),
        ("last_of_4", Outcome::Returns(40)),
        ("last_unwrap_0", Outcome::Panics),
        ("last_unwrap_1", Outcome::Returns(10)),
        ("get_at_3", Outcome::Returns(40)),
        ("get_at_4", Outcome::Returns(0xffff)),
        ("prefix_2", Outcome::Returns(0x214)),
        ("prefix_5", Outcome::Panics),
        ("prefix_array_0", Outcome::Returns(0xff)),
        ("prefix_mut_2", Outcome::Returns(0x281e_630a)),
        ("copy_len_2", Outcome::Returns(0x0002_0100)),
        ("copy_len_3", Outcome::Panics),
        ("copy_from_2", Outcome::Returns(0x0605_0403)),
        ("copy_from_3", Outcome::Panics),
        ("chunks_mut3_4", Outcome::Returns(0x0101_0907_140a)),
        ("chunks_mut3_2", Outcome::Returns(0x0002_281e_1409)),
        ("chunks_mut0_4", Outcome::Panics),
        ("hash64_1to3_0", Outcome::Panics),
        ("hash64_1to3_3", Outcome::Returns(0x0123_4567_abba_cedc)),
    ] {
        let probe = probes.iter().find(|p| p.id == id).expect("probe exists");
        assert_eq!(format!("{:?}", probe.outcome), format!("{expected:?}"), "host outcome of {id}");
    }

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-slice-api-")
        .tempdir()
        .expect("create slice_api differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("slice_api_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("slice_api_v2.rs");
    fs::write(&src_path, SLICE_API_DEFS).expect("write slice_api_v2.rs");
    let selected: Vec<&str> = FUNCS.iter().map(|f| f.name).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "slice_api_v2", &src_path, &selected);

    // Every body holds its function's slice op, followed by the `unwrap` it
    // calls, if any.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for func in &FUNCS {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{}", func.name)))
            .unwrap_or_else(|| panic!("missing body {}", func.name));
        let kinds: Vec<&str> = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| blk["terminator"]["kind"] == "core_call")
            .map(|blk| blk["terminator"]["op"]["kind"].as_str().unwrap_or(""))
            .filter(|kind| CHECKED_OPS.contains(kind))
            .collect();
        assert_eq!(kinds, func.ops, "{}: slice core calls", func.name);
    }

    let func_of = |name: &str| {
        FUNCS.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("unknown function {name}"))
    };
    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private noncomputable def isUnsigned (w : IntWidth) (bits : Nat) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.ret with\n\
         \x20   | .scalar sv =>\n\
         \x20     IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)\n\
         \x20   | _ => false\n\
         \x20 | _ => false\n\n\
         private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.aborted _)) => true\n\
         \x20 | _ => false\n\n"
    );
    for probe in &probes {
        let func = func_of(probe.func);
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
            Outcome::Returns(bits) => {
                format!("isUnsigned {w} {bits} {run}", w = width_str(func.ret.width).0)
            }
            Outcome::Panics => format!("isAborted {run}"),
        };
        batch_lean.push_str(&format!(
            "theorem case_{id} : {check} = true := by decide +kernel\n",
            id = probe.id
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SliceApiMatrix.lean", &batch_lean);

    let mut miri_src = SLICE_API_DEFS.to_owned();
    for probe in &probes {
        let func = func_of(probe.func);
        miri_src.push_str(&format!(
            "\npub fn miri_{id}() -> {ret} {{\n    \
             let x: usize = core::hint::black_box({arg});\n    {func}(x)\n}}\n",
            id = probe.id,
            ret = func.ret.rust,
            arg = probe.arg,
            func = probe.func,
        ));
    }
    let miri_src_path = work_dir.join("slice_api_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let ret_of =
        |probe: &Probe, bits: u128| MirValue::Int { int_kind: func_of(probe.func).ret.kind, bits };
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
                    Some(ret_of(probe, bits)),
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
        .expect("execute live Miri batch for slice_api probes");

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
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&ret_of(probe, bits)));
        let miri_leg = observed_to_leg(miri);
        // `tools/anneal-mir-eval` decodes these slice ops but does not
        // evaluate them, so the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_slice_api_op_lag".into());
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
