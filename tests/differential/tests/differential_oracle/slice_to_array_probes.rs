// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for the
//! slice-to-array operations
//! `<[T]>::{first_chunk, last_chunk, as_chunks, as_chunks_mut}`
//! (`CoreCallOp::{SliceFirstChunk, SliceLastChunk, SliceAsChunks,
//! SliceAsChunksMut}`), the conversions
//! `<[T; N] as TryFrom<&[T]>>::try_from` and
//! `<&[T; N] as TryFrom<&[T]>>::try_from`
//! (`CoreCallOp::{ArrayTryFromSlice, ArrayRefTryFromSlice}`, also reached
//! through `TryInto::try_into`), and `Result::unwrap` on their result
//! (`CoreCallOp::ResultUnwrap`):
//!
//! 1. Each function takes a length `n` and runs its operation on the first
//!    `n` elements of a local array, so a probe for every `n` from `0` to the
//!    array length covers the slices that are too short, exactly long enough,
//!    and longer than the chunk. The returned scalar encodes the outcome:
//!    the chunk's bytes, the chunk and remainder lengths, or a sentinel that
//!    no `Some` or `Ok` result produces.
//! 2. `Option::unwrap` and `Result::unwrap` panic on `None` and `Err`
//!    (`.aborted` in Lean under `-Cpanic=abort`, a panic in live Miri), and
//!    so does `as_chunks::<0>`.
//! 3. The xxh3 `get_u64` read, `u64::from_le_bytes` of an eight-byte
//!    subslice converted with `try_into().unwrap()`.
//! 4. `as_chunks` and `as_chunks_mut` on slices of arrays, as xxh3 takes the
//!    64-byte stripes of a block in groups of four. The results read the last
//!    chunk and the remainder, so a wrong element size changes them.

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
    render_lean_query_literal, width_str,
};

/// Defines the probe functions twice from one source: as the text of the
/// captured Profile v2 crate and the live Miri crate, and as the module
/// `host`, whose results are the expected outcomes.
macro_rules! probe_defs {
    ($($item:item)*) => {
        const SLICE_TO_ARRAY_DEFS: &str = stringify!($($item)*);

        mod host {
            $($item)*
        }
    };
}

probe_defs! {
    pub fn first2(n: usize) -> u16 {
        let buf = [10u8, 20, 30, 40];
        match buf[0..n].first_chunk::<2>() {
            Some(c) => (c[0] as u16) << 8 | c[1] as u16,
            None => 0xffff,
        }
    }

    pub fn last2(n: usize) -> u16 {
        let buf = [10u8, 20, 30, 40];
        match buf[0..n].last_chunk::<2>() {
            Some(c) => (c[0] as u16) << 8 | c[1] as u16,
            None => 0xffff,
        }
    }

    pub fn chunks3(n: usize) -> u32 {
        let buf = [10u8, 20, 30, 40];
        let (c, r) = buf[0..n].as_chunks::<3>();
        let mut code = (c.len() as u32) << 16 | (r.len() as u32) << 8;
        if c.len() > 0 {
            code |= c[0][2] as u32;
        }
        if r.len() > 0 {
            code += (r[0] as u32) << 24;
        }
        code
    }

    pub fn chunks0(n: usize) -> usize {
        let buf = [10u8, 20, 30, 40];
        buf[0..n].as_chunks::<0>().1.len()
    }

    pub fn try_val2(n: usize) -> u16 {
        let buf = [10u8, 20, 30, 40];
        match <[u8; 2]>::try_from(&buf[0..n]) {
            Ok(a) => (a[0] as u16) << 8 | a[1] as u16,
            Err(_) => 0xffff,
        }
    }

    pub fn try_ref2(n: usize) -> u16 {
        let buf = [10u8, 20, 30, 40];
        let r: Result<&[u8; 2], _> = buf[0..n].try_into();
        match r {
            Ok(a) => (a[0] as u16) << 8 | a[1] as u16,
            Err(_) => 0xffff,
        }
    }

    pub fn unwrap_val4(n: usize) -> u32 {
        let buf = [10u8, 20, 30, 40];
        let a: [u8; 4] = buf[0..n].try_into().unwrap();
        u32::from_le_bytes(a)
    }

    pub fn unwrap_ref2(n: usize) -> u16 {
        let buf = [10u8, 20, 30, 40];
        let a: &[u8; 2] = buf[2..n].try_into().unwrap();
        (a[0] as u16) << 8 | a[1] as u16
    }

    pub fn first3_unwrap(n: usize) -> u8 {
        let buf = [10u8, 20, 30, 40];
        buf[0..n].first_chunk::<3>().unwrap()[2]
    }

    pub fn get_u64(i: usize) -> u64 {
        let buf: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
        u64::from_le_bytes(buf[i * 8..(i + 1) * 8].try_into().unwrap())
    }

    pub fn arrays2(n: usize) -> u32 {
        let buf = [[1u8, 2], [3, 4], [5, 6], [7, 8], [9, 10]];
        let (c, r) = buf.split_at(n).0.as_chunks::<2>();
        let mut code = (c.len() as u32) << 16 | (r.len() as u32) << 8;
        if c.len() > 0 {
            code |= c[c.len() - 1][1][0] as u32;
        }
        if r.len() > 0 {
            code += (r[0][1] as u32) << 24;
        }
        code
    }

    pub fn arrays2_mut(n: usize) -> u64 {
        let mut buf = [[1u16, 2], [3, 4], [5, 6], [7, 8], [9, 10]];
        let (c, r) = buf.split_at_mut(n).0.as_chunks_mut::<2>();
        if c.len() > 0 {
            c[c.len() - 1][1][0] = 0x55;
        }
        if r.len() > 0 {
            r[0][1] = 0x66;
        }
        let odd = buf[0][1] as u64 | (buf[2][1] as u64) << 16 | (buf[4][1] as u64) << 32;
        odd | (buf[1][0] as u64) << 40 | (buf[3][0] as u64) << 48
    }

    pub fn arrays0(n: usize) -> usize {
        let buf = [[1u8, 2], [3, 4]];
        buf.split_at(n).0.as_chunks::<0>().1.len()
    }

    #[derive(Clone, Copy)]
    pub struct Lane(pub u32, pub u8);

    pub fn lanes2(n: usize) -> u32 {
        let x = Lane(n as u32, 7);
        let buf = [[Lane(1, 2), x], [x, Lane(3, 4)], [Lane(5, 6), x]];
        let (c, r) = buf.as_chunks::<2>();
        (c[0][1][1].1 as u32) << 8 | r[0][1].0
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
/// calls (slice indexing, `len`, `from_le_bytes`) are not checked.
const CHECKED_OPS: [&str; 8] = [
    "slice_first_chunk",
    "slice_last_chunk",
    "slice_as_chunks",
    "slice_as_chunks_mut",
    "array_try_from_slice",
    "array_ref_try_from_slice",
    "result_unwrap",
    "option_unwrap",
];

/// One function of [`SLICE_TO_ARRAY_DEFS`], returning a `ret`, whose core
/// calls of the [`CHECKED_OPS`] kinds are `ops`, in this order. `ops[0]`
/// operates on `[elem; len]` chunks.
struct Func {
    name: &'static str,
    ret: Int,
    ops: &'static [&'static str],
    elem: Elem,
    len: usize,
}

/// The element type of the slice that a [`Func`] splits or converts.
#[derive(Clone, Copy)]
enum Elem {
    U8,
    /// `[u8; 2]`.
    Bytes2,
    /// `[u16; 2]`.
    Words2,
    /// `[Lane; 2]`, an array of a struct.
    Lanes2,
}

impl Elem {
    /// Whether `ty` is the capture of this type.
    fn matches(self, ty: &Value) -> bool {
        let int = |width: &str| json!({ "kind": "int", "width": width, "signed": false });
        let pair = |elem: Value| json!({ "kind": "array", "elem": elem, "len": 2 });
        match self {
            Self::U8 => *ty == int("i8"),
            Self::Bytes2 => *ty == pair(int("i8")),
            Self::Words2 => *ty == pair(int("i16")),
            Self::Lanes2 => {
                ty["kind"] == "array"
                    && ty["len"] == 2
                    && ty["elem"]["kind"] == "struct"
                    && ty["elem"]["fields"] == json!([int("i32"), int("i8")])
            }
        }
    }
}

const fn func(
    name: &'static str,
    ret: Int,
    ops: &'static [&'static str],
    elem: Elem,
    len: usize,
) -> Func {
    Func { name, ret, ops, elem, len }
}

const FUNCS: [Func; 14] = [
    func("first2", U16, &["slice_first_chunk"], Elem::U8, 2),
    func("last2", U16, &["slice_last_chunk"], Elem::U8, 2),
    func("chunks3", U32, &["slice_as_chunks"], Elem::U8, 3),
    func("chunks0", USIZE, &["slice_as_chunks"], Elem::U8, 0),
    func("try_val2", U16, &["array_try_from_slice"], Elem::U8, 2),
    func("try_ref2", U16, &["array_ref_try_from_slice"], Elem::U8, 2),
    func("unwrap_val4", U32, &["array_try_from_slice", "result_unwrap"], Elem::U8, 4),
    func("unwrap_ref2", U16, &["array_ref_try_from_slice", "result_unwrap"], Elem::U8, 2),
    func("first3_unwrap", U8, &["slice_first_chunk", "option_unwrap"], Elem::U8, 3),
    func("get_u64", U64, &["array_try_from_slice", "result_unwrap"], Elem::U8, 8),
    func("arrays2", U32, &["slice_as_chunks"], Elem::Bytes2, 2),
    func("arrays2_mut", U64, &["slice_as_chunks_mut"], Elem::Words2, 2),
    func("arrays0", USIZE, &["slice_as_chunks"], Elem::Bytes2, 0),
    func("lanes2", U32, &["slice_as_chunks"], Elem::Lanes2, 2),
];

/// What a probe's function does on its argument.
#[derive(Clone, Copy, Debug)]
enum Outcome {
    /// It returns the value with this bit pattern at the return type's width.
    Returns(u128),
    /// An `unwrap`, `as_chunks::<0>`, or a slice index panics.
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
    for n in 0..=4 {
        push("first2", n, host_outcome(host::first2, n));
        push("last2", n, host_outcome(host::last2, n));
        push("chunks3", n, host_outcome(host::chunks3, n));
        push("try_val2", n, host_outcome(host::try_val2, n));
        push("try_ref2", n, host_outcome(host::try_ref2, n));
        push("unwrap_val4", n, host_outcome(host::unwrap_val4, n));
        push("first3_unwrap", n, host_outcome(host::first3_unwrap, n));
    }
    for n in 2..=4 {
        push("unwrap_ref2", n, host_outcome(host::unwrap_ref2, n));
    }
    push("chunks0", 4, host_outcome(|n| host::chunks0(n) as u64, 4));
    // One past the five arrays panics in `split_at`.
    for n in 0..=6 {
        push("arrays2", n, host_outcome(host::arrays2, n));
        push("arrays2_mut", n, host_outcome(host::arrays2_mut, n));
    }
    push("arrays0", 2, host_outcome(|n| host::arrays0(n) as u64, 2));
    push("lanes2", 9, host_outcome(host::lanes2, 9));
    for i in 0..=2 {
        push("get_u64", i, host_outcome(host::get_u64, i));
    }
    probes
}

#[test]
fn slice_to_array_differential_probes_pass_live() {
    let probes = probes();
    // The probes must exercise both outcomes of every check: `None` and
    // `Err` (sentinels) as well as panics.
    let panics = probes.iter().filter(|p| matches!(p.outcome, Outcome::Panics)).count();
    assert_eq!(panics, 14, "panicking probes");
    for (id, expected) in [
        ("first2_1", Outcome::Returns(0xffff)),
        ("first2_3", Outcome::Returns(0x0a14)),
        ("last2_4", Outcome::Returns(0x1e28)),
        ("chunks3_4", Outcome::Returns(0x2801_011e)),
        ("chunks3_2", Outcome::Returns(0x0a00_0200)),
        ("try_val2_3", Outcome::Returns(0xffff)),
        ("try_ref2_2", Outcome::Returns(0x0a14)),
        ("unwrap_val4_4", Outcome::Returns(0x281e_140a)),
        ("get_u64_1", Outcome::Returns(0x100f_0e0d_0c0b_0a09)),
        ("get_u64_2", Outcome::Panics),
        ("chunks0_4", Outcome::Panics),
        ("arrays2_1", Outcome::Returns(0x0200_0100)),
        ("arrays2_4", Outcome::Returns(0x0002_0007)),
        ("arrays2_5", Outcome::Returns(0x0a02_0107)),
        ("arrays2_6", Outcome::Panics),
        ("arrays2_mut_3", Outcome::Returns(0x0007_550a_0066_0002)),
        ("arrays2_mut_5", Outcome::Returns(0x0055_0366_0006_0002)),
        ("arrays0_2", Outcome::Panics),
        ("lanes2_9", Outcome::Returns(0x0409)),
    ] {
        let probe = probes.iter().find(|p| p.id == id).expect("probe exists");
        assert_eq!(format!("{:?}", probe.outcome), format!("{expected:?}"), "host outcome of {id}");
    }

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-slice-to-array-")
        .tempdir()
        .expect("create slice_to_array differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("slice_to_array_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("slice_to_array_v2.rs");
    fs::write(&src_path, SLICE_TO_ARRAY_DEFS).expect("write slice_to_array_v2.rs");
    let selected: Vec<&str> = FUNCS.iter().map(|f| f.name).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "slice_to_array_v2", &src_path, &selected);

    // Every body holds its function's slice-to-array op on `[elem; len]`
    // chunks, followed by the `unwrap` it calls, if any.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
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
        let kinds: Vec<&str> = ops.iter().map(|op| op["kind"].as_str().unwrap_or("")).collect();
        assert_eq!(kinds, func.ops, "{}: slice-to-array core calls", func.name);
        assert!(func.elem.matches(&ops[0]["elem"]), "{}: element type {}", func.name, ops[0]);
        assert_eq!(ops[0]["len"], func.len, "{}: chunk length", func.name);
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
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SliceToArrayMatrix.lean", &batch_lean);

    let mut miri_src = SLICE_TO_ARRAY_DEFS.to_owned();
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
    let miri_src_path = work_dir.join("slice_to_array_miri.rs");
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
        .expect("execute live Miri batch for slice_to_array probes");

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
        // `tools/anneal-mir-eval` decodes the slice-to-array ops but does
        // not evaluate them, so the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_slice_to_array_op_lag".into());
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
