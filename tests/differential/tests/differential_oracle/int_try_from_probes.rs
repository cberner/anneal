// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for the checked
//! integer conversions `<$target as TryFrom<$source>>::try_from` and
//! `<$source as TryInto<$target>>::try_into` (`CoreCallOp::IntTryFrom`) and
//! for `Result::unwrap` on their result (`CoreCallOp::ResultUnwrap`):
//!
//! 1. One conversion from each of the four `core` macro families: only an
//!    upper bound (`u128` to `u64`, `u8` to `i8`), only a lower bound (`i8` to
//!    `u8`), both bounds (`i32` to `u8`, `i64` to `i16`), and the
//!    pointer-sized impls (`usize` to `u32`, `i128` to `isize`).
//! 2. Boundary values: the target's minimum and maximum (`Ok`) and the values
//!    just outside them (`Err`). A `match` maps `Err` to a sentinel that no
//!    `Ok` value produces, so the returned scalar identifies the outcome.
//! 3. `Result::unwrap`, which returns the `Ok` value and panics on `Err`
//!    (`.aborted` in Lean under `-Cpanic=abort`, a panic in live Miri).
//! 4. `TryInto::try_into` calls, which capture lowers to the same op.
//! 5. Direct kernel-checked theorems for two fail-closed cases: a conversion
//!    whose destination is not a `Result`, and an `unwrap` whose argument is
//!    not a `Result`.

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

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const INT_TRY_FROM_DEFS: &str = r#"
pub fn code_i32_u8(x: i32) -> u16 {
    match u8::try_from(x) {
        Ok(v) => v as u16,
        Err(_) => 0x100,
    }
}

pub fn code_u128_u64(x: u128) -> u128 {
    match u64::try_from(x) {
        Ok(v) => v as u128,
        Err(_) => u128::MAX,
    }
}

pub fn code_i64_i16(x: i64) -> i32 {
    match i16::try_from(x) {
        Ok(v) => v as i32,
        Err(_) => i32::MAX,
    }
}

pub fn code_u8_i8(x: u8) -> i16 {
    match i8::try_from(x) {
        Ok(v) => v as i16,
        Err(_) => 0x100,
    }
}

pub fn code_i8_u8(x: i8) -> u16 {
    match u8::try_from(x) {
        Ok(v) => v as u16,
        Err(_) => 0x100,
    }
}

pub fn code_usize_u32(x: usize) -> u64 {
    match u32::try_from(x) {
        Ok(v) => v as u64,
        Err(_) => u64::MAX,
    }
}

pub fn code_i128_isize(x: i128) -> i128 {
    match isize::try_from(x) {
        Ok(v) => v as i128,
        Err(_) => i128::MAX,
    }
}

pub fn code_into_u64_u32(x: u64) -> u64 {
    let r: Result<u32, _> = x.try_into();
    match r {
        Ok(v) => v as u64,
        Err(_) => u64::MAX,
    }
}

pub fn unwrap_u128_u64(x: u128) -> u64 {
    u64::try_from(x).unwrap()
}

pub fn unwrap_into_i32_u8(x: i32) -> u8 {
    x.try_into().unwrap()
}

pub fn high_half(y: u128) -> u64 {
    (y >> 64).try_into().unwrap()
}
"#;

/// A primitive integer type as the capture, Lean, and Miri legs name it.
#[derive(Clone, Copy)]
struct Int {
    rust: &'static str,
    width: LeanIntWidth,
    signed: bool,
    kind: IntKind,
}

const U8: Int = Int { rust: "u8", width: LeanIntWidth::I8, signed: false, kind: IntKind::U8 };
const U16: Int = Int { rust: "u16", width: LeanIntWidth::I16, signed: false, kind: IntKind::U16 };
const U32: Int = Int { rust: "u32", width: LeanIntWidth::I32, signed: false, kind: IntKind::U32 };
const U64: Int = Int { rust: "u64", width: LeanIntWidth::I64, signed: false, kind: IntKind::U64 };
const U128: Int =
    Int { rust: "u128", width: LeanIntWidth::I128, signed: false, kind: IntKind::U128 };
const USIZE: Int =
    Int { rust: "usize", width: LeanIntWidth::Isize, signed: false, kind: IntKind::Usize };
const I8: Int = Int { rust: "i8", width: LeanIntWidth::I8, signed: true, kind: IntKind::I8 };
const I16: Int = Int { rust: "i16", width: LeanIntWidth::I16, signed: true, kind: IntKind::I16 };
const I32: Int = Int { rust: "i32", width: LeanIntWidth::I32, signed: true, kind: IntKind::I32 };
const I64: Int = Int { rust: "i64", width: LeanIntWidth::I64, signed: true, kind: IntKind::I64 };
const I128: Int =
    Int { rust: "i128", width: LeanIntWidth::I128, signed: true, kind: IntKind::I128 };
const ISIZE: Int =
    Int { rust: "isize", width: LeanIntWidth::Isize, signed: true, kind: IntKind::Isize };

impl Int {
    /// The capture JSON encoding of this type as an `IntTy`.
    fn capture_json(self) -> Value {
        json!({ "width": width_str(self.width).1, "signed": self.signed })
    }
}

/// One function of [`INT_TRY_FROM_DEFS`]: it converts its `arg` to `dst` and
/// returns a `ret`. `unwraps` says whether it calls `Result::unwrap` on the
/// conversion result instead of matching on it.
struct Func {
    name: &'static str,
    arg: Int,
    dst: Int,
    ret: Int,
    unwraps: bool,
}

const FUNCS: [Func; 11] = [
    Func { name: "code_i32_u8", arg: I32, dst: U8, ret: U16, unwraps: false },
    Func { name: "code_u128_u64", arg: U128, dst: U64, ret: U128, unwraps: false },
    Func { name: "code_i64_i16", arg: I64, dst: I16, ret: I32, unwraps: false },
    Func { name: "code_u8_i8", arg: U8, dst: I8, ret: I16, unwraps: false },
    Func { name: "code_i8_u8", arg: I8, dst: U8, ret: U16, unwraps: false },
    Func { name: "code_usize_u32", arg: USIZE, dst: U32, ret: U64, unwraps: false },
    Func { name: "code_i128_isize", arg: I128, dst: ISIZE, ret: I128, unwraps: false },
    Func { name: "code_into_u64_u32", arg: U64, dst: U32, ret: U64, unwraps: false },
    Func { name: "unwrap_u128_u64", arg: U128, dst: U64, ret: U64, unwraps: true },
    Func { name: "unwrap_into_i32_u8", arg: I32, dst: U8, ret: U8, unwraps: true },
    Func { name: "high_half", arg: U128, dst: U64, ret: U64, unwraps: true },
];

/// What a probe's function does on its argument.
#[derive(Clone, Copy)]
enum Outcome {
    /// It returns the value with this bit pattern at the return type's width.
    Returns(u128),
    /// `Result::unwrap` panics on an `Err`.
    Panics,
}

/// One probe: call `func` on the argument bit pattern `arg_bits` (written as
/// the Rust expression `arg_lit`) and expect `outcome`. Each expectation is
/// computed by the host's own `TryFrom` impl.
struct Probe {
    id: &'static str,
    func: &'static str,
    arg_lit: &'static str,
    arg_bits: u128,
    outcome: Outcome,
}

/// The outcome of an `unwrap_*` function whose conversion gave `converted`.
fn unwrapped<T: Into<u128>, E>(converted: Result<T, E>) -> Outcome {
    converted.map_or(Outcome::Panics, |v| Outcome::Returns(v.into()))
}

fn probes() -> Vec<Probe> {
    let p = |id, func, arg_lit, arg_bits, outcome| Probe { id, func, arg_lit, arg_bits, outcome };
    let ret = Outcome::Returns;
    // The host mirrors of the `code_*` functions, as return-width bit patterns.
    let i32_u8 = |x: i32| ret(u8::try_from(x).map_or(0x100, u128::from));
    let u128_u64 = |x: u128| ret(u64::try_from(x).map_or(u128::MAX, u128::from));
    let i64_i16 = |x: i64| ret(u128::from(i16::try_from(x).map_or(i32::MAX, i32::from) as u32));
    let u8_i8 = |x: u8| ret(u128::from(i8::try_from(x).map_or(0x100, i16::from) as u16));
    let i8_u8 = |x: i8| ret(u8::try_from(x).map_or(0x100, u128::from));
    let usize_u32 = |x: usize| ret(u32::try_from(x).map_or(u128::from(u64::MAX), u128::from));
    let i128_isize = |x: i128| ret(isize::try_from(x).map_or(i128::MAX, |v| v as i128) as u128);
    let u64_u32 = |x: u64| ret(u32::try_from(x).map_or(u128::from(u64::MAX), u128::from));
    let isize_min = isize::MIN as i128;
    let isize_max = isize::MAX as i128;
    vec![
        p("i32_u8_zero", "code_i32_u8", "0", 0, i32_u8(0)),
        p("i32_u8_max", "code_i32_u8", "255", 255, i32_u8(255)),
        p("i32_u8_above", "code_i32_u8", "256", 256, i32_u8(256)),
        p("i32_u8_neg_one", "code_i32_u8", "-1", 0xffff_ffff, i32_u8(-1)),
        p("i32_u8_min", "code_i32_u8", "i32::MIN", 0x8000_0000, i32_u8(i32::MIN)),
        p(
            "u128_u64_max",
            "code_u128_u64",
            "u64::MAX as u128",
            u128::from(u64::MAX),
            u128_u64(u128::from(u64::MAX)),
        ),
        p("u128_u64_above", "code_u128_u64", "1u128 << 64", 1 << 64, u128_u64(1 << 64)),
        p("u128_u64_top", "code_u128_u64", "u128::MAX", u128::MAX, u128_u64(u128::MAX)),
        p("i64_i16_min", "code_i64_i16", "-32768", u128::from(-32768i64 as u64), i64_i16(-32768)),
        p("i64_i16_below", "code_i64_i16", "-32769", u128::from(-32769i64 as u64), i64_i16(-32769)),
        p("i64_i16_max", "code_i64_i16", "32767", 32767, i64_i16(32767)),
        p("i64_i16_above", "code_i64_i16", "32768", 32768, i64_i16(32768)),
        p("u8_i8_max", "code_u8_i8", "127", 127, u8_i8(127)),
        p("u8_i8_above", "code_u8_i8", "128", 128, u8_i8(128)),
        p("i8_u8_zero", "code_i8_u8", "0", 0, i8_u8(0)),
        p("i8_u8_neg_one", "code_i8_u8", "-1", 0xff, i8_u8(-1)),
        p("i8_u8_max", "code_i8_u8", "i8::MAX", 0x7f, i8_u8(i8::MAX)),
        p(
            "usize_u32_max",
            "code_usize_u32",
            "u32::MAX as usize",
            u128::from(u32::MAX),
            usize_u32(u32::MAX as usize),
        ),
        p(
            "usize_u32_above",
            "code_usize_u32",
            "(u32::MAX as usize) + 1",
            u128::from(u32::MAX) + 1,
            usize_u32(u32::MAX as usize + 1),
        ),
        p(
            "i128_isize_min",
            "code_i128_isize",
            "isize::MIN as i128",
            isize_min as u128,
            i128_isize(isize_min),
        ),
        p(
            "i128_isize_below",
            "code_i128_isize",
            "(isize::MIN as i128) - 1",
            (isize_min - 1) as u128,
            i128_isize(isize_min - 1),
        ),
        p(
            "i128_isize_above",
            "code_i128_isize",
            "(isize::MAX as i128) + 1",
            (isize_max + 1) as u128,
            i128_isize(isize_max + 1),
        ),
        p(
            "into_u64_u32_max",
            "code_into_u64_u32",
            "u32::MAX as u64",
            u128::from(u32::MAX),
            u64_u32(u64::from(u32::MAX)),
        ),
        p(
            "into_u64_u32_above",
            "code_into_u64_u32",
            "(u32::MAX as u64) + 1",
            u128::from(u32::MAX) + 1,
            u64_u32(u64::from(u32::MAX) + 1),
        ),
        p(
            "unwrap_u128_u64_max",
            "unwrap_u128_u64",
            "u64::MAX as u128",
            u128::from(u64::MAX),
            unwrapped(u64::try_from(u128::from(u64::MAX))),
        ),
        p(
            "unwrap_u128_u64_above",
            "unwrap_u128_u64",
            "(u64::MAX as u128) + 1",
            u128::from(u64::MAX) + 1,
            unwrapped(u64::try_from(u128::from(u64::MAX) + 1)),
        ),
        p("unwrap_i32_u8_fits", "unwrap_into_i32_u8", "200", 200, unwrapped(u8::try_from(200i32))),
        p(
            "unwrap_i32_u8_neg_one",
            "unwrap_into_i32_u8",
            "-1",
            0xffff_ffff,
            unwrapped(u8::try_from(-1i32)),
        ),
        p(
            "high_half_top",
            "high_half",
            "u128::MAX",
            u128::MAX,
            unwrapped(u64::try_from(u128::MAX >> 64)),
        ),
        p(
            "high_half_mixed",
            "high_half",
            "0x1234_5678_9abc_def0_0000_0000_0000_0001",
            0x1234_5678_9abc_def0_0000_0000_0000_0001,
            unwrapped(u64::try_from(0x1234_5678_9abc_def0_0000_0000_0000_0001u128 >> 64)),
        ),
    ]
}

#[test]
fn int_try_from_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-int-try-from-")
        .tempdir()
        .expect("create int_try_from differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("int_try_from_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("int_try_from_v2.rs");
    fs::write(&src_path, INT_TRY_FROM_DEFS).expect("write int_try_from_v2.rs");
    let selected: Vec<&str> = FUNCS.iter().map(|f| f.name).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "int_try_from_v2", &src_path, &selected);

    // Every body has exactly one `int_try_from` core call with the function's
    // own source and target types, for `TryFrom::try_from` and
    // `TryInto::try_into` alike, followed by one `result_unwrap` exactly when
    // the function unwraps the result.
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
            .collect();
        let expected_conversion = json!({
            "kind": "int_try_from",
            "src": func.arg.capture_json(),
            "dst": func.dst.capture_json(),
        });
        assert_eq!(
            ops.first().copied(),
            Some(&expected_conversion),
            "{} must start with its int_try_from core call",
            func.name
        );
        let rest: Vec<&str> = ops[1..].iter().map(|op| op["kind"].as_str().unwrap_or("")).collect();
        let expected_rest: &[&str] = if func.unwraps { &["result_unwrap"] } else { &[] };
        assert_eq!(rest, expected_rest, "{}: core calls after the conversion", func.name);
    }

    let func_of = |name: &str| {
        FUNCS.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("unknown function {name}"))
    };
    let probes = probes();
    // The probes must exercise both results of `unwrap` and of the `match`.
    assert_eq!(probes.iter().filter(|p| matches!(p.outcome, Outcome::Panics)).count(), 2);

    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private noncomputable def isScalarWithSign (w : IntWidth) (signed : Bool) (bits : Nat) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.ret with\n\
         \x20   | .scalar sv =>\n\
         \x20     IntWidth.beq sv.width w && (sv.signed == signed) && (sv.bits == BitVec.ofNat 128 bits)\n\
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
                width: func.arg.width,
                signed: func.arg.signed,
                bits: probe.arg_bits,
            })],
            caller_mem: vec![],
        };
        let run = format!("(runCase prog_{} {})", probe.func, render_lean_query_literal(&query));
        let check = match probe.outcome {
            Outcome::Returns(bits) => format!(
                "isScalarWithSign {w} {signed} {bits} {run}",
                w = width_str(func.ret.width).0,
                signed = func.ret.signed,
            ),
            Outcome::Panics => format!("isAborted {run}"),
        };
        batch_lean.push_str(&format!(
            "theorem case_{id} : {check} = true := by decide +kernel\n",
            id = probe.id
        ));
    }
    batch_lean.push_str(
        r#"
private theorem direct_int_try_from_non_result_dst_unsupported :
    (match execCoreCallOp MemoryState.empty (.intTryFrom .i32 true .i8 false)
        [(.int .i32 true, .scalar ⟨.i32, true, BitVec.ofNat 128 1⟩)]
        (.int .i8 false) with
     | .error .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_result_unwrap_non_result_arg_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty
        (.resultUnwrap (.int .i8 false) (.int .i8 false))
        [(.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩)]
        (.int .i8 false) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "IntTryFromMatrix.lean", &batch_lean);

    let mut miri_src = INT_TRY_FROM_DEFS.to_owned();
    for probe in &probes {
        let func = func_of(probe.func);
        miri_src.push_str(&format!(
            "\npub fn miri_{id}() -> {ret} {{\n    \
             let x: {arg} = core::hint::black_box({lit});\n    {func}(x)\n}}\n",
            id = probe.id,
            ret = func.ret.rust,
            arg = func.arg.rust,
            lit = probe.arg_lit,
            func = probe.func,
        ));
    }
    let miri_src_path = work_dir.join("int_try_from_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let ret_of =
        |probe: &Probe, bits: u128| MirValue::Int { int_kind: func_of(probe.func).ret.kind, bits };
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|probe| {
            let miri_fn = format!("miri_{}", probe.id);
            match probe.outcome {
                Outcome::Returns(bits) => mk_miri_case(
                    probe.id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(ret_of(probe, bits)),
                ),
                Outcome::Panics => {
                    let mut case = mk_miri_case(
                        probe.id,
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
        .expect("execute live Miri batch for int_try_from probes");

    for probe in &probes {
        let miri = &miri_outcomes[probe.id];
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
        // `tools/anneal-mir-eval` decodes `int_try_from` and `result_unwrap`
        // but does not evaluate them, so the optional mirror leg is reported
        // as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_int_try_from_op_lag".into());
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
