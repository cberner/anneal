// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for the lossless
//! integer conversions `<$large as From<$small>>::from` and
//! `<$small as Into<$large>>::into` (`CoreCallOp::IntFrom`):
//!
//! 1. Unsigned to unsigned, signed to signed, and unsigned to signed
//!    conversions, including the pointer-sized targets `usize` and `isize`.
//! 2. Boundary values: the unsigned maximum (zero extension), negative signed
//!    values and the signed minimum (sign extension), and an unsigned source
//!    with its top bit set converted to a signed type (stays non-negative).
//! 3. `Into::into` calls, which capture lowers to the same op.
//! 4. Direct kernel-checked `execCoreCallOp` theorems for the fail-closed
//!    cases: a pair without a lossless `From` impl, and an argument or
//!    destination type that disagrees with the op.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::{Value, json};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, width_str,
};

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const INT_FROM_DEFS: &str = r#"
pub fn from_u8_u16(x: u8) -> u16 {
    u16::from(x)
}

pub fn from_u32_u64(x: u32) -> u64 {
    u64::from(x)
}

pub fn from_u64_u128(x: u64) -> u128 {
    u128::from(x)
}

pub fn from_u16_usize(x: u16) -> usize {
    usize::from(x)
}

pub fn from_i8_i64(x: i8) -> i64 {
    i64::from(x)
}

pub fn from_i32_i128(x: i32) -> i128 {
    i128::from(x)
}

pub fn from_i16_isize(x: i16) -> isize {
    isize::from(x)
}

pub fn from_u8_i16(x: u8) -> i16 {
    i16::from(x)
}

pub fn from_u64_i128(x: u64) -> i128 {
    i128::from(x)
}

pub fn from_u8_isize(x: u8) -> isize {
    isize::from(x)
}

pub fn into_u32_u64(x: u32) -> u64 {
    x.into()
}

pub fn into_i8_i128(x: i8) -> i128 {
    x.into()
}

pub fn into_u16_i64(x: u16) -> i64 {
    x.into()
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

/// One conversion function of [`INT_FROM_DEFS`].
struct Conv {
    func: &'static str,
    src: Int,
    dst: Int,
}

const CONVS: [Conv; 13] = [
    Conv { func: "from_u8_u16", src: U8, dst: U16 },
    Conv { func: "from_u32_u64", src: U32, dst: U64 },
    Conv { func: "from_u64_u128", src: U64, dst: U128 },
    Conv { func: "from_u16_usize", src: U16, dst: USIZE },
    Conv { func: "from_i8_i64", src: I8, dst: I64 },
    Conv { func: "from_i32_i128", src: I32, dst: I128 },
    Conv { func: "from_i16_isize", src: I16, dst: ISIZE },
    Conv { func: "from_u8_i16", src: U8, dst: I16 },
    Conv { func: "from_u64_i128", src: U64, dst: I128 },
    Conv { func: "from_u8_isize", src: U8, dst: ISIZE },
    Conv { func: "into_u32_u64", src: U32, dst: U64 },
    Conv { func: "into_i8_i128", src: I8, dst: I128 },
    Conv { func: "into_u16_i64", src: U16, dst: I64 },
];

/// One probe: call `func` on the source bit pattern `arg_bits` (written as
/// the Rust literal `arg_lit`) and expect the destination bit pattern
/// `expected_bits`. Each expectation is computed by the host's own `From`
/// impl.
struct Probe {
    id: &'static str,
    func: &'static str,
    arg_lit: &'static str,
    arg_bits: u128,
    expected_bits: u128,
}

fn probes() -> Vec<Probe> {
    let p = |id, func, arg_lit, arg_bits, expected_bits| Probe {
        id,
        func,
        arg_lit,
        arg_bits,
        expected_bits,
    };
    vec![
        p("u8_u16_max", "from_u8_u16", "u8::MAX", 0xff, u128::from(u16::from(u8::MAX))),
        p("u8_u16_zero", "from_u8_u16", "0", 0, u128::from(u16::from(0u8))),
        p("u32_u64_max", "from_u32_u64", "u32::MAX", 0xffff_ffff, u128::from(u64::from(u32::MAX))),
        p("u64_u128_max", "from_u64_u128", "u64::MAX", u128::from(u64::MAX), u128::from(u64::MAX)),
        p("u16_usize_max", "from_u16_usize", "u16::MAX", 0xffff, usize::from(u16::MAX) as u128),
        p("i8_i64_neg_one", "from_i8_i64", "-1", 0xff, u128::from(i64::from(-1i8) as u64)),
        p("i8_i64_min", "from_i8_i64", "i8::MIN", 0x80, u128::from(i64::from(i8::MIN) as u64)),
        p("i8_i64_max", "from_i8_i64", "i8::MAX", 0x7f, u128::from(i64::from(i8::MAX) as u64)),
        p("i32_i128_min", "from_i32_i128", "i32::MIN", 0x8000_0000, i128::from(i32::MIN) as u128),
        p(
            "i16_isize_neg_two",
            "from_i16_isize",
            "-2",
            0xfffe,
            u128::from(isize::from(-2i16) as usize as u64),
        ),
        p("u8_i16_max", "from_u8_i16", "u8::MAX", 0xff, u128::from(i16::from(u8::MAX) as u16)),
        p(
            "u64_i128_max",
            "from_u64_i128",
            "u64::MAX",
            u128::from(u64::MAX),
            i128::from(u64::MAX) as u128,
        ),
        p(
            "u8_isize_top_bit",
            "from_u8_isize",
            "0x80",
            0x80,
            u128::from(isize::from(0x80u8) as usize as u64),
        ),
        p(
            "into_u32_u64_top_bit",
            "into_u32_u64",
            "0x8000_0000",
            0x8000_0000,
            u128::from(Into::<u64>::into(0x8000_0000u32)),
        ),
        p("into_i8_i128_min", "into_i8_i128", "i8::MIN", 0x80, Into::<i128>::into(i8::MIN) as u128),
        p(
            "into_u16_i64_max",
            "into_u16_i64",
            "u16::MAX",
            0xffff,
            u128::from(Into::<i64>::into(u16::MAX) as u64),
        ),
    ]
}

#[test]
fn int_from_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-int-from-")
        .tempdir()
        .expect("create int_from differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("int_from_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("int_from_v2.rs");
    fs::write(&src_path, INT_FROM_DEFS).expect("write int_from_v2.rs");
    let selected: Vec<&str> = CONVS.iter().map(|c| c.func).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "int_from_v2", &src_path, &selected);

    // Every body is exactly one `int_from` core call with the function's own
    // source and target types, for `From::from` and `Into::into` alike.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for conv in &CONVS {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{}", conv.func)))
            .unwrap_or_else(|| panic!("missing body {}", conv.func));
        let ops: Vec<&Value> = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| blk["terminator"]["kind"] == "core_call")
            .map(|blk| &blk["terminator"]["op"])
            .collect();
        let expected_op = json!({
            "kind": "int_from",
            "src": conv.src.capture_json(),
            "dst": conv.dst.capture_json(),
        });
        assert_eq!(ops, [&expected_op], "{} must be one int_from core call", conv.func);
    }

    let conv_of = |func: &str| {
        CONVS.iter().find(|c| c.func == func).unwrap_or_else(|| panic!("unknown function {func}"))
    };
    let probes = probes();

    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private noncomputable def isScalarWithSign (w : IntWidth) (signed : Bool) (bits : Nat) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.ret with\n\
         \x20   | .scalar sv =>\n\
         \x20     IntWidth.beq sv.width w && (sv.signed == signed) && (sv.bits == BitVec.ofNat 128 bits)\n\
         \x20   | _ => false\n\
         \x20 | _ => false\n\n"
    );
    for probe in &probes {
        let conv = conv_of(probe.func);
        let query = LeanQuery {
            args: vec![LeanVal::Scalar(LeanScalarVal {
                width: conv.src.width,
                signed: conv.src.signed,
                bits: probe.arg_bits,
            })],
            caller_mem: vec![],
        };
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalarWithSign {w} {signed} {bits} \
             (runCase prog_{func} {q_lit}) = true := by decide +kernel\n",
            id = probe.id,
            w = width_str(conv.dst.width).0,
            signed = conv.dst.signed,
            bits = probe.expected_bits,
            func = probe.func,
            q_lit = render_lean_query_literal(&query),
        ));
    }
    batch_lean.push_str(
        r#"
private theorem direct_int_from_unadmitted_pair_unsupported :
    (match execCoreCallOp MemoryState.empty (.intFrom .i32 false .i32 true)
        [(.int .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩)]
        (.int .i32 true) with
     | .error .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_int_from_wrong_arg_unsupported :
    (match execCoreCallOp MemoryState.empty (.intFrom .i8 false .i16 false)
        [(.int .i8 true, .scalar ⟨.i8, true, BitVec.ofNat 128 1⟩)]
        (.int .i16 false) with
     | .error .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_int_from_wrong_dst_unsupported :
    (match execCoreCallOp MemoryState.empty (.intFrom .i8 false .i16 false)
        [(.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩)]
        (.int .i32 false) with
     | .error .unsupported => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "IntFromMatrix.lean", &batch_lean);

    let mut miri_src = INT_FROM_DEFS.to_owned();
    for probe in &probes {
        let conv = conv_of(probe.func);
        miri_src.push_str(&format!(
            "\npub fn miri_{id}() -> {dst} {{\n    \
             let x: {src} = core::hint::black_box({lit});\n    {func}(x)\n}}\n",
            id = probe.id,
            dst = conv.dst.rust,
            src = conv.src.rust,
            lit = probe.arg_lit,
            func = probe.func,
        ));
    }
    let miri_src_path = work_dir.join("int_from_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let ret_of = |probe: &Probe| MirValue::Int {
        int_kind: conv_of(probe.func).dst.kind,
        bits: probe.expected_bits,
    };
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|probe| {
            mk_miri_case(
                probe.id,
                &miri_src_path,
                &format!("miri_{}", probe.id),
                Expectation::Pass,
                Some(ret_of(probe)),
            )
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for int_from probes");

    for probe in &probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&ret_of(probe)));
        let miri_leg = observed_to_leg(&miri_outcomes[probe.id]);
        // `tools/anneal-mir-eval` decodes `int_from` but does not evaluate it,
        // so the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_int_from_op_lag".into());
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
