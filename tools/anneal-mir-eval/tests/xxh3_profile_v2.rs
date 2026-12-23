// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The captured XXH3 crate in multi-frame Profile v2.
//!
//! `fixtures/xxh3_profile_v2_packed.json` holds the program of a capture of
//! all 52 bodies of <https://github.com/cberner/xxh3> at commit
//! `9a1ebc79489fdd846c5bf73cee808c26bb9219ed`, for x86_64 Linux with the `std`
//! feature. `packed_json` restores the JSON value of the program without loss.
//! The one addition is `pointer_width_bits`, copied from the configuration in
//! the capture manifest. The fixtures of `variants` hold captures for another
//! build and other targets in the same way. To recreate the fixtures, capture
//! the crate as `tests/itree_diff/examples/xxh3.rs` does, write the output of
//! each capture to the directory that [`X86_64_STD`] or `variants` names for
//! it, set `XXH3_CAPTURES` to the absolute path of their parent, and run the
//! ignored test `regenerate_the_packed_fixtures`.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, env, fmt::Write as _, fs, path::PathBuf, sync::OnceLock};

use anneal_mir_eval::{
    AllocByte, Allocation, CallerMemory, CaptureInput, EvalConfig, IntWidth, Mutability, Outcome,
    PanicStrategy, Program, PtrVal, ScalarVal, TerminalOut, Val, X86Feature,
    eval_body_with_caller_mem,
};
use serde_json::{Value, json};

#[path = "xxh3_profile_v2/blocks.rs"]
mod blocks;
#[path = "xxh3_profile_v2/faults_and_admission.rs"]
mod faults_and_admission;
#[path = "xxh3_profile_v2/helper_bodies.rs"]
mod helper_bodies;
#[path = "xxh3_profile_v2/ilp32.rs"]
mod ilp32;
#[path = "xxh3_profile_v2/known_answers.rs"]
mod known_answers;
#[path = "xxh3_profile_v2/narrow_x86.rs"]
mod narrow_x86;
#[path = "xxh3_profile_v2/neon_targets.rs"]
mod neon_targets;
#[path = "xxh3_profile_v2/packed_json.rs"]
mod packed_json;
#[path = "xxh3_profile_v2/parsing_and_cli.rs"]
mod parsing_and_cli;
#[path = "xxh3_profile_v2/targets.rs"]
mod targets;
#[path = "xxh3_profile_v2/variants.rs"]
mod variants;

const PACKED: &str = include_str!("fixtures/xxh3_profile_v2_packed.json");
/// Directory of the capture that [`PACKED`] holds.
const X86_64_STD: &str = "x86_64-std";
const SHARED: Mutability = Mutability::Shared;
const MUT: Mutability = Mutability::Mut;

/// The answers that the detectors of the modeled machine give, as
/// `(avx2, avx512f)`.
type Detected = (bool, bool);
const SCALAR: Detected = (false, false);
const AVX2: Detected = (true, false);
const AVX512: Detected = (false, true);
const BOTH: Detected = (true, true);

/// The captured program as the JSON value that the fixture packs.
fn program_json() -> &'static Value {
    static JSON: OnceLock<Value> = OnceLock::new();
    JSON.get_or_init(|| packed_json::unpack(&serde_json::from_str(PACKED).unwrap()))
}

fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| {
        CaptureInput::from_json_str(&program_json().to_string()).unwrap().into_program()
    })
}

/// The features that the detectors of the modeled machine report.
fn features((avx2, avx512f): Detected) -> impl Iterator<Item = X86Feature> {
    let reported = [("avx2", avx2), ("avx512f", avx512f)].into_iter().filter(|(_, yes)| *yes);
    reported.map(|(name, _)| X86Feature::named(name).unwrap())
}

/// The machine of the program's target, with the given detectors.
fn config(program: &Program, detected: Detected) -> EvalConfig {
    let mut config = EvalConfig::for_program(program, None)
        .unwrap()
        .with_x86_features(features(detected).collect());
    config.record_events = false;
    config
}

fn body_id_in(program: &Program, name: &str) -> usize {
    let identity = format!("rust-path-v1::xxh3::{name}");
    program.bodies.iter().position(|b| b.identity == identity).expect(name)
}

fn body_id(name: &str) -> usize {
    body_id_in(program(), name)
}

fn init(bytes: &[u8]) -> Vec<AllocByte> {
    bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect()
}

fn alloc(alloc_id: u64, align_log2: u32, mutability: Mutability, bytes: &[u8]) -> Allocation {
    Allocation { alloc_id, align_log2, mutability, bytes: init(bytes), live: true }
}

fn thin(alloc_id: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize })
}

fn slice(alloc_id: u64, len: usize) -> Val {
    let ptr = PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize };
    Val::SlicePtr { ptr, len: len as u64 }
}

fn usize_val(value: usize) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::Isize, false, value as u128))
}

fn u64s(values: &[u64]) -> Vec<u8> {
    values.iter().flat_map(|v| v.to_le_bytes()).collect()
}

/// Lanes of an `__m256i` or `__m512i`.
fn vector(lanes: &[u64]) -> Val {
    let lane = |&bits| Val::Scalar(ScalarVal::new(IntWidth::I64, true, u128::from(bits)));
    Val::Array(lanes.iter().map(lane).collect())
}

fn run_in(
    program: &Program,
    name: &str,
    detected: Detected,
    args: &[Val],
    allocations: Vec<Allocation>,
) -> Outcome {
    let config = config(program, detected);
    let mem = CallerMemory { allocations };
    let id = body_id_in(program, name);
    eval_body_with_caller_mem(program, id, args, mem, 200_000, &config).outcome
}

fn run(name: &str, detected: Detected, args: &[Val], allocations: Vec<Allocation>) -> Outcome {
    run_in(program(), name, detected, args, allocations)
}

#[track_caller]
fn returned(outcome: Outcome) -> (Val, Vec<Allocation>) {
    match outcome {
        Outcome::Returned(TerminalOut::Returned { ret, caller_mem }) => {
            (ret, caller_mem.allocations)
        }
        other => panic!("expected a return, got {other:?}"),
    }
}

/// Fixture text with one table entry and one body per line. `change` says how
/// the captured source differs from the commit, if it does.
fn render_fixture(program: &Value, features: &[&str], change: Option<&str>) -> String {
    let packed = packed_json::pack(program);
    let target = program.get("target").and_then(Value::as_str);
    let mut about = json!({
        "source": "https://github.com/cberner/xxh3",
        "commit": "9a1ebc79489fdd846c5bf73cee808c26bb9219ed",
        "license": "MIT OR Apache-2.0",
        "features": features,
        "target": target.unwrap_or("x86_64-unknown-linux-gnu"),
    });
    if let Some(change) = change {
        about["change"] = json!(change);
    }
    let mut out = format!("{{\"about\":{about},\n");
    let lines =
        |items: &[Value]| items.iter().map(Value::to_string).collect::<Vec<_>>().join(",\n");
    for table in ["shapes", "shared"] {
        let entries = lines(packed[table].as_array().unwrap());
        write!(out, "\"{table}\":[\n{entries}\n],\n").unwrap();
    }
    let value = packed["value"].as_array().unwrap();
    let fields: Vec<String> = value
        .iter()
        .map(|field| match field.as_array() {
            Some(items) if items.len() > 2 => format!("[\n{}\n]", lines(items)),
            _ => field.to_string(),
        })
        .collect();
    writeln!(out, "\"value\":[{}]}}", fields.join(",")).unwrap();
    out
}

/// The program in the output directory `name` of a capture.
fn captured_program(name: &str) -> Value {
    let root = env::var_os("XXH3_CAPTURES").expect("directory of the captures");
    let path = PathBuf::from(root).join(name).join("capture.json");
    let capture: Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    let mut program = capture["program"].clone();
    // A standalone program states the width and the target that a manifest
    // configures. The default target stays implicit.
    let configuration = &capture["configuration"];
    program["pointer_width_bits"] = configuration["pointer_bits"].clone();
    if configuration["target"] != "x86_64-unknown-linux-gnu" {
        program["target"] = configuration["target"].clone();
    }
    program
}

fn write_fixture(file: &str, text: &str) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    fs::write(dir.join(file), text).unwrap();
}

#[test]
#[ignore = "needs captures of the xxh3 crate in XXH3_CAPTURES"]
fn regenerate_the_packed_fixtures() {
    let program = captured_program(X86_64_STD);
    let fixture = render_fixture(&program, &["std"], None);
    assert_eq!(packed_json::unpack(&serde_json::from_str(&fixture).unwrap()), program);
    write_fixture("xxh3_profile_v2_packed.json", &fixture);
    for variant in variants::ALL {
        variant.regenerate();
    }
}
