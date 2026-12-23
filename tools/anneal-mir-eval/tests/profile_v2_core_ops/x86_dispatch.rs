// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 features, their detectors, and the calls that need one. The cases have
//! the names of those in `theory/Anneal/MirSymExec/V2/Canaries/X86.lean`,
//! which asks the same questions of `Trusted.MirSemantics.x86CallCovered`.

use anneal_mir_eval::{X86Feature, X86Features};

use super::*;

/// Every target that has a model.
pub const TARGETS: [&str; 20] = [
    "x86_64-unknown-linux-gnu",
    "aarch64-unknown-linux-gnu",
    "x86_64-unknown-linux-musl",
    "x86_64-pc-windows-msvc",
    "riscv64gc-unknown-linux-gnu",
    "x86_64-apple-darwin",
    "aarch64-linux-android",
    "aarch64-apple-darwin",
    "aarch64-pc-windows-msvc",
    "aarch64_be-unknown-linux-gnu",
    "aarch64-unknown-none-softfloat",
    "armv7-unknown-linux-gnueabihf",
    "s390x-unknown-linux-gnu",
    "powerpc-unknown-linux-gnu",
    "thumbv6m-none-eabi",
    "wasm32-unknown-unknown",
    "msp430-none-elf",
    "i686-unknown-linux-gnu",
    "x86_64-unknown-linux-gnux32",
    "aarch64-unknown-linux-gnu_ilp32",
];

/// A file of the trusted Lean sources.
fn lean(file: &str) -> String {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../trusted/lean/Trusted/");
    std::fs::read_to_string([dir, file].concat()).unwrap()
}

/// The names in a list or in the patterns of a Lean match arm.
fn words(list: &str) -> Vec<String> {
    let word = |word: &str| word.trim().trim_start_matches('.').to_owned();
    list.split(['|', ',']).map(word).filter(|word| !word.is_empty()).collect()
}

/// The table is that of `Trusted.MirAst.X86Feature`.
#[test]
fn table_is_the_one_in_lean() {
    let lean = lean("MirAst/X86.lean");
    let ctor = |feature: X86Feature| feature.name().replace(['.', '-'], "_");
    let ctors = lean.split_once("inductive X86Feature where\n").unwrap().1;
    let ctors = ctors.split_once("\n\n").unwrap().0;
    let ctors: Vec<_> = ctors.split(['|', ' ', '\n']).filter(|word| !word.is_empty()).collect();
    assert_eq!(ctors, X86Feature::all().map(ctor).collect::<Vec<_>>());

    let implied = lean.split_once("def X86Feature.implied : X86Feature → List X86Feature\n");
    let implied = implied.unwrap().1.split_once("\n\n").unwrap().0;
    let implied = implied.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut seen = 0;
    for (names, list) in implied.split(']').filter_map(|arm| arm.split_once("=> [")) {
        for name in words(names) {
            let feature = X86Feature::all().find(|f| ctor(*f) == name).unwrap();
            let mut want = words(list);
            let mut got: Vec<_> = feature.implied().iter().map(ctor).collect();
            want.sort();
            got.sort();
            assert_eq!(got, want, "{name}");
            seen += 1;
        }
    }
    assert_eq!(seen, ctors.len());
}

/// What every CPU of a target has is what `Trusted.MirSemantics.x86Baseline`
/// says.
#[test]
fn baselines_are_the_ones_in_lean() {
    let rules = lean("MirSemantics/X86Dispatch.lean");
    let table = rules.split_once("def x86Baseline : CaptureTarget → X86Requirement\n").unwrap().1;
    let table = table.split_once("\n\n").unwrap().0.replace('\n', " ");
    let rows: Vec<_> = table
        .split(']')
        .filter_map(|row| row.split_once("=> ["))
        .flat_map(|(targets, list)| words(targets).into_iter().map(move |t| (t, words(list))))
        .collect();
    assert_eq!(rows.len(), TARGETS.len());
    for triple in TARGETS {
        let target: CaptureTarget = serde_json::from_value(json!(triple)).unwrap();
        let ctor = |t: &str| format!("{target:?}").eq_ignore_ascii_case(t);
        let (_, row) = rows.iter().find(|(t, _)| ctor(t)).unwrap();
        let name = |feature: X86Feature| feature.name().replace('.', "_");
        let baseline: Vec<_> = target.x86_baseline().iter().map(name).collect();
        assert_eq!(&baseline, row, "{triple}");
    }
}

fn features(names: &[&str]) -> X86Features {
    names.iter().map(|name| X86Feature::named(name).unwrap()).collect()
}

/// Ask the detector for `feature` and continue in block `next` with the answer
/// in local 2.
fn ask(feature: &str, next: usize) -> Value {
    block(&[], core_call(json!({ "kind": "x86_detect", "feature": feature }), &[], 2, next))
}

/// Continue in block `yes` if `local` holds `true`, else in block `no`.
fn test(statements: &[Value], local: usize, no: usize, yes: usize) -> Value {
    let switch = json!({
        "kind": "switch_int", "operand": mv(local), "targets": [["0", no]], "otherwise": yes,
    });
    block(statements, switch)
}

/// Return what body 1 makes of the argument, or without a call the argument.
fn enter(next: usize) -> Value {
    let call = json!({
        "kind": "call", "callee": 1, "args": [cp(1)], "dst": 0, "target": next,
        "unwind": "continue",
    });
    block(&[], call)
}

fn skip(statements: &[Value], next: usize) -> Value {
    block(statements, json!({ "kind": "goto", "block": next }))
}

fn leave() -> Value {
    block(&[], json!({ "kind": "ret" }))
}

fn usage(operand: Value) -> Value {
    json!({ "kind": "use", "operand": operand, "with_retag": true })
}

fn set(local: usize, value: bool) -> Value {
    let lit = json!({ "kind": "scalar", "bits": u8::from(value).to_string() });
    assign(local, usage(json!({ "kind": "constant", "ty": Ty::Bool, "lit": lit })))
}

/// Run a dispatcher with these blocks on a machine that reports `reported`.
/// The function that it calls needs `needs` and returns 9. The dispatcher
/// returns its argument 5 if it does not call it.
fn run_on(reported: &[&str], needs: &[&str], blocks: Vec<Value>) -> Got {
    run_for(TARGETS[0], reported, needs, blocks)
}

fn run_for(target: &str, reported: &[&str], needs: &[&str], mut blocks: Vec<Value>) -> Got {
    blocks[0]["statements"].as_array_mut().unwrap().insert(0, assign(0, usage(cp(1))));
    // Profile v2 refuses a body with both a reference and a raw pointer.
    let is_raw = blocks.iter().any(|block| block.to_string().contains("address_of"));
    let pointer = if is_raw { raw(MUT, Ty::Bool) } else { reference(MUT, Ty::Bool) };
    let caller = body(1, &[U64, U64, Ty::Bool, Ty::Bool, Ty::Bool, pointer], &blocks);
    let nine = json!({ "kind": "constant", "ty": U64, "lit": { "kind": "scalar", "bits": "9" } });
    let mut fast =
        body(1, &[U64, U64], &[block(&[assign(0, usage(nine))], json!({"kind": "ret"}))]);
    fast["target_feature"] = json!(needs);
    let mut program = program_for(target, caller);
    fast["identity"] = json!("rust-path-v1::demo::fast");
    program["bodies"].as_array_mut().unwrap().push(fast);
    let program = CaptureInput::from_json_str(&program.to_string()).unwrap().into_program();
    let config = EvalConfig::for_program(&program, None).unwrap();
    let config = config.with_x86_features(features(reported));
    let caller = CallerMemory::default();
    match eval_body_with_caller_mem(&program, 0, &[Val::u64(5)], caller, 1_000, &config).outcome {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => Returned(ret),
        Outcome::Fault(fault) if fault.kind == FaultKind::Unsupported => {
            let of = |reason: &str| fault.reason.contains(reason);
            assert!(of("target features") || of("needs a CPU other than"), "{}", fault.reason);
            Unsupported
        }
        other => panic!("unexpected {other:?}"),
    }
}

/// The dispatcher is admitted, and it makes the call on a machine with the
/// needed features but not on one that lacks any of them.
#[track_caller]
fn accept(needs: &[&str], blocks: Vec<Value>) {
    assert_eq!(run_on(&[], needs, blocks.clone()), Returned(Val::u64(5)));
    let all: Vec<_> = X86Feature::all().map(X86Feature::name).collect();
    assert_eq!(run_on(&all, needs, blocks), Returned(Val::u64(9)));
}

/// The dispatcher is refused, whatever the machine answers.
#[track_caller]
fn refuse(needs: &[&str], blocks: Vec<Value>) {
    for reported in [&[][..], needs] {
        assert_eq!(run_on(reported, needs, blocks.clone()), Unsupported, "{reported:?}");
    }
}

fn guard(feature: &str) -> Vec<Value> {
    vec![ask(feature, 1), test(&[], 2, 3, 2), enter(4), skip(&[], 4), leave()]
}

/// Only the detectors for features that the callee needs count, although
/// `avx512f` implies `avx2`.
#[test]
fn wrong_feature() {
    accept(&["avx2"], guard("avx2"));
    refuse(&["avx2"], guard("avx512f"));
    refuse(&["avx512f"], guard("avx512bw"));
    refuse(&["ssse3"], guard("avx2"));
}

#[test]
fn a_report_covers_what_the_feature_implies() {
    accept(&["avx512bw"], guard("avx512bw"));
    accept(&["avx2", "avx512f", "avx512bw"], guard("avx512bw"));
    refuse(&["avx512bw"], guard("avx512f"));
    refuse(&["avx2"], guard("ssse3"));
    refuse(&["gfni"], guard("avx512bw"));
    refuse(&["avx2", "bmi1"], guard("avx2"));
    for feature in ["f16c", "vpclmulqdq", "vaes", "xop", "avx10.2", "widekl"] {
        refuse(&[feature], guard(feature));
    }
    refuse(&["kl"], guard("widekl"));
    let rest = |first| {
        [ask(first, 1), test(&[], 2, 5, 2), ask("f16c", 3), test(&[], 2, 5, 4), enter(5), leave()]
    };
    accept(&["f16c"], rest("avx").into());
    refuse(&["f16c"], rest("sse3").into());
}

/// A function that needs what every CPU of the target has can be called without
/// a detector. A program for a target of another architecture has no function
/// that needs an x86 feature, and it cannot ask for one.
#[test]
fn each_target_has_its_own_features() {
    let direct = || vec![enter(1), leave()];
    for target in TARGETS {
        let calls =
            |feature: &&str| run_for(target, &[], &[feature], direct()) == Returned(Val::u64(9));
        let asks = run_for(target, &[], &[], vec![ask("avx2", 1), leave()]) != Unsupported;
        let features = ["sse2", "sse3", "cmpxchg16b", "sse4.1", "sse4.2", "avx2"];
        let had: Vec<_> = features.into_iter().filter(calls).collect();
        let (expected, x86): (&[&str], bool) = match target {
            "x86_64-pc-windows-msvc" => (&features[..3], true),
            "x86_64-apple-darwin" => (&features[..4], true),
            _ if target.starts_with("x86_64") || target.starts_with("i686") => {
                (&features[..1], true)
            }
            _ => (&[], false),
        };
        assert_eq!((&had[..], asks), (expected, x86), "{target}");
        assert_eq!(run_for(target, &[], &[], direct()), Returned(Val::u64(9)), "{target}");
    }
}

#[test]
fn conjunction() {
    let both = |missing| {
        vec![
            ask("avx2", 1),
            test(&[], 2, missing, 2),
            ask("bmi1", 3),
            test(&[], 2, 5, 4),
            enter(5),
            leave(),
        ]
    };
    accept(&["avx2", "bmi1"], both(5));
    refuse(&["avx2", "bmi1"], both(4));
}

#[test]
fn let_bound() {
    let remembered = |other| {
        vec![
            ask("avx2", 1),
            test(&[], 2, 4, 2),
            ask("bmi1", 3),
            test(&[], 2, 4, 5),
            skip(&[set(4, other)], 6),
            skip(&[set(4, true)], 6),
            test(&[], 4, 8, 7),
            enter(8),
            leave(),
        ]
    };
    accept(&["avx2", "bmi1"], remembered(false));
    refuse(&["avx2", "bmi1"], remembered(true));
}

/// Without the feature, the dispatcher goes to a block that does not exist. The
/// search does not skip that, so it does not vouch for the call.
#[test]
fn missing_block() {
    let to = |other| vec![ask("avx2", 1), test(&[], 2, other, 2), enter(3), leave()];
    assert_eq!(run_on(&["avx2"], &["avx2"], to(3)), Returned(Val::u64(9)));
    assert_eq!(run_on(&["avx2"], &["avx2"], to(9)), Unsupported);
}

#[test]
fn bypass() {
    refuse(&["avx2"], vec![enter(1), leave()]);
    // The detector unwinds to the call.
    let mut unwinding = guard("avx2");
    unwinding[0]["terminator"]["unwind"] = json!({ "kind": "cleanup", "block": 2 });
    refuse(&["avx2"], unwinding);
    // An assertion does.
    let assertion = json!({
        "kind": "assert", "cond": cp(3), "expected": true, "msg": { "kind": "bounds_check" },
        "target": 1, "unwind": { "kind": "cleanup", "block": 3 },
    });
    let later = |first| vec![first, ask("avx2", 2), test(&[], 2, 4, 3), enter(4), leave()];
    refuse(&["avx2"], later(block(&[set(3, true)], assertion)));
    // One arm of a switch leads to it.
    let arms = json!({
        "kind": "switch_int", "operand": cp(1), "targets": [["0", 3], ["1", 4]], "otherwise": 1,
    });
    refuse(&["avx2"], later(block(&[], arms)));
    // Nothing enters the last block.
    accept(&["avx2"], [guard("avx2"), vec![skip(&[], 2)]].concat());
}

#[test]
fn changed_flag() {
    let with =
        |statements: &[Value]| vec![ask("avx2", 1), test(statements, 2, 3, 2), enter(3), leave()];
    accept(&["avx2"], with(&[set(3, true)]));
    refuse(&["avx2"], with(&[set(2, true)]));
    for kind in ["ref", "address_of"] {
        let borrow = json!({ "kind": kind, "mutability": "mut", "place": { "local": 2 } });
        let borrow = assign(5, borrow);
        let lit = json!({ "kind": "scalar", "bits": "1" });
        let yes = json!({ "kind": "constant", "ty": Ty::Bool, "lit": lit });
        let place = json!({ "local": 5, "projection": [{ "kind": "deref" }] });
        let write = json!({ "kind": "assign_place", "place": place, "value": usage(yes) });
        refuse(&["avx2"], with(&[borrow.clone(), write]));
        accept(&["avx2"], with(&[borrow]));
    }
    let twice = vec![ask("avx2", 1), ask("bmi1", 2), test(&[], 2, 4, 3), enter(4), leave()];
    refuse(&["avx2"], twice);
}

#[test]
fn merge() {
    let merged = |first, second| {
        let argument = json!({
            "kind": "switch_int", "operand": cp(1), "targets": [["5", 1]], "otherwise": 2,
        });
        vec![
            block(&[], argument),
            skip(&[set(2, first)], 3),
            skip(&[set(2, second)], 3),
            test(&[], 2, 5, 4),
            enter(5),
            leave(),
        ]
    };
    assert_eq!(run_on(&[], &["avx2"], merged(false, false)), Returned(Val::u64(5)));
    refuse(&["avx2"], merged(false, true));
    refuse(&["avx2"], merged(true, false));
}
