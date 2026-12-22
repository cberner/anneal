// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Captures of the same crate for another build and for another target.
//!
//! Most of their bodies equal those of [`program_json`]. A fixture stores such
//! a body as its index there and the other bodies in full.

use anneal_mir_eval::{CaptureTarget, FaultKind};

use super::{
    faults_and_admission::{fault, replace},
    known_answers::{check_all, entered},
    parsing_and_cli::manifest,
    *,
};

/// A capture that is stored as its difference from [`program_json`].
pub struct Variant {
    /// Directory of the capture, as for [`X86_64_STD`].
    name: &'static str,
    file: &'static str,
    packed: &'static str,
    features: &'static [&'static str],
    json: OnceLock<Value>,
    program: OnceLock<Program>,
}

/// The crate without `std`, built with `--target-feature avx2`. Its backend is
/// chosen at compile time, so nothing asks a detector.
pub static NO_STD_AVX2: Variant = Variant {
    name: "x86_64-no-std-avx2",
    file: "xxh3_no_std_avx2_packed.json",
    packed: include_str!("../fixtures/xxh3_no_std_avx2_packed.json"),
    features: &[],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The functions that `--scalar` selects in
/// `tests/itree_diff/examples/xxh3.rs`, captured for aarch64.
pub static AARCH64: Variant = Variant {
    name: "aarch64-scalar",
    file: "xxh3_aarch64_packed.json",
    packed: include_str!("../fixtures/xxh3_aarch64_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

pub const ALL: [&Variant; 2] = [&NO_STD_AVX2, &AARCH64];

fn bodies(program: &Value) -> &[Value] {
    program["bodies"].as_array().unwrap()
}

/// Body `idx` of `from` with its callees numbered as in `identities`, unless
/// one of them is missing there.
fn renumbered(from: &[Value], idx: usize, identities: &[&Value]) -> Option<Value> {
    let mut body = from[idx].clone();
    for block in body["blocks"].as_array_mut().unwrap() {
        if let Some(callee) = block["terminator"].get_mut("callee") {
            let identity = &from[callee.as_u64().unwrap() as usize]["identity"];
            *callee = json!(identities.iter().position(|i| *i == identity)?);
        }
    }
    Some(body)
}

/// Replace each body of `program` that `base` also has by its index there.
fn difference(program: &Value, base: &Value) -> Value {
    let base = bodies(base);
    let identities: Vec<&Value> = bodies(program).iter().map(|b| &b["identity"]).collect();
    let stored = bodies(program).iter().map(|body| {
        let idx = base.iter().position(|b| b["identity"] == body["identity"]);
        match idx.filter(|idx| renumbered(base, *idx, &identities).as_ref() == Some(body)) {
            Some(idx) => json!(idx),
            None => body.clone(),
        }
    });
    let mut difference = program.clone();
    difference["bodies"] = stored.collect();
    difference
}

/// The program that [`difference`] stored.
fn restore(difference: &Value, base: &Value) -> Value {
    let base = bodies(base);
    let original = |stored: &Value| stored.as_u64().map(|idx| idx as usize);
    let identities: Vec<&Value> = (bodies(difference).iter())
        .map(|stored| &original(stored).map_or(stored, |idx| &base[idx])["identity"])
        .collect();
    let restored = bodies(difference).iter().map(|stored| match original(stored) {
        Some(idx) => renumbered(base, idx, &identities).expect("a captured callee"),
        None => stored.clone(),
    });
    let mut program = difference.clone();
    program["bodies"] = restored.collect();
    program
}

impl Variant {
    pub fn json(&self) -> &Value {
        self.json.get_or_init(|| {
            let difference = packed_json::unpack(&serde_json::from_str(self.packed).unwrap());
            restore(&difference, program_json())
        })
    }

    fn program(&self) -> &Program {
        self.program.get_or_init(|| parse(self.json()))
    }

    pub fn regenerate(&self, base: &Value) {
        let program = captured_program(self.name);
        let difference = difference(&program, base);
        assert_eq!(restore(&difference, base), program);
        write_fixture(self.file, &render_fixture(&difference, self.features));
    }
}

fn parse(program: &Value) -> Program {
    CaptureInput::from_json_str(&program.to_string()).unwrap().into_program()
}

#[test]
fn fixtures_are_the_packed_differences() {
    for variant in ALL {
        let difference = difference(variant.json(), program_json());
        let rendered = render_fixture(&difference, variant.features);
        assert!(rendered == variant.packed, "{} is stale", variant.file);
    }
}

/// The compiler configuration of a capture manifest reaches the program, and
/// both survive another round of writing and reading.
#[test]
fn manifests_configure_the_target_and_its_feature() {
    let (x86, arm) = (CaptureTarget::X86_64UnknownLinuxGnu, CaptureTarget::Aarch64UnknownLinuxGnu);
    for (variant, bodies, target, feature) in
        [(&NO_STD_AVX2, 52, x86, Some(X86Requirement::Avx2)), (&AARCH64, 32, arm, None)]
    {
        let program = variant.program();
        let got = (program.bodies.len(), program.target, program.target_feature);
        assert_eq!(got, (bodies, target, feature), "{}", variant.name);

        let input = CaptureInput::from_json_str(&manifest(variant.json()).to_string()).unwrap();
        assert_eq!(input.manifest().unwrap().configuration.target_feature, feature);
        assert!(input.manifest().unwrap().to_program() == *program);
        let again = serde_json::to_string(input.manifest().unwrap()).unwrap();
        assert!(CaptureInput::from_json_str(&again).unwrap() == input, "{}", variant.name);
        assert!(input.into_program() == *program, "{}", variant.name);
    }
    let std = program();
    assert_eq!((std.target, std.target_feature), (x86, None));
}

#[test]
fn inconsistent_manifests_do_not_load() {
    let error = |edit: fn(&mut Value)| {
        let mut manifest = manifest(NO_STD_AVX2.json());
        edit(&mut manifest);
        CaptureInput::from_json_str(&manifest.to_string()).unwrap_err()
    };
    let drop_feature = |part: &mut Value| {
        part.as_object_mut().unwrap().remove("target_feature").unwrap();
    };
    for (got, want) in [
        (error(|m| m["program"]["target_feature"] = json!("avx512f")), "target feature mismatch"),
        (error(|m| m["program"]["target_feature"] = Value::Null), "target feature mismatch"),
        (error(|m| m["configuration"]["target_feature"] = Value::Null), "target feature mismatch"),
        (error(|m| m["configuration"]["target_feature"] = json!("neon")), "unknown variant"),
        (error(|m| m["program"]["target"] = json!("aarch64-unknown-linux-gnu")), "target mismatch"),
    ] {
        assert!(got.contains(want), "{got}");
    }
    // Without the feature in both places this is a consistent manifest of
    // another program.
    let mut manifest = manifest(NO_STD_AVX2.json());
    drop_feature(&mut manifest["program"]);
    drop_feature(&mut manifest["configuration"]);
    CaptureInput::from_json_str(&manifest.to_string()).unwrap();
}

/// Lean has two targets, so there is no program for a third one to agree with.
#[test]
fn other_targets_load_but_do_not_run() {
    let mut manifest = manifest(program_json());
    manifest["configuration"]["target"] = json!("aarch64-apple-darwin");
    let program = CaptureInput::from_json_str(&manifest.to_string()).unwrap().into_program();
    assert_eq!(program.target, CaptureTarget::Other);
    let again = serde_json::to_value(&program).unwrap();
    assert_eq!(parse(&again).target, CaptureTarget::Other);
    let args = [Val::u64(1), Val::u64(7)];
    let fault = fault(run_in(&program, "mul128_and_xor", SCALAR, &args, vec![]));
    assert_eq!(fault.kind, FaultKind::Unsupported);
    assert!(fault.reason.contains("needs a CPU"), "{}", fault.reason);
}

/// The build chooses the AVX2 backend, whatever a detector would answer.
#[test]
fn the_avx2_build_hashes_with_avx2() {
    let program = NO_STD_AVX2.program();
    check_all(program, SCALAR);
    for detected in [SCALAR, BOTH] {
        for width in ["hash64", "hash128"] {
            let bodies = entered(program, &format!("{width}_with_seed"), detected, 1025);
            let entered = |suffix: &str| bodies.iter().any(|b| b.ends_with(suffix));
            assert!(entered(&format!("{width}_large_avx2")), "{bodies:?}");
            assert!(!entered("_generic") && !entered("_avx512"), "{bodies:?}");
        }
    }
}

/// `Trusted.MirSemantics.buildCoversX86`: only the recorded feature lets the
/// public hashes, which declare none, call an AVX2 body.
#[test]
fn the_build_feature_covers_its_backend() {
    let run = |feature: Value| {
        let mut json = NO_STD_AVX2.json().clone();
        json["target_feature"] = feature;
        let args = [slice(1, 4), Val::u64(0)];
        run_in(&parse(&json), "hash64_with_seed", BOTH, &args, vec![alloc(1, 0, SHARED, &[1; 4])])
    };
    returned(run(json!("avx2")));
    returned(run(json!("avx512f")));
    let fault = fault(run(Value::Null));
    assert_eq!(fault.kind, FaultKind::Unsupported);
    assert!(fault.reason.contains("target features"), "{}", fault.reason);
}

/// The captured functions for the two targets are the same, and so are their
/// results.
#[test]
fn the_aarch64_capture_runs() {
    let program = AARCH64.program();
    for (name, len) in [("hash64_large_generic", 1025), ("hash128_large_generic", 241)] {
        let input: Vec<u8> = (0..len).map(|i| (i * 7) as u8).collect();
        let args = [slice(1, input.len()), Val::u64(9)];
        let mem = vec![alloc(1, 0, SHARED, &input)];
        let (got, after) = returned(run_in(program, name, SCALAR, &args, mem.clone()));
        assert_eq!((got, after), returned(run(name, SCALAR, &args, mem)), "{name}");
    }
}

/// `Trusted.MirSemantics.targetMachineAdmittedV2`: an aarch64 program can
/// neither be built for or require an x86 feature nor use an x86 instruction or
/// detector.
#[test]
fn an_aarch64_program_has_no_x86_parts() {
    let relabel = |edit: &dyn Fn(&mut Value)| {
        let mut json = program_json().clone();
        json["target"] = json!("aarch64-unknown-linux-gnu");
        edit(&mut json);
        parse(&json)
    };
    let bytes = |len| vec![alloc(1, 0, SHARED, &vec![1; len])];
    let refused = |program: &Program, name: &str, args: &[Val], mem| {
        let fault = fault(run_in(program, name, BOTH, args, mem));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{name}");
        assert!(fault.reason.contains("needs a CPU"), "{name}: {}", fault.reason);
    };

    let plain = relabel(&|_| ());
    let product = run_in(&plain, "mul128_and_xor", BOTH, &[Val::u64(1), Val::u64(7)], vec![]);
    assert_eq!(returned(product).0, Val::u64(7));
    // The entry requires AVX2 but contains no x86 operation.
    refused(&plain, "load_bytes_avx2", &[thin(1)], bytes(32));
    // The detector is in the root. The backends are behind it.
    refused(&plain, "hash64_with_seed", &[slice(1, 4), Val::u64(0)], bytes(4));
    // An x86 build feature refuses even a body without x86 parts.
    let built = relabel(&|json| json["target_feature"] = json!("avx2"));
    refused(&built, "mul128_and_xor", &[Val::u64(1), Val::u64(7)], vec![]);

    // An x86 operation in a body that declares no feature, also when only a
    // callee has it.
    let undeclared = relabel(&|json| {
        for body in json["bodies"].as_array_mut().unwrap() {
            body.as_object_mut().unwrap().remove("target_feature");
        }
        let callee = json!(body_id("mix16"));
        let kernel = json!(body_id("hash64_large_avx2"));
        replace(&mut json["bodies"][body_id("hash64_17to128")], &callee, &kernel);
    });
    refused(&undeclared, "gen_secret_avx2", &[Val::u64(0)], vec![]);
    refused(&undeclared, "hash64_17to128", &[slice(1, 17), slice(1, 17), Val::u64(0)], bytes(17));
}
