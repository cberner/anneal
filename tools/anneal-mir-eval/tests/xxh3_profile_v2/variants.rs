// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Captures of the same crate for another build.
//!
//! Most of their bodies equal those of [`program_json`]. A fixture stores such
//! a body as its index there and the other bodies in full.

use anneal_mir_eval::FaultKind;

use super::{
    faults_and_admission::fault,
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

pub const ALL: [&Variant; 1] = [&NO_STD_AVX2];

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
fn manifests_configure_the_target_feature() {
    assert_eq!(program().target_feature, None);
    let (variant, bodies, feature) = (&NO_STD_AVX2, 52, Some(X86Requirement::Avx2));
    let program = variant.program();
    let got = (program.bodies.len(), program.target_feature);
    assert_eq!(got, (bodies, feature), "{}", variant.name);

    let input = CaptureInput::from_json_str(&manifest(variant.json()).to_string()).unwrap();
    assert_eq!(input.manifest().unwrap().configuration.target_feature, feature);
    assert!(input.manifest().unwrap().to_program() == *program);
    let again = serde_json::to_string(input.manifest().unwrap()).unwrap();
    assert!(CaptureInput::from_json_str(&again).unwrap() == input, "{}", variant.name);
    assert!(input.into_program() == *program, "{}", variant.name);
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
