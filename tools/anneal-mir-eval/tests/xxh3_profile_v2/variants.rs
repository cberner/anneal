// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Captures of the same crate for another build and for other targets.
//!
//! Most of their bodies equal those of [`program_json`] or of another variant.
//! A fixture stores such a body as its index there and the other bodies in
//! full.

use anneal_mir_eval::{CaptureTarget, FaultKind};

use super::{
    faults_and_admission::{fault, replace},
    known_answers::{check_all, check_big_endian_neon, check_unaligned, entered},
    parsing_and_cli::manifest,
    *,
};

/// A capture that is stored as its difference from another one.
pub struct Variant {
    /// Directory of the capture, as for [`X86_64_STD`].
    name: &'static str,
    /// The other capture, or `None` for [`program_json`].
    base: Option<&'static Variant>,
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
    base: None,
    file: "xxh3_no_std_avx2_packed.json",
    packed: include_str!("../fixtures/xxh3_no_std_avx2_packed.json"),
    features: &[],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for aarch64. Its public hashes use NEON for long inputs.
pub static AARCH64: Variant = Variant {
    name: "aarch64-std",
    base: None,
    file: "xxh3_aarch64_packed.json",
    packed: include_str!("../fixtures/xxh3_aarch64_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for riscv64, for which it has no vector code.
pub static RISCV64: Variant = Variant {
    name: "riscv64gc-std",
    base: None,
    file: "xxh3_riscv64gc_packed.json",
    packed: include_str!("../fixtures/xxh3_riscv64gc_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for aarch64_be. It has only the generic functions.
pub static AARCH64_BE: Variant = Variant {
    name: "aarch64_be-std",
    base: None,
    file: "xxh3_aarch64_be_packed.json",
    packed: include_str!("../fixtures/xxh3_aarch64_be_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// A regression fixture for aarch64_be: the crate without the condition that
/// commit `9d6fffb0a29132c74ea6aa1eac93ac804db8a118` added to exclude its NEON
/// functions there. Capture `src` with every
/// `all(target_arch = "aarch64", target_endian = "little")` in `xxh3.rs`
/// replaced by `target_arch = "aarch64"`, which changes eleven lines.
pub static AARCH64_BE_NEON: Variant = Variant {
    name: "aarch64_be-std-neon",
    base: None,
    file: "xxh3_aarch64_be_neon_packed.json",
    packed: include_str!("../fixtures/xxh3_aarch64_be_neon_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The crate without `std` for aarch64-unknown-none-softfloat, which excludes
/// NEON. It has the generic functions and the public ones. The two NEON
/// functions that the public ones name are stubs.
pub static AARCH64_SOFTFLOAT: Variant = Variant {
    name: "aarch64-softfloat-no-std",
    base: None,
    file: "xxh3_aarch64_softfloat_packed.json",
    packed: include_str!("../fixtures/xxh3_aarch64_softfloat_packed.json"),
    features: &[],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for armv7, which has 32-bit pointers. The crate has no
/// vector code there and asks no detector. The capture without `std` is the
/// same.
pub static ARMV7: Variant = Variant {
    name: "armv7-std",
    base: None,
    file: "xxh3_armv7_packed.json",
    packed: include_str!("../fixtures/xxh3_armv7_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for powerpc, which is big-endian and has 32-bit pointers.
/// The capture without `std` is the same.
pub static POWERPC: Variant = Variant {
    name: "powerpc-std",
    base: None,
    file: "xxh3_powerpc_packed.json",
    packed: include_str!("../fixtures/xxh3_powerpc_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The crate without `std` for msp430, which has 16-bit pointers. Its functions
/// are those for armv7 with other layouts of iterators. It is captured with
/// `--panic unwind`, so that fewer bodies differ from those of the other
/// captures.
pub static MSP430: Variant = Variant {
    name: "msp430-no-std",
    base: None,
    file: "xxh3_msp430_packed.json",
    packed: include_str!("../fixtures/xxh3_msp430_packed.json"),
    features: &[],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for i686, with 32-bit pointers and the x86 backends.
pub static I686: Variant = Variant {
    name: "i686-std",
    base: None,
    file: "xxh3_i686_packed.json",
    packed: include_str!("../fixtures/xxh3_i686_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for x32, which differs from [`I686`] only where the
/// alignment of `u64` shows.
pub static X32: Variant = Variant {
    name: "x32-std",
    base: Some(&I686),
    file: "xxh3_x32_packed.json",
    packed: include_str!("../fixtures/xxh3_x32_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

/// The whole crate for aarch64 with 32-bit pointers.
pub static ILP32: Variant = Variant {
    name: "ilp32-std",
    base: Some(&AARCH64),
    file: "xxh3_ilp32_packed.json",
    packed: include_str!("../fixtures/xxh3_ilp32_packed.json"),
    features: &["std"],
    json: OnceLock::new(),
    program: OnceLock::new(),
};

pub const ALL: [&Variant; 12] = [
    &NO_STD_AVX2,
    &AARCH64,
    &RISCV64,
    &AARCH64_BE,
    &AARCH64_BE_NEON,
    &AARCH64_SOFTFLOAT,
    &ARMV7,
    &POWERPC,
    &MSP430,
    &I686,
    &X32,
    &ILP32,
];

/// The aarch64 capture, with the NEON bodies.
pub fn aarch64() -> &'static Program {
    AARCH64.program()
}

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
            restore(&difference, self.base())
        })
    }

    fn base(&self) -> &'static Value {
        self.base.map_or_else(program_json, Variant::json)
    }

    pub fn program(&self) -> &Program {
        self.program.get_or_init(|| parse(self.json()))
    }

    /// How the captured source differs from the commit, if it does.
    fn change(&self) -> Option<&'static str> {
        (self.name == AARCH64_BE_NEON.name).then_some("NEON is not limited to little-endian")
    }

    pub fn regenerate(&self) {
        let program = captured_program(self.name);
        let base = captured_program(self.base.map_or(X86_64_STD, |base| base.name));
        let difference = difference(&program, &base);
        assert_eq!(restore(&difference, &base), program);
        write_fixture(self.file, &render_fixture(&difference, self.features, self.change()));
    }
}

fn parse(program: &Value) -> Program {
    CaptureInput::from_json_str(&program.to_string()).unwrap().into_program()
}

#[test]
fn fixtures_are_the_packed_differences() {
    for variant in ALL {
        let difference = difference(variant.json(), variant.base());
        let rendered = render_fixture(&difference, variant.features, variant.change());
        assert!(rendered == variant.packed, "{} is stale", variant.file);
    }
}

/// The compiler configuration of a capture manifest reaches the program, and
/// both survive another round of writing and reading.
#[test]
fn manifests_configure_the_target_and_its_feature() {
    let (x86, arm) = (CaptureTarget::X86_64UnknownLinuxGnu, CaptureTarget::Aarch64UnknownLinuxGnu);
    let riscv = CaptureTarget::Riscv64gcUnknownLinuxGnu;
    let arm_be = CaptureTarget::Aarch64BeUnknownLinuxGnu;
    let arm_soft = CaptureTarget::Aarch64UnknownNoneSoftfloat;
    let armv7 = CaptureTarget::Armv7UnknownLinuxGnueabihf;
    let powerpc = CaptureTarget::PowerpcUnknownLinuxGnu;
    let msp430 = CaptureTarget::Msp430NoneElf;
    for (variant, bodies, target, feature) in [
        (&NO_STD_AVX2, 52, x86, X86Feature::named("avx2")),
        (&AARCH64, 41, arm, None),
        (&RISCV64, 34, riscv, None),
        (&AARCH64_BE, 34, arm_be, None),
        (&AARCH64_BE_NEON, 41, arm_be, None),
        (&AARCH64_SOFTFLOAT, 36, arm_soft, None),
        (&ARMV7, 34, armv7, None),
        (&POWERPC, 34, powerpc, None),
        (&MSP430, 34, msp430, None),
        (&I686, 52, CaptureTarget::I686UnknownLinuxGnu, None),
        (&X32, 52, CaptureTarget::X86_64UnknownLinuxGnux32, None),
        (&ILP32, 41, CaptureTarget::Aarch64UnknownLinuxGnuIlp32, None),
    ] {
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
        (error(|m| m["configuration"]["target_feature"] = json!("neon")), "unknown x86 feature"),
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

/// Lean does not have this target, so there is no program to agree with.
#[test]
fn other_targets_load_but_do_not_run() {
    let mut manifest = manifest(program_json());
    manifest["configuration"]["target"] = json!("aarch64-apple-ios");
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

/// The answers of the x86 detectors do not matter to this program.
#[test]
fn the_aarch64_capture_hashes_with_neon() {
    check_all(aarch64(), SCALAR);
    for width in ["hash64", "hash128"] {
        let bodies = entered(aarch64(), &format!("{width}_with_seed"), BOTH, 1025);
        for kernel in [&format!("{width}_large"), "accumulate_stripe", "scramble_accumulators"] {
            let entered = |isa| bodies.contains(&format!("rust-path-v1::xxh3::{kernel}_{isa}"));
            assert!(entered("neon") && !entered("generic"), "{kernel}: {bodies:?}");
        }
    }
}

/// The public hashes ask no detector and call only the generic functions.
#[test]
fn the_riscv64_capture_hashes_without_vectors() {
    let program = RISCV64.program();
    check_all(program, SCALAR);
    for width in ["hash64", "hash128"] {
        let bodies = entered(program, &format!("{width}_with_seed"), BOTH, 1025);
        for kernel in [&format!("{width}_large"), "accumulate_stripe", "scramble_accumulators"] {
            assert!(bodies.contains(&format!("rust-path-v1::xxh3::{kernel}_generic")), "{kernel}");
        }
        assert!(!bodies.iter().any(|b| b.contains("neon") || b.contains("avx")), "{bodies:?}");
    }
}

/// `Trusted.MirSemantics.targetMachineAdmittedV2`: a riscv64 CPU has neither
/// AVX2 nor NEON.
#[test]
fn no_riscv64_program_uses_another_cpu() {
    let mem = || vec![alloc(1, 0, SHARED, &[1; 241])];
    for (program, name) in [
        (program_json(), "hash64_with_seed"),
        (program_json(), "hash64_large_avx2"),
        (AARCH64.json(), "hash64_with_seed"),
        (AARCH64.json(), "hash64_large_neon"),
    ] {
        let mut json = program.clone();
        json["target"] = json!("riscv64gc-unknown-linux-gnu");
        let args = [slice(1, 241), Val::u64(0)];
        let fault = fault(run_in(&parse(&json), name, BOTH, &args, mem()));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{name}");
        assert!(fault.reason.contains("needs a CPU"), "{name}: {}", fault.reason);
    }
    // Nor does a build for the target record an x86 feature.
    let mut json = RISCV64.json().clone();
    json["target_feature"] = json!("avx2");
    let args = [slice(1, 241), Val::u64(0)];
    let fault = fault(run_in(&parse(&json), "hash64_with_seed", BOTH, &args, mem()));
    assert!(fault.reason.contains("needs a CPU"), "{}", fault.reason);
}

/// On a big-endian target the crate has no NEON function to select, so long
/// inputs have the digest of the reference there too.
#[test]
fn the_big_endian_capture_hashes_without_neon() {
    let program = AARCH64_BE.program();
    let text = AARCH64_BE.json().to_string();
    assert!(!text.contains("neon") && AARCH64.json().to_string().contains("neon"));
    check_all(program, SCALAR);
    for width in ["hash64", "hash128"] {
        for (len, long) in [(240, false), (241, true), (1025, true)] {
            let bodies = entered(program, &format!("{width}_with_seed"), SCALAR, len);
            let generic = format!("rust-path-v1::xxh3::{width}_large_generic");
            assert_eq!(bodies.contains(&generic), long, "{width} of {len} bytes: {bodies:?}");
        }
    }
}

/// The NEON functions load input and secret bytes in the byte order of the
/// machine. With them, inputs of more than 240 bytes have other digests on
/// big-endian aarch64, the same ones that the crate had before the fix.
#[test]
fn neon_changes_long_digests_on_big_endian() {
    let program = AARCH64_BE_NEON.program();
    check_big_endian_neon(program);
    for width in ["hash64", "hash128"] {
        for (len, long) in [(240, false), (241, true)] {
            let bodies = entered(program, &format!("{width}_with_seed"), SCALAR, len);
            let neon = format!("rust-path-v1::xxh3::{width}_large_neon");
            assert_eq!(bodies.contains(&neon), long, "{width} of {len} bytes: {bodies:?}");
        }
    }
}

/// Without NEON in the build, the literal of `cfg!(target_feature = "neon")`
/// sends long inputs to the generic functions. A run that called a NEON stub
/// would have no result.
#[test]
fn the_softfloat_capture_does_not_call_its_neon_stubs() {
    let program = AARCH64_SOFTFLOAT.program();
    let stubs: BTreeSet<&str> =
        program.bodies.iter().filter(|b| b.is_external).map(|b| b.identity.as_str()).collect();
    let neon =
        ["hash64_large_neon", "hash128_large_neon"].map(|f| format!("rust-path-v1::xxh3::{f}"));
    assert_eq!(stubs, neon.iter().map(String::as_str).collect());
    check_all(program, SCALAR);
    for width in ["hash64", "hash128"] {
        for (len, long) in [(240, false), (241, true), (1025, true)] {
            let bodies = entered(program, &format!("{width}_with_seed"), SCALAR, len);
            let generic = format!("rust-path-v1::xxh3::{width}_large_generic");
            assert_eq!(bodies.contains(&generic), long, "{width} of {len} bytes: {bodies:?}");
        }
    }

    let mut json = AARCH64_SOFTFLOAT.json().clone();
    let stub = json!(body_id_in(program, "hash64_large_neon"));
    let body = &mut json["bodies"][body_id_in(program, "hash64_with_seed")];
    let blocks = body["blocks"].as_array_mut().unwrap();
    let call = blocks.iter().position(|b| b["terminator"]["callee"] == stub).unwrap();
    let guards: Vec<&mut Value> =
        (blocks.iter_mut()).filter(|b| b["terminator"]["otherwise"] == json!(call)).collect();
    let [guard] = guards.try_into().unwrap();
    let last = guard["statements"].as_array_mut().unwrap().last_mut().unwrap();
    replace(last, &json!("0"), &json!("1"));
    let program = parse(&json);
    let hash = |len: usize| {
        let mem = vec![alloc(1, 0, SHARED, &vec![1; len])];
        run_in(&program, "hash64_with_seed", SCALAR, &[slice(1, len), Val::u64(0)], mem)
    };
    returned(hash(240));
    let fault = fault(hash(241));
    assert_eq!(fault.kind, FaultKind::Unsupported, "{}", fault.reason);
}

/// The public hashes hold a detector call that the literal of
/// `cfg!(target_feature = "neon")` skips. A run that gets there has no result.
#[test]
fn the_neon_detector_is_dead_code() {
    let mut json = AARCH64.json().clone();
    let body = &mut json["bodies"][body_id_in(aarch64(), "hash64_with_seed")];
    let detect = json!({ "kind": "neon_detect" });
    let id = |block: usize| json!(block);
    let blocks = body["blocks"].as_array_mut().unwrap();
    let detector = blocks.iter().position(|b| b["terminator"]["op"] == detect).unwrap();
    let guards: Vec<&mut Value> = (blocks.iter_mut())
        .filter(|b| b["terminator"]["targets"] == json!([["0", id(detector)]]))
        .collect();
    let [guard] = guards.try_into().unwrap();
    let last = guard["statements"].as_array_mut().unwrap().last_mut().unwrap();
    replace(last, &json!("1"), &json!("0"));
    let program = parse(&json);
    let hash = |len: usize| {
        let mem = vec![alloc(1, 0, SHARED, &vec![1; len])];
        run_in(&program, "hash64_with_seed", BOTH, &[slice(1, len), Val::u64(0)], mem)
    };
    // Short inputs do not ask for a backend.
    returned(hash(240));
    let fault = fault(hash(241));
    assert_eq!(fault.kind, FaultKind::Unsupported);
    assert!(fault.reason.contains("NEON detector"), "{}", fault.reason);
}

/// `Trusted.MirSemantics.neonArrayAccessV2`: references and raw pointers mix
/// only in the exact load and store bodies.
#[test]
fn other_neon_bodies_with_references_are_unsupported() {
    let run = |name: &str, args: &[Val], edit: &dyn Fn(&mut Value)| {
        let mut json = AARCH64.json().clone();
        edit(&mut json["bodies"][body_id_in(aarch64(), name)]);
        run_in(&parse(&json), name, SCALAR, args, vec![alloc(1, 3, MUT, &[1; 16])])
    };
    let lanes = Val::Array(vec![Val::u64(5), Val::u64(6)]);
    for (name, args) in [
        ("load_bytes_neon", vec![thin(1)]),
        ("load_u64s_neon", vec![thin(1)]),
        ("store_u64s_neon", vec![thin(1), lanes]),
    ] {
        returned(run(name, &args, &|_| ()));
        for block in 0..3 {
            let outcome = run(name, &args, &|body| {
                let statements = &mut body["blocks"][block]["statements"];
                statements.as_array_mut().unwrap().push(json!({ "kind": "nop" }));
            });
            let fault = fault(outcome);
            assert_eq!(fault.kind, FaultKind::Unsupported, "{name} {block}: {}", fault.reason);
        }
    }
}

/// `Trusted.MirSemantics.targetMachineAdmittedV2`: an x86-64 program has no
/// NEON operation, also when a run would not reach it.
#[test]
fn an_x86_64_program_has_no_neon_parts() {
    let mut json = AARCH64.json().clone();
    json["target"] = json!("x86_64-unknown-linux-gnu");
    let program = parse(&json);
    let mem = |len| vec![alloc(1, 0, SHARED, &vec![1; len])];
    for (name, args, len) in [
        ("load_bytes_neon", vec![thin(1)], 16),
        ("hash64_with_seed", vec![slice(1, 4), Val::u64(0)], 4),
    ] {
        let fault = fault(run_in(&program, name, SCALAR, &args, mem(len)));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{name}");
        assert!(fault.reason.contains("needs a CPU"), "{name}: {}", fault.reason);
    }
    let args = [slice(1, 241), Val::u64(0)];
    returned(run_in(&program, "hash64_large_generic", SCALAR, &args, mem(241)));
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

/// No body of the armv7 capture asks for a CPU feature, so the answers of the
/// detectors do not matter.
#[test]
fn the_armv7_capture_hashes_with_the_generic_functions() {
    let program = ARMV7.program();
    check_all(program, SCALAR);
    for width in ["hash64", "hash128"] {
        let bodies = entered(program, &format!("{width}_with_seed"), BOTH, 1025);
        for kernel in [&format!("{width}_large"), "accumulate_stripe", "scramble_accumulators"] {
            let generic = format!("rust-path-v1::xxh3::{kernel}_generic");
            assert!(bodies.contains(&generic), "{kernel}: {bodies:?}");
        }
    }
}

/// The same with 16-bit pointers. The capture does not run as an armv7 program,
/// which has another pointer width.
#[test]
fn the_msp430_capture_hashes_with_the_generic_functions() {
    let program = MSP430.program();
    check_all(program, SCALAR);
    let mut json = MSP430.json().clone();
    json["target"] = json!("armv7-unknown-linux-gnueabihf");
    let args = [slice(1, 241), Val::u64(0)];
    let run = run_in(
        &parse(&json),
        "hash64_with_seed",
        SCALAR,
        &args,
        vec![alloc(1, 0, SHARED, &[1; 241])],
    );
    assert_eq!(fault(run).kind, FaultKind::Unsupported);
}

/// An armv7 program runs with the layout of its target only. The same bodies
/// for a 64-bit target, or with another pointer width, have no result.
#[test]
fn an_armv7_program_needs_its_own_layout() {
    let run = |edit: &dyn Fn(&mut Value)| {
        let mut json = ARMV7.json().clone();
        edit(&mut json);
        let mem = vec![alloc(1, 0, SHARED, &[1; 241])];
        run_in(&parse(&json), "hash64_with_seed", SCALAR, &[slice(1, 241), Val::u64(0)], mem)
    };
    returned(run(&|_| ()));
    // thumbv6m has the same layout and the same functions.
    returned(run(&|json| json["target"] = json!("thumbv6m-none-eabi")));
    // So does wasm32, except that it aligns `u128` to 16 bytes.
    returned(run(&|json| json["target"] = json!("wasm32-unknown-unknown")));
    for edit in [
        &(|json: &mut Value| json["target"] = json!("x86_64-unknown-linux-gnu"))
            as &dyn Fn(&mut Value),
        &|json| json["pointer_width_bits"] = json!(64),
    ] {
        assert_eq!(fault(run(edit)).kind, FaultKind::Unsupported);
    }
}

/// The digests on powerpc are the reference ones for inputs of up to two whole
/// blocks and a part of a third, with and without a seed, and wherever the
/// input starts.
#[test]
fn the_powerpc_capture_hashes_inputs_at_any_offset() {
    let program = POWERPC.program();
    check_all(program, SCALAR);
    check_unaligned(program, SCALAR);
    for width in ["hash64", "hash128"] {
        for (len, long) in [(240, false), (241, true), (1025, true)] {
            let bodies = entered(program, &format!("{width}_with_seed"), SCALAR, len);
            let generic = format!("rust-path-v1::xxh3::{width}_large_generic");
            assert_eq!(bodies.contains(&generic), long, "{width} of {len} bytes: {bodies:?}");
        }
    }
}
