// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check the theory used by XXH3 without capturing the crate. Run with
//! `cargo test --locked -p anneal-itree-diff --example xxh3`.

use anneal_testkit::{
    captured_lean::trusted_lean_lib, default_lean_path, default_prebuilt_dir_for_lean,
};

use super::*;

/// Targets with the same instances can share theory objects. Traverse their
/// proof templates separately because they can import different modules.
fn theory_modules(dir: &Path, targets: &[&str]) -> Vec<Module> {
    let root = workspace_anneal_root().unwrap();
    let machine = targets[0];
    assert!(!instances(machine).is_empty());
    fs::write(dir.join(format!("{TARGET_LAYOUT}.lean")), target_layout(machine)).unwrap();

    let mut seen = HashSet::new();
    let mut theory = Vec::new();
    for &target in targets {
        assert_eq!(instances(target), instances(machine));
        let mut modules = proof_modules(&root, dir, Mode::Hash, target);
        modules.extend(proof_modules(&root, dir, Mode::Short, target));
        if has_scalar_backend_only(target) {
            modules.extend(proof_modules(&root, dir, Mode::FourHash, target));
        }
        if target == ARMV7 {
            modules.extend(proof_modules(&root, dir, Mode::Scalar, target));
        }
        let mut found = false;
        for module in modules {
            if module.name.starts_with("Anneal.") {
                assert!(module.imports.iter().any(|i| i == TARGET_LAYOUT), "{}", module.name);
                found = true;
            } else if module.name != TARGET_LAYOUT {
                continue;
            }
            if seen.insert(module.name.clone()) {
                theory.push(module);
            }
        }
        assert!(found, "no theory for {target}");
    }
    theory
}

fn check(targets: &[&str]) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let modules = theory_modules(&dir, targets);
    let lean = default_lean_path().unwrap();
    // Lean takes the entire Anneal namespace from the first matching root.
    // Only Trusted imports come from the CI bundle or the local test cache.
    let lib = match default_prebuilt_dir_for_lean(&lean) {
        Some(prebuilt) => prebuilt.join("lib"),
        None => {
            let imports: Vec<_> = modules
                .iter()
                .flat_map(|m| &m.imports)
                .filter(|i| *i == "Trusted" || i.starts_with("Trusted."))
                .map(|i| i.replace('.', "/"))
                .collect();
            trusted_lean_lib(&lean, &imports.iter().map(String::as_str).collect::<Vec<_>>())
        }
    };
    let path = env::join_paths([&dir, &lib]).unwrap().into_string().unwrap();
    let compile = lean_compiler(&lean, &path, &dir);
    // collect visits imports first. Let the test runner parallelize machines.
    for m in modules {
        compile(&m.base, &m.name, &["-M6144"], 900)
            .unwrap_or_else(|e| panic!("{targets:?}, {}: {e}", m.name));
    }
    // Check the selected instances in a client of the layout module. A
    // missing registration could otherwise leave the defaults in force.
    let mut checks = format!("import {TARGET_LAYOUT}\nopen Trusted.MirAst Trusted.MirSemantics\n");
    for &target in targets {
        let t = constructor(target);
        checks.push_str(&format!(
            "example : (inferInstance : ByteOrder) = targetByteOrder .{t} := rfl\n\
             example : (inferInstance : TargetLayoutProfile) = CaptureTarget.{t}.layoutProfile := rfl\n"
        ));
    }
    fs::write(dir.join("CheckInstances.lean"), checks).unwrap();
    compile(&dir, "CheckInstances", &[], 300).unwrap_or_else(|e| panic!("{targets:?}: {e}"));
}

#[test]
fn big_endian_lp64() {
    check(&[AARCH64_BE]);
}

#[test]
fn arm32() {
    check(&[ARMV7, THUMBV6M]);
}

#[test]
fn big_endian_s390x() {
    check(&[S390X]);
}

#[test]
fn big_endian_arm32() {
    check(&[POWERPC]);
}

#[test]
fn ilp32() {
    check(&[WASM32, X32, ILP32]);
}

#[test]
fn msp430() {
    check(&[MSP430]);
}

#[test]
fn i686() {
    check(&[I686]);
}

#[test]
fn transfer_imports_are_target_specific() {
    for (targets, expected) in [
        (&[MSP430][..], false),
        (&[WASM32][..], false),
        (&[WASM32, X32, ILP32][..], true),
        (&[I686][..], true),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let modules = theory_modules(dir.path(), targets);
        let names: HashSet<_> = modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names.len(), modules.len());
        assert!(names.contains(TARGET_LAYOUT));
        assert_eq!(names.contains("Anneal.Core.BitValidity"), expected, "{targets:?}");
    }
}
