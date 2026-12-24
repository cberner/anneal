// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end `cargo-anneal verify --experimental-tree-borrows` of functions
//! that use references and raw pointers to the same memory.

use std::{ffi::OsStr, fs, process::Output};

use anneal_testkit::{VerifyReceipt, assert_rejected, assert_verified_untainted};
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::spec_envelope_e2e::{run_verify, spec_module_golden};

const SIMD_LIB: &str = include_str!("../fixtures/profile_v3_simd_raw_pointers/lib.rs");
const SIMD_SPEC: &str = include_str!("../fixtures/profile_v3_simd_raw_pointers/Spec.lean");
const SIMD_PROOF: &str = include_str!("../fixtures/profile_v3_simd_raw_pointers/Proof.lean");
const SHORT_ARRAY: &str = include_str!("../fixtures/profile_v3_simd_raw_pointers/ShortArray.lean");

/// The specification surface of `spec`, which declares `names` and total
/// entries for the functions `entries`.
fn golden(spec: &str, names: &[&str], entries: &[&str]) -> Value {
    let declarations: Vec<Value> = names
        .iter()
        .map(|name| json!({ "module": "Spec", "name": format!("Spec.{name}"), "kind": "def" }))
        .collect();
    let entries: Vec<Value> = entries
        .iter()
        .map(|name| {
            json!({
                "identity": format!("rust-path-v1::{name}"),
                "is_unsafe": false,
                "terminates": true,
                "no_unwind": true,
                "no_abort": true,
                "require_inhabited": true
            })
        })
        .collect();
    json!({
        "root_spec_module": spec_module_golden("Spec", spec),
        "imported_spec_modules": {},
        "user_declarations": declarations,
        "envelope_summary": {
            "entries": entries,
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forallSafety", "termination"],
            "gaps": [
                "unbridgedSemantics(mir_profile_v3_tb)",
                "callerMemoryThreadIsolation(mir_profile_v3_tb)",
                "callerRawPtrAliasing(mir_profile_v3_tb)",
                "panicRuntimeAbstraction(mir_profile_v3_tb)",
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [],
            "has_step_bounds": false
        }
    })
}

fn verify(lib: &str, spec: &str, proof: &str, golden: &Value) -> (Output, VerifyReceipt) {
    let dir = TempDir::new().unwrap();
    for (name, content) in [("lib.rs", lib), ("Spec.lean", spec), ("Proof.lean", proof)] {
        fs::write(dir.path().join(name), content).unwrap();
    }
    let closure = dir.path().join("spec-surface.golden.json");
    fs::write(&closure, serde_json::to_vec_pretty(golden).unwrap()).unwrap();
    let args = [
        "rustc",
        "lib.rs",
        "--crate-name",
        "demo",
        "--experimental-tree-borrows",
        "--spec-file",
        "Spec=Spec.lean",
        "--proof-file",
        "Proof=Proof.lean",
        "--spec-closure",
        "spec-surface.golden.json",
    ];
    run_verify(dir.path(), &args.map(OsStr::new))
}

fn simd_golden(spec: &str) -> Value {
    let names = ["Holds", "array32", "specs", "total", "xored"];
    golden(spec, &names, &["tf_avx2", "xor32", "det_avx2"])
}

fn verify_simd(lib: &str, spec: &str) -> (Output, VerifyReceipt) {
    verify(lib, spec, SIMD_PROOF, &simd_golden(spec))
}

/// `xor32` needs AVX2 on entry and loads and stores vectors through raw
/// pointers that it derives from its references.
#[test]
fn verifies_simd_function_with_references_and_raw_pointers() {
    let (out, receipt) = verify_simd(SIMD_LIB, SIMD_SPEC);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let verified = assert_verified_untainted(&receipt).unwrap_or_else(|e| panic!("{e}\n{stderr}"));
    assert_eq!(verified.status, "crate_verified");
    assert_eq!(verified.audit["canonicalRoot"], "Trusted.Framework.CrateMirEnvelopeTheorem");
    assert_eq!(verified.audit["mirProfileVersion"], 3);
    let needs_avx2 = verified.assumptions.iter().filter(|a| a.contains("avx2")).count();
    assert_eq!(needs_avx2, 2, "{:?}", verified.assumptions);
}

/// The loads and the store access 32 bytes. If either array is shorter, the
/// kernel accepts a proof that the claim about the captured crate is false.
#[test]
fn rejects_simd_access_past_the_end_of_an_array() {
    for (a, b) in [(31, 32), (32, 31)] {
        let lib = SIMD_LIB.replace(
            "xor32(a: &[u8; 32], b: &mut [u8; 32])",
            &format!("xor32(a: &[u8; {a}], b: &mut [u8; {b}])"),
        );
        let array = |mutability, len| format!(".ref .{mutability} (.array (.int .i8 false) {len})");
        let spec = SIMD_SPEC.replace(
            "[array32 .shared, array32 .mut]",
            &format!("[{}, {}]", array("shared", a), array("mut", b)),
        );
        let proof = SHORT_ARRAY.replace("(31, 32)", &format!("({a}, {b})"));
        assert!(lib != SIMD_LIB && spec != SIMD_SPEC);
        let (_, receipt) = verify(&lib, &spec, &proof, &simd_golden(&spec));
        let failure = assert_rejected(&receipt, "proof_failed", None, "¬Expected.claim").unwrap();
        // Only the use of that proof for the claim itself is wrong.
        let errors = failure.detail.matches(r#""severity":"error""#).count();
        assert_eq!(errors, 1, "{}", failure.detail);
    }
}

#[test]
fn rejects_wrong_claim_about_simd_function() {
    let spec = SIMD_SPEC.replace("x ^^^ y", "x ||| y");
    assert_ne!(spec, SIMD_SPEC);
    let (_, receipt) = verify_simd(SIMD_LIB, &spec);
    assert_rejected(&receipt, "proof_failed", None, "").unwrap();
}

/// Rust permits the call in an `unsafe` block, whose author must know that the
/// machine has AVX2. Nothing in this function shows it.
#[test]
fn refuses_caller_that_does_not_establish_the_feature() {
    let caller = "pub fn call(a: &[u8; 32], b: &mut [u8; 32]) { unsafe { xor32(a, b) } }";
    let (_, receipt) = verify_simd(&format!("{SIMD_LIB}\n{caller}\n"), SIMD_SPEC);
    let detail = "call does not establish target-feature avx2";
    assert_rejected(&receipt, "unsupported", Some("capture"), detail).unwrap();
}
