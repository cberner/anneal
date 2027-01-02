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

const VEC_LIB: &str = include_str!("../fixtures/profile_v3_vec_raw_pointers/lib.rs");
const VEC_SPEC: &str = include_str!("../fixtures/profile_v3_vec_raw_pointers/Spec.lean");
const VEC_PROOF: &str = include_str!("../fixtures/profile_v3_vec_raw_pointers/Proof.lean");
const SLICES: &str = include_str!("../fixtures/profile_v3_vec_raw_pointers/Slices.lean");
const UNDEFINED: &str = include_str!("../fixtures/profile_v3_vec_raw_pointers/Undefined.lean");

const SLAB_LIB: &str = include_str!("../fixtures/profile_v3_symbol_slab/lib.rs");
const SLAB_SPEC: &str = include_str!("../fixtures/profile_v3_symbol_slab/Spec.lean");
const SLAB_PROOF: &str = include_str!("../fixtures/profile_v3_symbol_slab/Proof.lean");

/// The named modules of the proof about a kernel.
macro_rules! kernel_modules {
    ($($name:literal),*) => {
        [$(($name, include_str!(concat!("../fixtures/profile_v3_simd_kernel/", $name, ".lean")))),*]
    };
}

const KERNEL_LIB: &str = include_str!("../fixtures/profile_v3_simd_kernel/lib.rs");
const KERNEL_SPEC: &str = include_str!("../fixtures/profile_v3_simd_kernel/Spec.lean");
const KERNEL_PROOF: &[(&str, &str)] = &kernel_modules![
    "Body", "Byte", "Lookup", "Loop", "Memory", "Proof", "Setup", "States", "Store", "Tail",
    "Whole"
];
const PAST_THE_END: &str = include_str!("../fixtures/profile_v3_simd_kernel/PastTheEnd.lean");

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

/// Runs `cargo-anneal verify` with the named modules `proof`.
fn verify(
    lib: &str,
    spec: &str,
    proof: &[(&str, &str)],
    golden: &Value,
    flags: &[&str],
) -> (Output, VerifyReceipt) {
    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("lib.rs"), lib).unwrap();
    fs::write(dir.path().join("Spec.lean"), spec).unwrap();
    let mut proof_files = Vec::new();
    for (name, content) in proof {
        fs::write(dir.path().join(format!("{name}.lean")), content).unwrap();
        proof_files.push(format!("{name}={name}.lean"));
    }
    let closure = dir.path().join("spec-surface.golden.json");
    fs::write(&closure, serde_json::to_vec_pretty(golden).unwrap()).unwrap();
    let mut args = vec![
        "rustc",
        "lib.rs",
        "--crate-name",
        "demo",
        "--experimental-tree-borrows",
        "--spec-file",
        "Spec=Spec.lean",
        "--spec-closure",
        "spec-surface.golden.json",
    ];
    args.extend(proof_files.iter().flat_map(|file| ["--proof-file", file]));
    args.extend(flags);
    let args: Vec<&OsStr> = args.into_iter().map(OsStr::new).collect();
    run_verify(dir.path(), &args)
}

fn simd_golden(spec: &str) -> Value {
    let names = ["Holds", "array32", "specs", "total", "xored"];
    golden(spec, &names, &["tf_avx2", "xor32", "det_avx2"])
}

fn verify_simd(lib: &str, spec: &str) -> (Output, VerifyReceipt) {
    verify(lib, spec, &[("Proof", SIMD_PROOF)], &simd_golden(spec), &[])
}

/// The kernel accepted a proof that the claim is false.
fn assert_refuted(receipt: &VerifyReceipt) {
    let failure = assert_rejected(receipt, "proof_failed", None, "¬Expected.claim").unwrap();
    // Only the use of that proof for the claim itself is wrong.
    let errors = failure.detail.matches(r#""severity":"error""#).count();
    assert_eq!(errors, 1, "{}", failure.detail);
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
        let (_, receipt) = verify(&lib, &spec, &[("Proof", &proof)], &simd_golden(&spec), &[]);
        assert_refuted(&receipt);
    }
}

#[test]
fn rejects_wrong_claim_about_simd_function() {
    let spec = SIMD_SPEC.replace("x ^^^ y", "x ||| y");
    assert_ne!(spec, SIMD_SPEC);
    let (_, receipt) = verify_simd(SIMD_LIB, &spec);
    assert_rejected(&receipt, "proof_failed", None, "").unwrap();
}

/// A specification can state a law with the relations of the machine. Lean uses
/// the machine that does not check what a run does to its caller, unless the
/// law names the runs of the claims.
#[test]
fn a_law_is_about_the_runs_of_the_claims() {
    let law = "∀ p q, WellFormedTbWith p {} q → ¬ ReachesResultTbWith p {} q (.fault .undefined)";
    let of_claims = law.replace("TbWith", "TbWith (runs := runsOfTb p)");
    let proof =
        SIMD_PROOF.replace("(And.intro True.intro", "(And.intro ⟨fun _ _ h => h.2 _, True.intro⟩");
    assert_ne!(proof, SIMD_PROOF);
    let audit = |law: &str| {
        let spec = SIMD_SPEC.replace("laws := []", &format!("laws := [{law}]"));
        let mut golden = simd_golden(&spec);
        golden["envelope_summary"]["law_heads"] =
            json!([{ "head": "<non_const>", "target_const": "" }]);
        verify(SIMD_LIB, &spec, &[("Proof", &proof)], &golden, &[]).1
    };
    let verified = audit(&of_claims);
    assert_eq!(assert_verified_untainted(&verified).unwrap().status, "crate_verified");
    let detail = "specification declaration Spec.specs describes other runs than the claim about \
                  Captured.program: Trusted.MirSemantics.unwatchedRuns is not its \
                  Trusted.MirSemantics.RunWatch";
    assert_rejected(&audit(law), "proof_failed", None, detail).unwrap();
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

fn vec_golden(spec: &str) -> Value {
    let names = [
        "Fits", "Holds", "IsSlice", "pairMut", "paired", "refused", "slab", "slice", "specs",
        "usize",
    ];
    let mut golden = golden(spec, &names, &["Slab::pair_mut"]);
    let summary = &mut golden["envelope_summary"];
    // The function aborts if the rows do not fit, which excludes a claim about
    // termination.
    summary["entries"][0]["terminates"] = json!(false);
    summary["entries"][0]["no_abort"] = json!(false);
    summary["claim_shapes"] = json!(["forallSafety"]);
    let gaps = summary["gaps"].as_array_mut().unwrap();
    gaps.insert(3, json!("callerNestedRefAliasing(mir_profile_v3_tb)"));
    golden
}

/// The proofs cover failed assertions that abort, and not those that unwind.
const ABORT: &[&str] = &["--panic", "abort"];
const ABORT_ON_OVERFLOW: &[&str] = &["--panic", "abort", "--overflow-checks"];

/// The receipt says with which of these flags the claim holds.
fn assert_configuration(configuration: &Value, flags: &[&str]) {
    assert_eq!(configuration["panic"], "abort");
    assert_eq!(configuration["overflow_checks"], flags.contains(&"--overflow-checks"));
}

/// `pair_mut` makes a mutable and a shared slice from the pointer to the buffer
/// of a vector. They are in bounds and disjoint, or the function aborts.
#[test]
fn verifies_disjoint_slices_of_a_vector() {
    let proof = [("Proof", VEC_PROOF), ("Slices", SLICES)];
    let (out, receipt) =
        verify(VEC_LIB, VEC_SPEC, &proof, &vec_golden(VEC_SPEC), ABORT_ON_OVERFLOW);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let verified = assert_verified_untainted(&receipt).unwrap_or_else(|e| panic!("{e}\n{stderr}"));
    assert_eq!(verified.status, "crate_verified");
    assert_eq!(verified.audit["mirProfileVersion"], 3);
    assert_configuration(&verified.configuration, ABORT_ON_OVERFLOW);
}

/// The two slices overlap if the function permits `i == j`, or if it computes
/// the offsets without overflow checks. The kernel then accepts a proof that
/// the claim is false. The machine reports undefined behavior if a function
/// returns two references that overlap and one of them is mutable. So these
/// runs do not get to the check of what they leave to their caller.
#[test]
fn rejects_overlapping_slices_of_a_vector() {
    let any_rows = VEC_LIB.replace("        assert_ne!(i, j);\n", "");
    assert_ne!(any_rows, VEC_LIB);
    for (lib, rows, flags) in
        [(any_rows.as_str(), "(1, 1)", ABORT_ON_OVERFLOW), (VEC_LIB, "(0, 2 ^ 63)", ABORT)]
    {
        let proof = UNDEFINED.replace("(1, 1)", rows);
        let proof = [("Proof", proof.as_str())];
        let (_, receipt) = verify(lib, VEC_SPEC, &proof, &vec_golden(VEC_SPEC), flags);
        assert_refuted(&receipt);
    }
}

fn slab_golden(spec: &str) -> Value {
    let names = [
        "Called",
        "InRange",
        "IsSlice",
        "Plain",
        "getPairMut",
        "invariant",
        "paired",
        "plainIntegers",
        "plainPointer",
        "slab",
        "slice",
        "specs",
        "usize",
    ];
    let mut golden = golden(spec, &names, &["SymbolSlab::get_pair_mut"]);
    let summary = &mut golden["envelope_summary"];
    summary["entries"][0]["is_unsafe"] = json!(true);
    let gaps = summary["gaps"].as_array_mut().unwrap();
    gaps.insert(3, json!("callerNestedRefAliasing(mir_profile_v3_tb)"));
    golden
}

/// `get_pair_mut` of `raptorq` bounds the symbols by a field of the slab, and
/// not by the length of its vector. With the invariant that relates the two,
/// its offsets do not overflow, so that it needs no overflow checks.
#[test]
fn verifies_two_symbols_of_a_slab() {
    let proof = [("Proof", SLAB_PROOF), ("Slices", SLICES)];
    let (out, receipt) = verify(SLAB_LIB, SLAB_SPEC, &proof, &slab_golden(SLAB_SPEC), ABORT);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let verified = assert_verified_untainted(&receipt).unwrap_or_else(|e| panic!("{e}\n{stderr}"));
    assert_eq!(verified.status, "crate_verified");
    assert_eq!(verified.audit["mirProfileVersion"], 3);
    assert_configuration(&verified.configuration, ABORT);
}

/// Without the invariant, the claim is false for a slab with six bytes that
/// says it has four symbols of two bytes. This caller keeps the rest of the
/// contract.
#[test]
fn rejects_symbols_past_the_end_of_a_slab() {
    let spec = SLAB_SPEC.replace(" ∧ invariant q", "");
    assert_ne!(spec, SLAB_SPEC);
    let plain = "⟨⟨_, _, rfl, fun off _ _ _ ha hf => by
      cases ha; cases hf; revert off; decide +kernel⟩, rfl⟩";
    let proof = UNDEFINED
        .replace("(1, 1)", "(3, 0)")
        .replace(":= [2]", ":= [4, 2]")
        .replace("True.intro", plain);
    let proof = [("Proof", proof.as_str())];
    let (_, receipt) = verify(SLAB_LIB, &spec, &proof, &slab_golden(&spec), ABORT);
    assert_refuted(&receipt);
}

fn verify_kernel(lib: &str, proof: &[(&str, &str)]) -> (Output, VerifyReceipt) {
    let names = [
        "Plain",
        "byteSig",
        "changesSlice",
        "kernelSig",
        "octet",
        "plainArgs",
        "returnsByte",
        "specs",
        "total",
    ];
    let mut golden = golden(KERNEL_SPEC, &names, &["mulassign_scalar_gfni", "Octet::byte"]);
    let summary = &mut golden["envelope_summary"];
    summary["entries"][0]["is_unsafe"] = json!(true);
    summary["gaps"].as_array_mut().unwrap().insert(0, json!("selectedUnitScope"));
    let flags = ["--panic", "abort", "--select", "mulassign_scalar_gfni"];
    verify(lib, KERNEL_SPEC, proof, &golden, &flags)
}

/// `mulassign_scalar_gfni` of `raptorq` multiplies a slice by a scalar. It
/// reads and writes 64 bytes at a time through a raw pointer, and then the last
/// bytes with a mask. The claim is about every valid call in which no byte of
/// the slice or of the scalar is part of a pointer, with a slice of any length.
/// The kernel then returns, has no undefined behavior, and changes only the
/// bytes of the slice. The claim does not say which bytes it writes, and it is
/// about `x86_64-unknown-linux-gnu`.
#[test]
fn verifies_simd_kernel_for_slices_of_any_length() {
    let (out, receipt) = verify_kernel(KERNEL_LIB, KERNEL_PROOF);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let verified = assert_verified_untainted(&receipt).unwrap_or_else(|e| panic!("{e}\n{stderr}"));
    assert_eq!(verified.status, "selected_unit_verified");
    assert_eq!(verified.audit["canonicalRoot"], "Trusted.Framework.UnitMirEnvelopeTheorem");
    assert_eq!(verified.audit["mirProfileVersion"], 3);
    assert_configuration(&verified.configuration, ABORT);
    for feature in ["avx512bw", "avx512f", "gfni"] {
        let needed = verified.assumptions.iter().any(|a| a.contains(feature));
        assert!(needed, "{feature}: {:?}", verified.assumptions);
    }
}

/// The kernel accesses bytes past the end of the slice if the mask selects the
/// byte after the last ones, or if the loop also has an iteration for them.
#[test]
fn rejects_simd_kernel_that_accesses_other_bytes() {
    for (right, wrong) in [
        ("(1u64 << remainder) - 1", "1u64 << remainder"),
        ("(octets.len() / 64)", "octets.len().div_ceil(64)"),
    ] {
        let lib = KERNEL_LIB.replace(right, wrong);
        assert_ne!(lib, KERNEL_LIB);
        let (_, receipt) = verify_kernel(&lib, &[("Proof", PAST_THE_END)]);
        assert_refuted(&receipt);
    }
}
