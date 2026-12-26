// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Functions whose panics unwind.

use std::fs;

use anneal_testkit::VerifyReceipt;
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{VerifyOutcome, run_request};

const LIB: &str = include_str!("../fixtures/profile_v2_unwind/lib.rs");
const SPEC: &str = include_str!("../fixtures/profile_v2_unwind/Spec.lean");
const LEMMAS: &str = include_str!("../fixtures/profile_v2_unwind/Lemmas.lean");
const PROOF: &str = include_str!("../fixtures/profile_v2_unwind/Proof.lean");

/// Run the fixture with this source under `--panic unwind`.
fn verify(name: &str, source: &str) -> VerifyOutcome {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), source).unwrap();
    fs::write(lean_dir.join("Spec.lean"), SPEC).unwrap();
    fs::write(lean_dir.join("Lemmas.lean"), LEMMAS).unwrap();
    fs::write(lean_dir.join("Proof.lean"), PROOF).unwrap();
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "unwind_demo",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"],
            "panic": "unwind"
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Lemmas", "path": "Lemmas.lean", "role": "proof"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });
    let outcome = run_request(dir.path(), name, &request);
    let capture = dir.path().join(format!("artifacts-{name}/capture/capture.json"));
    let capture: Value = serde_json::from_slice(&fs::read(capture).unwrap()).unwrap();
    assert_eq!(capture["program"]["mir_profile_version"], 2, "{capture}");
    assert_eq!(capture["program"]["panic"], "unwind", "{capture}");
    outcome
}

/// The contracts say for which arguments each function returns, and that it
/// unwinds for all others. The proof also refutes two contracts that rule out
/// the panics of `checked`. The receipt says what a verified function may do.
pub(crate) fn verifies_functions_that_return_or_unwind() {
    let ok = verify("unwind", LIB);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    let says_so = |a: &&String| {
        a.starts_with("--panic unwind") && a.contains("returns or unwinds, no undefined behavior")
    };
    assert_eq!(verified.assumptions.iter().filter(says_so).count(), 1, "{verified:?}");
}

/// Without the assertion on `i`, nothing keeps the unsafe call of `pick` in
/// bounds.
pub(crate) fn rejects_unsafe_call_without_its_assertion() {
    let unchecked = LIB.replace("    assert!(i < v.len(), \"index out of range\");\n", "");
    assert_ne!(unchecked, LIB);
    verify("unwind-without-assertion", &unchecked).expect_proof_failed();
}
