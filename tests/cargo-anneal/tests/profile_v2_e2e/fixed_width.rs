// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A crate proof built on the bundled `Anneal.FixedWidth.Exec` automation.

use std::fs;

use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::run_request;

const FIXED_WIDTH_LIB: &str = include_str!("../fixtures/profile_v2_fixed_width/lib.rs");
const FIXED_WIDTH_SPEC: &str = include_str!("../fixtures/profile_v2_fixed_width/Spec.lean");
const FIXED_WIDTH_PROOF: &str = include_str!("../fixtures/profile_v2_fixed_width/Proof.lean");
const STEP_LEMMAS: &str = include_str!("../fixtures/profile_v2_overflow/StepLemmas.lean");

/// Stages `fixtures/profile_v2_fixed_width` with Rust source `lib`, returning
/// the request for `xxh3_avalanche` and `zero_pair`.
fn stage_fixed_width_case(lib: &str) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), lib).unwrap();
    fs::write(lean_dir.join("Spec.lean"), FIXED_WIDTH_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), FIXED_WIDTH_PROOF).unwrap();
    fs::write(lean_dir.join("StepLemmas.lean"), STEP_LEMMAS).unwrap();
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "fixed_width_demo",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {"kind": "selected_unit", "roots": ["xxh3_avalanche", "zero_pair"]},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "StepLemmas", "path": "StepLemmas.lean", "role": "proof"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });
    (dir, request)
}

/// `xxh3_avalanche` meets a specification that states its return value,
/// proved with the bundled `Anneal.FixedWidth.Exec` automation. It verifies
/// under the default Lean memory limits, which must cover exporting and
/// replaying the bundled modules the proof imports.
pub(crate) fn verifies_xxh3_avalanche_with_bundled_fixed_width() {
    let name = "fixed-width-xxh3-avalanche";
    let (dir, request) = stage_fixed_width_case(FIXED_WIDTH_LIB);
    let ok = run_request(dir.path(), name, &request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
}

/// The same proof fails for Rust that shifts by 33 where xxh3 shifts by 32:
/// `simp` stops at an unequal pair of vocabulary terms.
pub(crate) fn rejects_xxh3_avalanche_with_wrong_shift() {
    let name = "fixed-width-xxh3-avalanche-wrong-shift";
    let wrong = FIXED_WIDTH_LIB.replace("x ^= x >> 32;", "x ^= x >> 33;");
    assert_ne!(wrong, FIXED_WIDTH_LIB, "shift substitution must apply");
    let (dir, request) = stage_fixed_width_case(&wrong);
    run_request(dir.path(), name, &request).expect_proof_failed();
}
