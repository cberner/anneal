// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A function that stores a reference in the memory of its caller.

use std::fs;

use serde_json::json;
use tempfile::TempDir;

use crate::common::{run_request, structs_request};

const LIB: &str = include_str!("../fixtures/profile_v2_stored_ref/lib.rs");
const SPEC: &str = include_str!("../fixtures/profile_v2_stored_ref/Spec.lean");
const PROOF: &str = include_str!("../fixtures/profile_v2_stored_ref/Proof.lean");

/// Verifies `fn set<'a>(slot: &mut &'a u8, byte: &'a u8)` for every valid call.
/// A proof that says nothing about the reference that the caller finds in
/// `slot` afterwards is rejected.
pub(crate) fn verifies_stored_reference_and_rejects_proof_without_exit_part() {
    let dir = TempDir::new().unwrap();
    let (rust, lean) = (dir.path().join("rust"), dir.path().join("lean"));
    let [lib, spec, proof] = [rust.join("lib.rs"), lean.join("Spec.lean"), lean.join("Proof.lean")];
    for (path, text) in [(&lib, LIB), (&spec, SPEC), (&proof, PROOF)] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let request = structs_request(&rust, &lean, "stored_ref_demo", json!({"kind": "crate"}));
    let ok = run_request(dir.path(), "stored-ref-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();

    let one_part =
        PROOF.replace("⟨rfl, set_verified, set_leaves_caller_safe⟩", "⟨rfl, set_verified⟩");
    assert_ne!(one_part, PROOF);
    fs::write(&proof, one_part).unwrap();
    run_request(dir.path(), "stored-ref-one-part", &request).expect_proof_failed();
}
