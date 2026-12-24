// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A crate that makes a `str` out of bytes with `transmute`. The machine refuses
//! a run in which they are not UTF-8.

use std::fs;

use anneal_testkit::assert_rejected;
use serde_json::json;
use tempfile::TempDir;

use super::common::*;

const LIB: &str = include_str!("../fixtures/profile_v2_str_from_bytes/lib.rs");
const SPEC: &str = include_str!("../fixtures/profile_v2_str_from_bytes/Spec.lean");
const PROOF: &str = include_str!("../fixtures/profile_v2_str_from_bytes/Proof.lean");
const UNCHECKED: &str = include_str!("../fixtures/profile_v2_str_from_bytes/Unchecked.lean");

fn verify(name: &str, lib: &str, proof: &str) -> VerifyOutcome {
    let dir = TempDir::new().unwrap();
    let (rust, lean) = (dir.path().join("rust"), dir.path().join("lean"));
    for (path, text) in [
        (rust.join("lib.rs"), lib),
        (lean.join("Spec.lean"), SPEC),
        (lean.join("Proof.lean"), proof),
    ] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    let mut request =
        structs_request(&rust, &lean, "str_from_bytes_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");
    run_request(dir.path(), name, &request)
}

/// The function checks the byte first.
pub(crate) fn verifies_profile_v2_str_from_checked_bytes() {
    let ok = verify("checked", LIB, PROOF);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
}

/// Without the check, or if it lets the byte 0x80 through, the kernel accepts a
/// proof that the claim about the captured crate is false.
pub(crate) fn rejects_profile_v2_str_from_other_bytes() {
    let make = "Some(unsafe { transmute::<&[u8], &str>(byte) })";
    let checked = format!("if byte[0] < 0x80 {{ {make} }} else {{ None }}");
    let wrong_bound = checked.replace("< 0x80", "<= 0x80");
    for (name, body) in [("unchecked", make), ("wrong_bound", &wrong_bound)] {
        let lib = LIB.replace(&checked, body);
        assert_ne!(lib, LIB);
        let outcome = verify(name, &lib, UNCHECKED);
        let failure =
            assert_rejected(&outcome.receipt, "proof_failed", None, "¬Expected.claim").unwrap();
        // Only the use of that proof for the claim itself is wrong.
        let errors = failure.detail.matches(r#""severity":"error""#).count();
        assert_eq!(errors, 1, "{name}: {}", failure.detail);
    }
}
