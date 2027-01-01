// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Safety proofs that need no input from the user (`Anneal.AutoV2`).

use anneal_testkit::{VerifyReceipt, assert_rejected};
use serde_json::json;

use crate::common::{X86_64, verify_crate, verify_crate_for};

const LIB: &str = include_str!("../fixtures/profile_v2_auto_safety/lib.rs");
const UNCHECKED: &str = include_str!("../fixtures/profile_v2_auto_safety/unchecked.rs");
const SPEC: &str = include_str!("../fixtures/profile_v2_auto_safety/Spec.lean");
const PROOF: &str = include_str!("../fixtures/profile_v2_auto_safety/Proof.lean");
const SMALL: &str = "#![no_std]\n\
                     pub fn last(words: &[u64]) -> u64 {\n    \
                         if words.is_empty() { 0 } else { words[words.len() - 1] }\n\
                     }\n";

/// One line proves the safety of a crate with loops, `Vec` fields behind
/// `&mut`, arrays, slices, and calls. Its specification claims nothing but
/// safety, which the receipt must warn about.
pub(crate) fn verifies_safe_code_without_user_input() {
    let ok = verify_crate("auto-safety", LIB, SPEC, PROOF);
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected a verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.status, "crate_verified", "{verified:?}");
    assert_eq!(verified.audit["exactType"], true, "{}", verified.audit);
    assert_eq!(verified.audit["replay"], true, "{}", verified.audit);
    assert_eq!(verified.audit["axioms"], json!(["propext"]), "{}", verified.audit);
    let codes: Vec<_> = verified.spec_warnings.iter().map(|w| w["code"].as_str()).collect();
    assert_eq!(codes, [Some("trivial_property")], "{:?}", verified.spec_warnings);
}

/// The same proof must not accept a body with undefined behavior.
pub(crate) fn rejects_an_unchecked_index() {
    verify_crate("auto-safety-unchecked", UNCHECKED, SPEC, PROOF).expect_proof_failed();
}

/// The audit of a proof holds the checker in memory, which takes more than
/// 1 GB. A run that reaches its limit fails.
pub(crate) fn fails_at_the_memory_limit() {
    let args = ["--lean-memory-mb", "1024"];
    let failed = verify_crate_for(X86_64, "auto-safety-memory", SMALL, SPEC, PROOF, &args);
    let needle = "excessive memory consumption detected";
    assert_rejected(&failed.receipt, "tool_failed", Some("audit"), needle).unwrap();
}

/// The theorems of both checkers are about little-endian machines with the data
/// layout of x86-64. The same line proves a crate for another target with such
/// a machine. For any other machine, the driver refuses to run a checker.
pub(crate) fn refuses_other_layouts() {
    let verify =
        |name, target, proof: &str| verify_crate_for(target, name, SMALL, SPEC, proof, &[]);
    let aarch64 = "aarch64-unknown-linux-gnu";
    let ok = verify("auto-safety-aarch64", aarch64, PROOF);
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected a verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.configuration["target"], aarch64, "{:?}", verified.configuration);

    for checker in ["Anneal.AutoV2", "Anneal.EquivV2"] {
        let proof = PROOF.replace("import Anneal.AutoV2\n", &format!("import {checker}\n"));
        let refused = verify("auto-safety-s390x", "s390x-unknown-linux-gnu", &proof);
        let needle = format!(
            "Proof imports {checker}, which supports only little-endian targets with the data \
             layout of x86_64. The captured program is for another machine \
             (Trusted.MirAst.s390xLayout, Trusted.MirSemantics.bigEndian)"
        );
        assert_rejected(&refused.receipt, "proof_failed", Some("audit"), &needle).unwrap();
    }
}
