// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Opt-in captures and selected-unit proofs at a fixed redb revision.

use std::{
    fs,
    path::{Component, Path, PathBuf},
};

use anneal_testkit::VerifyReceipt;
use serde_json::Value;
use sha2::{Digest, Sha256};
use tempfile::TempDir;

use crate::common::run_request;

fn stage_redb() -> (TempDir, Value) {
    let input = PathBuf::from(std::env::var_os("ANNEAL_TEST_REDB").expect("redb checkout"));
    let dir = TempDir::new().unwrap();
    let request: Value =
        serde_json::from_str(include_str!("../fixtures/profile_v2_occupancy/redb.json")).unwrap();

    // Detect local edits before invoking the verifier. Hash each staged
    // file in request order, prefixed by its NUL-terminated relative path
    // and its little-endian 64-bit length.
    let mut digest = Sha256::new();
    for file in request["compilation"]["source_files"].as_array().unwrap() {
        let name = file.as_str().unwrap();
        let path = Path::new(name);
        assert!(
            path.starts_with("src") && path.components().all(|c| matches!(c, Component::Normal(_)))
        );
        let bytes = fs::read(input.join(path)).unwrap();
        digest.update(name.as_bytes());
        digest.update([0]);
        digest.update((bytes.len() as u64).to_le_bytes());
        digest.update(&bytes);
        let dest = dir.path().join(path);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(dest, bytes).unwrap();
    }
    assert_eq!(
        format!("{:x}", digest.finalize()),
        "6575f3992e712e27abf377b74750d3b620dfb5e64847bdabe85f60b2a7d1aafe",
        "expected unmodified redb sources at c64caaa"
    );
    (dir, request)
}

fn verify_unit(dir: &TempDir, request: &Value, spec: &str, proof: &str, count: usize) {
    fs::write(dir.path().join("Spec.lean"), spec).unwrap();
    fs::write(dir.path().join("Proof.lean"), proof).unwrap();
    let ok = run_request(dir.path(), "redb", request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert_eq!(receipt.audit["canonicalRoot"], "Trusted.MirSemantics.UnitTheoremV2");
    let selected = receipt.selected.as_array().unwrap();
    assert_eq!(selected.len(), count);
    for root in request["scope"]["roots"].as_array().unwrap() {
        assert!(selected.iter().any(|body| &body["path"] == root), "missing {root}");
    }
}

/// Apply the same proof to four selected bodies in the no_std redb library.
/// The other redb functions remain outside this unit's verification claim.
///
/// To reproduce directly with the pinned source in a local clone, run
///
/// ```sh
/// unit=$(mktemp -d)
/// pin=c64caaa41b960e0daa5bb3e06e91f88387c39dda
/// git -C "$ANNEAL_TEST_REDB" archive "$pin" src | tar -x -C "$unit"
/// cd tests/cargo-anneal/tests/fixtures/profile_v2_occupancy
/// cp Spec.lean Proof.lean redb.json "$unit"
/// cargo anneal verify --request "$unit/redb.json"
/// ```
pub(crate) fn verifies_pinned_redb_leaf_occupancy() {
    let (dir, request) = stage_redb();
    verify_unit(
        &dir,
        &request,
        include_str!("../fixtures/profile_v2_occupancy/Spec.lean"),
        include_str!("../fixtures/profile_v2_occupancy/Proof.lean"),
        4,
    );
}
