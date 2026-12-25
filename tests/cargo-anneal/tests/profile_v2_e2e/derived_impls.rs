// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Derived impls on structs with `Vec`, `Option`, and `bool` fields.

use anneal_testkit::VerifyReceipt;
use serde_json::json;

use crate::library_fixture::LibraryFixture;

/// The derived `Clone`, `PartialEq`, `Eq`, `PartialOrd`, and `Ord` impls have
/// no undefined behavior, and the receipt names what the claim leaves out: the
/// `Debug` impl, which the request excludes, and the `Hash` impls, which are
/// generic over the `Hasher`. The proof does not carry over to another field
/// type.
pub(crate) fn verifies_derived_impls_and_names_the_rest() {
    let fixture = LibraryFixture::new(
        "derives_demo",
        json!({"kind": "crate", "excluded_traits": ["core::fmt::Debug"]}),
        include_str!("../fixtures/profile_v2_derives/lib.rs"),
        include_str!("../fixtures/profile_v2_derives/Spec.lean"),
        include_str!("../fixtures/profile_v2_derives/Proof.lean"),
    );
    let ok = fixture.run_ok("derives-ok", "crate_verified");
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    let excluded = verified.excluded_items.as_ref().expect("excluded_items present");
    assert!(excluded.iter().all(|i| i["excluded_by"] == "core::fmt::Debug"), "{excluded:?}");
    let generic = verified.unverified_generic_items.as_ref().expect("generic items present");
    let paths: Vec<_> = generic.iter().map(|item| item["path"].as_str().unwrap()).collect();
    let hashes = ["DVec", "DOpt", "DScalar"].map(|ty| format!("<{ty} as core::hash::Hash>::hash"));
    assert_eq!(paths, hashes);
    for named in ["core::fmt::Debug", "unverified_generic_items"] {
        assert!(verified.assumptions.iter().any(|a| a.contains(named)), "{verified:?}");
    }
    fixture.run_edited("derives-char", "pub b: bool", "pub b: char").expect_proof_failed();
}
