// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The modeled `BTreeSet` operations on `BTreeSet<u32>`.

use anneal_testkit::VerifyReceipt;
use serde_json::json;

use crate::library_fixture::LibraryFixture;

/// `new`, `insert`, `contains`, and `len` have no undefined behavior, and the
/// receipt says that a trusted model stands in for the library's code. An
/// operation without a model is refused.
pub(crate) fn verifies_btree_set_and_discloses_its_model() {
    let fixture = LibraryFixture::new(
        "btree_set_demo",
        json!({"kind": "crate"}),
        include_str!("../fixtures/profile_v2_btree_set/lib.rs"),
        include_str!("../fixtures/profile_v2_btree_set/Spec.lean"),
        include_str!("../fixtures/profile_v2_btree_set/Proof.lean"),
    );
    let ok = fixture.run_ok("btree-set-ok", "crate_verified");
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(
        verified.configuration["modeled_library_types"],
        json!(["alloc::collections::BTreeSet"]),
        "{:?}",
        verified.configuration
    );
    let disclosed = "these library types are modeled by their documentation instead of their \
                     code: alloc::collections::BTreeSet; ";
    assert!(
        verified.assumptions.iter().any(|a| a.starts_with(disclosed)),
        "{:?}",
        verified.assumptions
    );
    fixture
        .run_edited("btree-set-remove", "s.insert(k)", "s.remove(&k)")
        .expect_capture_refused("alloc::collections::btree::set::BTreeSet::<T, A>::remove");
}
