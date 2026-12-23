// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The modeled `Vec` operations on `Vec<u8>`.

use serde_json::json;

use crate::library_fixture::LibraryFixture;

/// Each operation, on any valid arguments, returns or panics without undefined
/// behavior. The proof is about the captured bodies, so it fails after a body
/// changes, here to one that reads an element without checking the length.
pub(crate) fn verifies_vec_operations_and_rejects_a_changed_body() {
    let fixture = LibraryFixture::new(
        "vec_ops_demo",
        json!({"kind": "crate"}),
        include_str!("../fixtures/profile_v2_vec_ops/lib.rs"),
        include_str!("../fixtures/profile_v2_vec_ops/Spec.lean"),
        include_str!("../fixtures/profile_v2_vec_ops/Proof.lean"),
    );
    fixture.run_ok("vec-ops-ok", "crate_verified");
    fixture
        .run_edited("vec-ops-unchecked", "v.is_empty()", "unsafe { *v.get_unchecked(0) == 0 }")
        .expect_proof_failed();
}
