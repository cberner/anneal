// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The methods of `Option` and `Result` that return a value or panic, and the
//! conversions between integer types.

use serde_json::json;

use crate::library_fixture::LibraryFixture;

/// On any valid argument, each operation has the one result that the
/// specification names. The unchanged proof fails for a crate in which one of
/// them has another result.
pub(crate) fn verifies_option_operations_and_rejects_a_changed_body() {
    let fixture = LibraryFixture::new(
        "option_ops_demo",
        json!({"kind": "crate"}),
        include_str!("../fixtures/profile_v2_option_ops/lib.rs"),
        include_str!("../fixtures/profile_v2_option_ops/Spec.lean"),
        include_str!("../fixtures/profile_v2_option_ops/Proof.lean"),
    );
    fixture.run_proven("option-ops-ok", "crate_verified");
    fixture.run_edited("option-ops-some", "o.is_none()", "o.is_some()").expect_proof_failed();
}
