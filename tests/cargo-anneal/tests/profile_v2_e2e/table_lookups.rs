// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unchecked lookups in constant tables, from `raptorq`.

use serde_json::json;

use crate::library_fixture::LibraryFixture;

/// The bound on the entries of `OCT_LOG` that the proof takes from the captured
/// table shows that the sum of two entries is an index of `OCT_EXP`. The proof
/// is rejected when one entry of the table is larger. The test raises the entry
/// for 0, the only one that the constant `OCTET_MUL` is not computed from.
pub(crate) fn verifies_table_lookups_and_rejects_a_larger_entry() {
    let fixture = LibraryFixture::new(
        "octet_tables_demo",
        json!({"kind": "selected_unit", "roots": [
            "Octet::fma",
            "<&Octet as core::ops::arith::Mul<&'b Octet>>::mul",
            "mulassign_scalar_fallback",
            "fused_addassign_mul_scalar_fallback",
        ]}),
        include_str!("../fixtures/profile_v2_octet_tables/lib.rs"),
        include_str!("../fixtures/profile_v2_octet_tables/Spec.lean"),
        include_str!("../fixtures/profile_v2_octet_tables/Proof.lean"),
    );
    fixture.run_ok("octet-tables-ok", "selected_unit_verified");
    fixture
        .run_edited("octet-tables-entry", "0, 0, 1, 25, 2, 50,", "255, 0, 1, 25, 2, 50,")
        .expect_proof_failed();
}
