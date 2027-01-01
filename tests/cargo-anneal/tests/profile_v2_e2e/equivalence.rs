// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Equivalence proofs that need no input from the user (`Anneal.EquivV2`).

use anneal_testkit::VerifyReceipt;
use serde_json::json;

use crate::common::{X86_64, verify_crate_for};

const LIB: &str = include_str!("../fixtures/profile_v2_equivalence/lib.rs");
const SPEC: &str = include_str!("../fixtures/profile_v2_equivalence/Spec.lean");
const PROOF: &str = include_str!("../fixtures/profile_v2_equivalence/Proof.lean");

/// Optimized functions can take the place of the original ones: loops over
/// indices and over a zipped iterator that are unrolled by two, a loop with
/// reordered conditions, conditions whose new order skips a call, a lookup that
/// no longer panics, a loop that writes to memory and computes a mask only
/// once, a loop that is split by a condition, an inlined call whose index gets
/// simpler, a bit test with shifts, a limit from the payload of an enum field
/// that is computed only once, lookups in constant tables without bounds
/// checks, and functions that read each entry once. The receipt names each
/// pair. The proof also shows that the checker rejects an unrolled loop that
/// leaves out a word, a lookup that ignores an argument, a field that is read
/// before a loop which changes it, a swap that is left out for one variant of
/// the enum, and two of the pairs in the other order, in which the replacement
/// could panic where the original returns.
pub(crate) fn verifies_optimized_functions_without_user_input() {
    // The command that `cargo anneal init --replace` prints has the same limit.
    let args = ["--max-proof-export-bytes", "402653184"];
    let ok = verify_crate_for(X86_64, "equivalence", LIB, SPEC, PROOF, &args);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected a verified receipt, got {:?}", ok.receipt);
    };
    let side = |f: &str| json!({"program": "captured", "function": format!("rust-path-v1::{f}")});
    let replaces = |f: &str, g: &str| json!({"original": side(f), "replacement": side(g)});
    assert_eq!(
        verified.audit["replacements"],
        json!([
            replaces("Rows::combine", "Rows::combine_unrolled"),
            replaces("Rows::choose", "Rows::choose_reordered"),
            replaces("Rows::find", "Rows::find_reordered"),
            replaces("Rows::mark", "Rows::mark_once"),
            replaces("Rows::pick", "Rows::pick_inlined"),
            replaces("Rows::get", "Rows::get_shifted"),
            replaces("Rows::clear", "Rows::clear_hoisted"),
            replaces("Rows::crop", "Rows::crop_hoisted"),
            replaces("Rows::last", "Rows::last_once"),
            replaces("Rows::both", "Rows::both_lazy"),
            replaces("Split::exchange", "Split::exchange_once"),
            replaces("add", "add_unrolled"),
            replaces("lookup", "lookup_or_zero"),
            replaces("cost", "cost_unchecked"),
            replaces("above", "above_unswitched"),
            replaces("count", "count_once"),
        ]),
        "{}",
        verified.audit
    );
}
