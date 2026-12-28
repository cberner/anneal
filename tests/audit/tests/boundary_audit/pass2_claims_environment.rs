// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The last step of `"correspondence-audit"` reads the claims and their
//! dependencies from the environment that the first step imported.

use super::*;

/// To the kernel, a vendored `partial def` is an `opaque` constant. So the
/// replay accepts a correspondence module that uses one, although it leaves out
/// the implementation (`_unsafe_rec`). Only the last step rejects the module.
/// The audit accepts the same module if the vendored function is an ordinary
/// definition.
#[test]
fn rejects_correspondence_that_uses_a_vendored_partial_def() {
    let mut harness = CorrespondenceHarness::new();
    let primitives = REQUIRED_MIRI_PRIMITIVES.join(", ");
    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({primitives}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
        )),
        &ProofsSpec::valid(),
    );
    let mut audit = |helper: &str| {
        let (vendor_src, vendor_lib) = (harness.vendor_src.clone(), harness.vendor_lib.clone());
        compile_forged_module(
            &mut harness.checker,
            &vendor_src,
            &vendor_lib,
            &[],
            "Miri.Extra",
            &format!("prelude\nimport Init.Core\nnamespace Miri.Extra\n{helper}\nend Miri.Extra\n"),
        );
        harness.compile_corr_proof(
            &["Miri.Extra"],
            "Anneal.UsesExtra",
            "prelude\nimport Miri.Extra\n\
             namespace Anneal.UsesExtra\ndef value : Nat := Miri.Extra.helper 0\nend Anneal.UsesExtra\n",
        );
        let request = harness
            .base_request()
            .with_vendor_miri("Miri.Extra")
            .with_corr_theory("Anneal.UsesExtra")
            .build();
        harness.run_audit(request)
    };

    let report = audit("def helper (n : Nat) : Nat := n").unwrap();
    assert_eq!(report["correspondenceReplay"], json!(true), "{report}");

    assert_policy_rejection(
        audit("partial def helper (n : Nat) : Nat := helper n"),
        "correspondence-audit",
        "opaque/partial vendor Miri constant Miri.Extra.helper from Miri.Extra in \
         correspondence dependency cone",
    );
}
