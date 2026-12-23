// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The NEON load and store helpers of `array_access`, verified for the other
//! aarch64 targets that enable NEON. For every valid entry, each access of 16
//! bytes through a reference to an array of lanes is defined and exact.

use std::fs;

use anneal_testkit::VerifyReceipt;

use crate::{
    array_access::{NEON_LIB, NEON_PROOF, NEON_SPEC, stage_for},
    common::run_request,
};

/// The receipt and the captured program must name the target. `constructor` is
/// that of `Trusted.MirAst.CaptureTarget`.
fn verify_for(target: &str, constructor: &str) {
    // CI installs no standard library for these targets, and `run_request` uses
    // a `core` that is compiled from source.
    let lib = format!("#![no_std]\n{NEON_LIB}");
    let (dir, request) = stage_for(target, &lib, NEON_SPEC, NEON_PROOF);
    let ok = run_request(dir.path(), target, &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.configuration["target"], target, "{:?}", verified.configuration);
    let captured = dir.path().join(format!("artifacts-{target}/capture/Captured.lean"));
    let captured = fs::read_to_string(captured).unwrap();
    assert!(captured.contains(&format!("CaptureTarget.{constructor}\n")), "{captured}");
}

pub(crate) fn verifies_neon_array_accesses_for_android() {
    verify_for("aarch64-linux-android", "aarch64LinuxAndroid");
}

pub(crate) fn verifies_neon_array_accesses_for_apple() {
    verify_for("aarch64-apple-darwin", "aarch64AppleDarwin");
}

pub(crate) fn verifies_neon_array_accesses_for_windows() {
    verify_for("aarch64-pc-windows-msvc", "aarch64PcWindowsMsvc");
}
