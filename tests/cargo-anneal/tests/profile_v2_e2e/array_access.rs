// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! One unaligned access through a raw pointer derived from an array reference,
//! verified in default Profile v2 under its `singleArrayAccessV2` rule.

use std::fs;

use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{MIXED_REFS_AND_RAW_PTRS, run_request, structs_request};

const LIB: &str = include_str!("../fixtures/profile_v2_array_access/lib.rs");
const SPEC: &str = include_str!("../fixtures/profile_v2_array_access/Spec.lean");
const PROOF: &str = include_str!("../fixtures/profile_v2_array_access/Proof.lean");
pub(crate) const NEON_LIB: &str = include_str!("../fixtures/profile_v2_neon_array_access/lib.rs");
pub(crate) const NEON_SPEC: &str =
    include_str!("../fixtures/profile_v2_neon_array_access/Spec.lean");
pub(crate) const NEON_PROOF: &str =
    include_str!("../fixtures/profile_v2_neon_array_access/Proof.lean");

fn stage(lib_src: &str, spec: &str) -> (TempDir, Value) {
    stage_for("x86_64-unknown-linux-gnu", lib_src, spec, PROOF)
}

fn stage_neon(lib_src: &str, spec: &str) -> (TempDir, Value) {
    stage_for("aarch64-unknown-linux-gnu", lib_src, spec, NEON_PROOF)
}

pub(crate) fn stage_for(target: &str, lib_src: &str, spec: &str, proof: &str) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), lib_src).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
    fs::write(lean_dir.join("Proof.lean"), proof).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "array_access_demo", json!({"kind": "crate"}));
    request["compilation"]["target"] = json!(target);
    (dir, request)
}

/// Verifies `ptr::read_unaligned` and `ptr::write_unaligned` through
/// `as_ptr().cast()` and `as_mut_ptr().cast()`, and copies of the eight AVX2
/// and AVX-512 load and store helpers of `xxh3`, for every valid entry.
pub(crate) fn verifies_unaligned_array_loads_and_stores() {
    let (dir, request) = stage(LIB, SPEC);
    expect_verified(&dir, "array-access-ok", &request, 10);
}

fn expect_verified(dir: &TempDir, name: &str, request: &Value, bodies: usize) {
    let ok = run_request(dir.path(), name, request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let path = dir.path().join(format!("artifacts-{name}/capture/capture.json"));
    let capture: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert_eq!(capture["program"]["mir_profile_version"], 2, "{capture}");
    assert_eq!(capture["program"]["bodies"].as_array().unwrap().len(), bodies, "{capture}");
}

/// A specification with the opposite byte order must fail closed.
pub(crate) fn rejects_big_endian_array_load() {
    let big = SPEC.replace(
        "u64 (BitVec.ofNat 128 (decodeUInt .little bs))",
        "u64 (BitVec.ofNat 128 (decodeUInt .big bs))",
    );
    assert_ne!(big, SPEC);
    let (dir, request) = stage(LIB, &big);
    run_request(dir.path(), "array-access-big-endian", &request).expect_proof_failed();
}

/// Reading eight bytes through a pointer to seven is undefined behavior, and
/// the access no longer spans exactly the array, so capture refuses the body.
pub(crate) fn refuses_access_longer_than_the_array() {
    let short = LIB.replace("pub fn load(d: &[u8; 8])", "pub fn load(d: &[u8; 7])");
    assert_ne!(short, LIB);
    let (dir, request) = stage(&short, SPEC);
    run_request(dir.path(), "array-access-short", &request)
        .expect_capture_refused(MIXED_REFS_AND_RAW_PTRS);
}

/// Verifies copies of the three NEON load and store helpers of `xxh3` for
/// aarch64, for every valid entry.
pub(crate) fn verifies_neon_array_loads_and_stores() {
    let (dir, request) = stage_neon(NEON_LIB, NEON_SPEC);
    expect_verified(&dir, "neon-array-access-ok", &request, 3);
}

/// A specification with the two `u64` lanes of the load exchanged must fail
/// closed.
pub(crate) fn rejects_swapped_neon_lanes() {
    let swapped =
        NEON_SPEC.replace("u64s (word bs) (word (bs.drop 8))", "u64s (word (bs.drop 8)) (word bs)");
    assert_ne!(swapped, NEON_SPEC);
    let (dir, request) = stage_neon(NEON_LIB, &swapped);
    run_request(dir.path(), "neon-array-access-swapped", &request).expect_proof_failed();
}

/// Loading 16 bytes through a pointer to 15 is undefined behavior, and capture
/// refuses the body, as on x86-64.
pub(crate) fn refuses_neon_access_longer_than_the_array() {
    let short = NEON_LIB.replace("bytes: &[u8; 16]", "bytes: &[u8; 15]");
    assert_ne!(short, NEON_LIB);
    let (dir, request) = stage_neon(&short, NEON_SPEC);
    run_request(dir.path(), "neon-array-access-short", &request)
        .expect_capture_refused(MIXED_REFS_AND_RAW_PTRS);
}
