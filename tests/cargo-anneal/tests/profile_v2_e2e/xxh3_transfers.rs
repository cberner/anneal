// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify the same selected-unit contract on a self-contained fixture and
//! the exact sources pinned by the XXH3 differential example.

use std::{env, fs, path::PathBuf};

use anneal_testkit::VerifyReceipt;
use serde_json::json;
use sha2::{Digest, Sha256};
use tempfile::TempDir;

use crate::common::{run_request, structs_request};

const SPEC: &str = include_str!("../fixtures/xxh3_transfers/Spec.lean.in");
const PROOF: &str = include_str!("../fixtures/xxh3_transfers/Proof.lean.in");
const ROOTS: [&str; 8] = [
    "xxh3::load_bytes_avx2",
    "xxh3::store_bytes_avx2",
    "xxh3::load_u64s_avx2",
    "xxh3::store_u64s_avx2",
    "xxh3::load_bytes_avx512",
    "xxh3::store_bytes_avx512",
    "xxh3::load_u64s_avx512",
    "xxh3::store_u64s_avx512",
];

const NEON_ROOTS: [&str; 3] =
    ["xxh3::load_bytes_neon", "xxh3::load_u64s_neon", "xxh3::store_u64s_neon"];

fn verify(sources: &[(&str, &[u8])], target: &str, roots: &[&str], spec: &str, proof: &str) {
    let dir = TempDir::new().unwrap();
    let rust = dir.path().join("rust");
    let lean = dir.path().join("lean");
    fs::create_dir(&rust).unwrap();
    fs::create_dir(&lean).unwrap();
    for (file, bytes) in sources {
        fs::write(rust.join(file), bytes).unwrap();
    }
    fs::write(lean.join("Spec.lean"), spec).unwrap();
    fs::write(lean.join("Proof.lean"), proof).unwrap();

    let scope = json!({"kind": "selected_unit", "roots": roots});
    let mut request = structs_request(&rust, &lean, "xxh3", scope);
    request["compilation"]["target"] = json!(target);
    request["compilation"]["edition"] = json!("2024");
    request["compilation"]["cfg"] = json!(["feature=\"std\""]);
    request["compilation"]["source_files"] =
        json!(sources.iter().map(|(file, _)| file).collect::<Vec<_>>());
    let ok = run_request(dir.path(), "xxh3-transfers", &request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let VerifyReceipt::Verified(receipt) = &ok.receipt else { unreachable!() };
    assert!(receipt.assumptions.iter().any(|a| {
        a.contains("unaligned access derived from a single integer array reference")
            && a.contains("with an exact span and no pointer escape")
    }));
    for root in roots {
        if root.ends_with("_neon") {
            // NEON is part of the AArch64 target baseline.
            continue;
        }
        let feature = if root.ends_with("avx2") { "avx2" } else { "avx512f" };
        let expected = format!("entry to rust-path-v1::{root} requires CPU support for {feature} ");
        assert!(receipt.assumptions.iter().any(|a| a.starts_with(&expected)), "{expected}");
    }
}

pub(crate) fn fixture() {
    let src = include_bytes!("../fixtures/xxh3_transfers/lib.rs");
    verify(&[("lib.rs", src)], "x86_64-unknown-linux-gnu", &ROOTS, SPEC, PROOF);
}

fn pinned() -> (Vec<u8>, Vec<u8>) {
    let src = PathBuf::from(env::var_os("XXH3_CHECKOUT").expect("set XXH3_CHECKOUT")).join("src");
    let read = |file: &str, digest: &str| {
        let bytes = fs::read(src.join(file)).unwrap();
        assert_eq!(format!("{:x}", Sha256::digest(&bytes)), digest, "{file}");
        bytes
    };
    let lib = read("lib.rs", "097f81b368a72f5d4f4b30692daa3a3ac7c999b33122f72a8fe9344561735607");
    let module =
        read("xxh3.rs", "277bafe5c0f9eb1c4008161d2e60a2d018b8ad012e6d3bf2d7122c6f523cbdee");
    (lib, module)
}

pub(crate) fn pinned_x86() {
    let (lib, module) = pinned();
    verify(
        &[("lib.rs", &lib), ("xxh3.rs", &module)],
        "x86_64-unknown-linux-gnu",
        &ROOTS,
        SPEC,
        PROOF,
    );
}

pub(crate) fn pinned_neon() {
    let (lib, module) = pinned();
    verify(
        &[("lib.rs", &lib), ("xxh3.rs", &module)],
        "aarch64-unknown-linux-gnu",
        &NEON_ROOTS,
        include_str!("../fixtures/xxh3_transfers/NeonSpec.lean.in"),
        include_str!("../fixtures/xxh3_transfers/NeonProof.lean.in"),
    );
}
