// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The crate for the other aarch64 targets that enable NEON.
//!
//! Their captures equal the one for `aarch64-unknown-linux-gnu` except for the
//! target, which `tests/itree_diff/examples/xxh3.rs` checks. The fixture for
//! that target therefore stands for all of them.

use anneal_mir_eval::{CaptureTarget, FaultKind};

use super::{
    faults_and_admission::fault,
    known_answers::{check_all, entered},
    targets::for_target,
    variants::AARCH64,
    *,
};

const TARGETS: [(&str, CaptureTarget); 3] = [
    ("aarch64-linux-android", CaptureTarget::Aarch64LinuxAndroid),
    ("aarch64-apple-darwin", CaptureTarget::Aarch64AppleDarwin),
    ("aarch64-pc-windows-msvc", CaptureTarget::Aarch64PcWindowsMsvc),
];

#[test]
fn each_target_hashes_with_neon() {
    for (triple, target) in TARGETS {
        let program = for_target(AARCH64.json(), triple);
        assert_eq!((program.target, target.name()), (target, triple));
        check_all(&program, SCALAR);
        for width in ["hash64", "hash128"] {
            let bodies = entered(&program, &format!("{width}_with_seed"), SCALAR, 241);
            let entered =
                |isa| bodies.contains(&format!("rust-path-v1::xxh3::{width}_large_{isa}"));
            assert!(entered("neon") && !entered("generic"), "{triple}: {bodies:?}");
        }
    }
}

/// `Trusted.MirSemantics.targetMachineAdmittedV2`: none of them can use an x86
/// intrinsic.
#[test]
fn no_target_has_x86_parts() {
    for (triple, _) in TARGETS {
        let program = for_target(program_json(), triple);
        let mem = vec![alloc(1, 0, SHARED, &[1; 32])];
        let fault = fault(run_in(&program, "load_bytes_avx2", BOTH, &[thin(1)], mem));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{triple}");
        assert!(fault.reason.contains("needs a CPU"), "{triple}: {}", fault.reason);
    }
}
