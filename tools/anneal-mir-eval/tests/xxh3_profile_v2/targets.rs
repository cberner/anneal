// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Targets with the same captured program as another one.
//!
//! These are the x86_64 targets other than `x86_64-unknown-linux-gnu`, whose
//! captures of the crate equal [`program_json`] except for the target, and
//! s390x, whose capture equals the one for big-endian aarch64 except for the
//! machine that it names. `tests/itree_diff/examples/xxh3.rs` checks this.

use anneal_mir_eval::{CaptureTarget, FaultKind};

use super::{
    faults_and_admission::fault,
    known_answers::{check_all, check_unaligned, entered},
    variants::{AARCH64, AARCH64_BE},
    *,
};

const X86_64_TARGETS: &[(&str, CaptureTarget)] = &[
    ("x86_64-unknown-linux-musl", CaptureTarget::X86_64UnknownLinuxMusl),
    ("x86_64-pc-windows-msvc", CaptureTarget::X86_64PcWindowsMsvc),
    ("x86_64-apple-darwin", CaptureTarget::X86_64AppleDarwin),
];

pub(crate) fn for_target(program: &Value, triple: &str) -> Program {
    let mut json = program.clone();
    json["target"] = json!(triple);
    CaptureInput::from_json_str(&json.to_string()).unwrap().into_program()
}

#[test]
fn every_x86_64_target_dispatches_on_the_detected_features() {
    for &(triple, target) in X86_64_TARGETS {
        let program = for_target(program_json(), triple);
        assert_eq!((program.target, program.target.name()), (target, triple));
        for (detected, backend) in
            [(SCALAR, "generic"), (AVX2, "avx2"), (AVX512, "avx512"), (BOTH, "avx512")]
        {
            check_all(&program, detected);
            for width in ["hash64", "hash128"] {
                let entered = entered(&program, &format!("{width}_with_seed"), detected, 241);
                let backend = format!("rust-path-v1::xxh3::{width}_large_{backend}");
                assert!(entered.contains(&backend), "{triple} {detected:?}: {entered:?}");
            }
        }
    }
}

#[test]
fn no_x86_64_target_runs_neon() {
    for &(triple, _) in X86_64_TARGETS {
        let program = for_target(AARCH64.json(), triple);
        let args = [slice(1, 241), Val::u64(0)];
        let mem = vec![alloc(1, 0, SHARED, &[1; 241])];
        let fault = fault(run_in(&program, "hash64_large_neon", BOTH, &args, mem));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{triple}");
        assert!(fault.reason.contains("needs a CPU"), "{triple}: {}", fault.reason);
    }
}

/// The digests on s390x are the reference ones on both sides of the change to
/// long inputs at 240 bytes, with and without a seed, and wherever the input
/// starts.
#[test]
fn s390x_hashes_inputs_at_any_offset() {
    let triple = "s390x-unknown-linux-gnu";
    let program = for_target(AARCH64_BE.json(), triple);
    let target = CaptureTarget::S390xUnknownLinuxGnu;
    assert_eq!((program.target, program.target.name()), (target, triple));
    check_all(&program, SCALAR);
    check_unaligned(&program, SCALAR);
    for width in ["hash64", "hash128"] {
        for (len, long) in [(240, false), (241, true)] {
            let bodies = entered(&program, &format!("{width}_with_seed"), SCALAR, len);
            let generic = format!("rust-path-v1::xxh3::{width}_large_generic");
            assert_eq!(bodies.contains(&generic), long, "{width} of {len} bytes: {bodies:?}");
        }
    }
}
