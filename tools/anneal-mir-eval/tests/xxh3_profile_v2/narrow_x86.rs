// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The x86 targets with 32-bit pointers, which have the same vector
//! instructions as x86_64.

use anneal_mir_eval::{CaptureTarget, FaultKind, UbClass};

use super::{
    faults_and_admission::{assert_undefined, fault},
    known_answers::{check_all, entered},
    variants::{AARCH64, I686, Variant, X32},
    *,
};

/// The capture for each of them, and the base-2 logarithm of the alignment that
/// the target gives `u64`.
const TARGETS: &[(&Variant, CaptureTarget, u32)] = &[
    (&I686, CaptureTarget::I686UnknownLinuxGnu, 2),
    (&X32, CaptureTarget::X86_64UnknownLinuxGnux32, 3),
];

#[test]
fn every_narrow_x86_target_dispatches_on_the_detected_features() {
    for &(variant, target, _) in TARGETS {
        let program = variant.program();
        assert_eq!((program.target, program.pointer_width_bits), (target, 32));
        for (detected, backend) in
            [(SCALAR, "generic"), (AVX2, "avx2"), (AVX512, "avx512"), (BOTH, "avx512")]
        {
            check_all(program, detected);
            for width in ["hash64", "hash128"] {
                let entered = entered(program, &format!("{width}_with_seed"), detected, 241);
                let backend = format!("rust-path-v1::xxh3::{width}_large_{backend}");
                assert!(entered.contains(&backend), "{target:?} {detected:?}: {entered:?}");
            }
        }
    }
}

/// A reference to `u64` words needs the alignment that the target gives them.
/// The vector instructions need none.
#[test]
fn word_transfers_need_the_alignment_of_the_target() {
    let words: Vec<u64> = (1..=8).map(|i| 0x0102_0304_0506_0708_u64.wrapping_mul(i)).collect();
    let mut targets = vec![(program(), 3)];
    targets.extend(TARGETS.iter().map(|&(variant, _, align)| (variant.program(), align)));
    for (program, align) in targets {
        for (isa, lanes) in [("avx2", 4), ("avx512", 8)] {
            let (words, context) = (&words[..lanes], format!("{:?} {isa}", program.target));
            let load = |align| {
                let source = vec![alloc(1, align, SHARED, &u64s(words))];
                run_in(program, &format!("load_u64s_{isa}"), SCALAR, &[thin(1)], source)
            };
            let store = |align| {
                let target = vec![alloc(1, align, MUT, &vec![0xaa; lanes * 8])];
                let args = [thin(1), vector(words)];
                run_in(program, &format!("store_u64s_{isa}"), SCALAR, &args, target)
            };
            assert_eq!(returned(load(align)).0, vector(words), "{context}");
            let after = returned(store(align)).1;
            assert_eq!(after, [alloc(1, align, MUT, &u64s(words))], "{context}");
            assert_undefined(load(align - 1), UbClass::EntryInvalidRefArg, &context);
            assert_undefined(store(align - 1), UbClass::EntryInvalidRefArg, &context);
        }
    }
}

#[test]
fn no_narrow_x86_target_runs_neon() {
    for &(_, target, _) in TARGETS {
        let mut json = AARCH64.json().clone();
        json["target"] = json!(target.name());
        json["pointer_width_bits"] = json!(32);
        let program = CaptureInput::from_json_str(&json.to_string()).unwrap().into_program();
        let args = [slice(1, 241), Val::u64(0)];
        let mem = vec![alloc(1, 0, SHARED, &[1; 241])];
        let fault = fault(run_in(&program, "hash64_large_neon", BOTH, &args, mem));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{target:?}");
        assert!(fault.reason.contains("needs a CPU"), "{target:?}: {}", fault.reason);
    }
}
