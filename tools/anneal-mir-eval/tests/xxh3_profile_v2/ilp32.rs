// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The capture for `aarch64-unknown-linux-gnu_ilp32`, which has NEON and 32-bit
//! pointers.

use anneal_mir_eval::{CaptureTarget, FaultKind, UbClass};

use super::{
    faults_and_admission::{assert_undefined, fault},
    known_answers::{check_all, entered},
    variants::{I686, ILP32},
    *,
};

/// The answers of the x86 detectors do not matter to this program.
#[test]
fn ilp32_hashes_more_than_240_bytes_with_neon() {
    let program = ILP32.program();
    let target = CaptureTarget::Aarch64UnknownLinuxGnuIlp32;
    assert_eq!((program.target, program.pointer_width_bits), (target, 32));
    check_all(program, SCALAR);
    for width in ["hash64", "hash128"] {
        for (len, neon) in [(240, false), (241, true)] {
            let bodies = entered(program, &format!("{width}_with_seed"), BOTH, len);
            let entered =
                |isa| bodies.contains(&format!("rust-path-v1::xxh3::{width}_large_{isa}"));
            assert_eq!(entered("neon"), neon, "{len}: {bodies:?}");
            assert!(!entered("generic"), "{len}: {bodies:?}");
        }
    }
}

/// The transfers of two words and of 16 bytes, at an offset that is no multiple
/// of 16.
#[test]
fn ilp32_moves_two_words_at_the_alignment_of_a_word() {
    let program = ILP32.program();
    let words = [1, 0x0102_0304_0506_0708, u64::MAX, 7];
    let at =
        |offset_bytes| Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes, width: IntWidth::Isize });
    let pair = Val::Array(words[1..3].iter().map(|word| Val::u64(*word)).collect());
    let source = vec![alloc(1, 3, SHARED, &u64s(&words))];
    let load = |arg| run_in(program, "load_u64s_neon", SCALAR, &[arg], source.clone());
    assert_eq!(returned(load(at(8))), (pair.clone(), source.clone()));
    assert_undefined(load(at(4)), UbClass::EntryInvalidRefArg, "between two words");
    assert_undefined(load(at(24)), UbClass::EntryInvalidRefArg, "past the last word");

    let store = |arg| {
        let target = vec![alloc(1, 3, MUT, &u64s(&[9; 4]))];
        run_in(program, "store_u64s_neon", SCALAR, &[arg, pair.clone()], target)
    };
    let after = vec![alloc(1, 3, MUT, &u64s(&[9, words[1], words[2], 9]))];
    assert_eq!(returned(store(at(8))), (Val::Unit, after));
    assert_undefined(store(at(4)), UbClass::EntryInvalidRefArg, "between two words");

    let bytes: Vec<u8> = (0..20).collect();
    let source = vec![alloc(1, 0, SHARED, &bytes)];
    let load = run_in(program, "load_bytes_neon", SCALAR, &[at(3)], source.clone());
    let loaded = Val::Array(bytes[3..19].iter().map(|byte| Val::u8(*byte)).collect());
    assert_eq!(returned(load), (loaded, source));
}

#[test]
fn ilp32_has_no_x86_parts() {
    let mut json = I686.json().clone();
    json["target"] = json!("aarch64-unknown-linux-gnu_ilp32");
    let program = CaptureInput::from_json_str(&json.to_string()).unwrap().into_program();
    for (name, args, len) in [
        ("load_bytes_avx2", vec![thin(1)], 32),
        ("hash64_with_seed", vec![slice(1, 4), Val::u64(0)], 4),
    ] {
        let mem = vec![alloc(1, 0, SHARED, &vec![1; len])];
        let fault = fault(run_in(&program, name, BOTH, &args, mem));
        assert_eq!(fault.kind, FaultKind::Unsupported, "{name}");
        assert!(fault.reason.contains("needs a CPU"), "{name}: {}", fault.reason);
    }
}
