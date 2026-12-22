// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Runs that do not return: undefined behavior, constructs without a model,
//! panics, and calls that lack a target feature. Each kind stays distinct.

use anneal_mir_eval::{FaultDetail, FaultKind, UbClass};

use super::*;

/// The program with one body replaced by an edited copy.
fn edited(name: &str, edit: impl FnOnce(&mut Value)) -> Program {
    let mut json = program_json().clone();
    edit(&mut json["bodies"][body_id(name)]);
    CaptureInput::from_json_str(&json.to_string()).unwrap().into_program()
}

/// Replace every occurrence of `from` in `value`, and require at least one.
fn replace(value: &mut Value, from: &Value, to: &Value) {
    fn go(value: &mut Value, from: &Value, to: &Value) -> usize {
        if value == from {
            *value = to.clone();
            return 1;
        }
        match value {
            Value::Array(items) => items.iter_mut().map(|v| go(v, from, to)).sum(),
            Value::Object(object) => object.values_mut().map(|v| go(v, from, to)).sum(),
            _ => 0,
        }
    }
    assert_ne!(go(value, from, to), 0, "no {from} to replace");
}

#[track_caller]
fn fault(outcome: Outcome) -> FaultDetail {
    match outcome {
        Outcome::Fault(fault) => fault,
        other => panic!("expected a fault, got {other:?}"),
    }
}

#[track_caller]
fn assert_unsupported(outcome: Outcome, context: &str) {
    let fault = fault(outcome);
    assert_eq!((fault.kind, fault.ub_class), (FaultKind::Unsupported, None), "{context}");
}

#[track_caller]
fn assert_undefined(outcome: Outcome, class: UbClass, context: &str) {
    let fault = fault(outcome);
    let got = (fault.kind, fault.ub_class);
    assert_eq!(got, (FaultKind::Undefined, Some(class)), "{context}: {}", fault.reason);
}

#[track_caller]
fn assert_unwinds(outcome: Outcome, mem: &[Allocation], context: &str) {
    match outcome {
        Outcome::Returned(TerminalOut::Unwound { caller_mem }) => {
            assert_eq!(caller_mem.allocations, mem, "{context}");
        }
        other => panic!("{context}: expected an unwind, got {other:?}"),
    }
}

/// A `&[u8; 32]` argument must be backed by 32 live, initialized bytes.
#[test]
fn invalid_array_references_are_undefined() {
    let load = |arg: Val, mem: Vec<Allocation>| run("load_bytes_avx2", SCALAR, &[arg], mem);
    let bytes = alloc(1, 0, SHARED, &[3; 32]);
    let null = PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize };
    let interior = PtrVal { alloc_id: Some(1), offset_bytes: 1, width: IntWidth::Isize };
    let mut freed = bytes.clone();
    freed.live = false;
    let mut hole = bytes.clone();
    hole.bytes[31] = AllocByte::Uninit;

    returned(load(thin(1), vec![bytes.clone()]));
    for (arg, mem, context) in [
        (Val::Ptr(null), vec![], "null"),
        (thin(9), vec![bytes.clone()], "unknown allocation"),
        (thin(1), vec![freed], "freed allocation"),
        (Val::Ptr(interior), vec![bytes], "one byte short"),
        (thin(1), vec![hole], "uninitialized last byte"),
    ] {
        assert_undefined(load(arg, mem), UbClass::EntryInvalidRefArg, context);
    }
}

#[test]
fn misaligned_and_immutable_targets_are_undefined() {
    let lanes = vector(&[1, 2, 3, 4]);
    let store = |mem| run("store_u64s_avx2", SCALAR, &[thin(1), lanes.clone()], vec![mem]);
    returned(store(alloc(1, 3, MUT, &[0; 32])));
    for (target, context) in [
        (alloc(1, 2, MUT, &[0; 32]), "a 4-aligned `&mut [u64; 4]`"),
        (alloc(1, 3, SHARED, &[0; 32]), "`&mut` to immutable memory"),
    ] {
        assert_undefined(store(target), UbClass::EntryInvalidRefArg, context);
    }
}

#[test]
fn uninitialized_input_is_undefined_for_both_widths() {
    let mut input = alloc(1, 0, SHARED, &[1; 20]);
    input.bytes[19] = AllocByte::Uninit;
    for name in ["hash64_with_seed", "hash128_with_seed"] {
        let args = [slice(1, 20), Val::u64(0)];
        let outcome = run(name, SCALAR, &args, vec![input.clone()]);
        assert_undefined(outcome, UbClass::EntryInvalidRefArg, name);
    }
}

/// The one body shape that may read marked bytes as integer lanes is narrow. A
/// body of the same shape that returns an integer may not.
#[test]
fn marked_bytes_are_unsupported_outside_the_vector_loads() {
    let u64_ty = json!({ "kind": "int", "signed": false, "width": "i64" });
    let program = edited("load_bytes_avx2", |body| {
        let vector_ty = body["local_tys"][0].clone();
        replace(body, &vector_ty, &u64_ty);
        replace(body, &json!(32), &json!(8));
    });
    let load = |mark| {
        let mut bytes = init(&[0; 7]);
        bytes.push(AllocByte::Init { byte: 7, prov: mark });
        let input =
            Allocation { alloc_id: 1, align_log2: 0, mutability: SHARED, bytes, live: true };
        run_in(&program, "load_bytes_avx2", SCALAR, &[thin(1)], vec![input])
    };
    assert_eq!(returned(load(None)).0, Val::u64(0x0700_0000_0000_0000));
    assert_unsupported(load(Some(1)), "a marked byte read as a u64");
}

/// References and raw pointers mix only in the closed load and store bodies.
#[test]
fn other_mixes_of_references_and_raw_pointers_are_unsupported() {
    let program = edited("load_bytes_avx2", |body| {
        let blocks = body["blocks"].as_array_mut().unwrap();
        blocks[3]["statements"].as_array_mut().unwrap().push(json!({ "kind": "nop" }));
    });
    let mem = vec![alloc(1, 0, SHARED, &[3; 32])];
    let outcome = run_in(&program, "load_bytes_avx2", SCALAR, &[thin(1)], mem);
    assert_unsupported(outcome, "an extra statement in the load");
}

/// Edit the callee that every input of 17 to 128 bytes reaches, and run a
/// public hash on an input that reaches it and on one that does not.
fn with_edited_mix16(edit: impl FnOnce(&mut Value)) -> [Outcome; 2] {
    let program = edited("mix16", edit);
    [17, 16].map(|len| {
        let args = [slice(1, len), Val::u64(0)];
        let mem = vec![alloc(1, 0, SHARED, &vec![1; len])];
        run_in(&program, "hash64_with_seed", SCALAR, &args, mem)
    })
}

/// Undefined behavior in a callee and a construct without a model both end the
/// run, as faults of different kinds, but only a run that gets there.
#[test]
fn callee_faults_keep_their_kind() {
    let first_statements = |body: &mut Value, stmt: Value| {
        body["blocks"][0]["statements"].as_array_mut().unwrap().insert(0, stmt);
    };

    let [reached, avoided] = with_edited_mix16(|body| {
        first_statements(body, json!({ "kind": "storage_dead", "local": 3 }));
    });
    assert_undefined(reached, UbClass::DeadLocalAccess, "the seed is dead");
    returned(avoided);

    let [reached, avoided] = with_edited_mix16(|body| {
        let term = &mut body["blocks"][0]["terminator"];
        term["kind"] = json!("core_call");
        term["op"] = json!({ "kind": "spin_loop" });
        term["args"] = json!([]);
        term["dst"] = json!({ "local": 0, "projection": [] });
        term.as_object_mut().unwrap().remove("callee");
    });
    assert_unsupported(reached, "a core call without a model");
    returned(avoided);
}

/// Safe Rust fails by panicking. The unwind passes through every frame and is
/// neither undefined nor unsupported.
#[test]
fn short_slices_unwind_through_the_callers() {
    let secret = alloc(2, 0, SHARED, &[9; 40]);
    let input = |len: usize| alloc(1, 0, SHARED, &vec![1; len]);
    let cases = [
        ("get_u64", vec![slice(1, 15), usize_val(1)], vec![input(15)]),
        ("secret_window", vec![slice(1, 80), usize_val(17)], vec![input(80)]),
        ("secret_window", vec![slice(1, 80), usize_val(81)], vec![input(80)]),
        (
            "hash64_9to16",
            vec![slice(1, 16), slice(2, 40), Val::u64(0)],
            vec![input(16), secret.clone()],
        ),
        (
            "hash128_0to240",
            vec![slice(1, 200), slice(2, 40), Val::u64(0)],
            vec![input(200), secret],
        ),
    ];
    for (name, args, mem) in cases {
        assert_unwinds(run(name, SCALAR, &args, mem.clone()), &mem, name);

        let mut abort = program().clone();
        abort.panic = PanicStrategy::Abort;
        match run_in(&abort, name, SCALAR, &args, mem.clone()) {
            Outcome::Aborted { caller_mem } => assert_eq!(caller_mem.allocations, mem, "{name}"),
            other => panic!("{name}: expected an abort, got {other:?}"),
        }
    }
}

#[test]
fn a_run_without_fuel_is_not_a_result() {
    let mem = CallerMemory { allocations: vec![alloc(1, 0, SHARED, &[1; 64])] };
    let args = [slice(1, 64), Val::u64(0)];
    let config = config(program(), SCALAR);
    let id = body_id("hash64_with_seed");
    let trace = eval_body_with_caller_mem(program(), id, &args, mem, 100, &config);
    assert_eq!((trace.outcome, trace.steps_executed), (Outcome::OutOfFuel, 100));
}

/// Whether a public hash may run with `body` edited. The check is static, so
/// it covers calls that the run would not reach.
fn hash64_admitted(name: &str, edit: impl FnOnce(&mut Value)) -> bool {
    let program = edited(name, edit);
    let mem = vec![alloc(1, 0, SHARED, &[1; 4])];
    let args = [slice(1, 4), Val::u64(0)];
    match run_in(&program, "hash64_with_seed", BOTH, &args, mem) {
        Outcome::Returned(_) => true,
        outcome => {
            let fault = fault(outcome);
            assert_eq!(fault.kind, FaultKind::Unsupported);
            assert!(fault.reason.contains("target feature"), "{}", fault.reason);
            false
        }
    }
}

/// `hash64_with_seed` switches on the two detectors in blocks 6 to 14. Its
/// calls of the AVX-512 and AVX2 backends are in blocks 8 and 14.
#[test]
fn backend_calls_need_a_detected_or_declared_feature() {
    let public = "hash64_with_seed";
    assert!(hash64_admitted(public, |_| ()));

    // The answers of the detectors are swapped.
    let wide = json!({ "kind": "x86_detect", "avx512f": true });
    let narrow = json!({ "kind": "x86_detect", "avx512f": false });
    assert!(!hash64_admitted(public, |body| replace(body, &wide, &narrow)));
    assert!(!hash64_admitted(public, |body| replace(body, &narrow, &wide)));

    // The backend is on the false edge.
    let swap_edges = |block: usize| {
        move |body: &mut Value| {
            let term = &mut body["blocks"][block]["terminator"];
            assert_eq!(term["targets"][0][0], "0");
            let yes = term["otherwise"].take();
            term["otherwise"] = term["targets"][0][1].take();
            term["targets"][0][1] = yes;
        }
    };
    assert!(!hash64_admitted(public, swap_edges(7)));
    assert!(!hash64_admitted(public, swap_edges(13)));

    // A second way into the backend bypasses the detector.
    assert!(!hash64_admitted(public, |body| {
        body["blocks"][0]["terminator"]["target"] = json!(8);
    }));

    // A caller with the feature needs no detector.
    assert!(hash64_admitted(public, |body| {
        body["target_feature"] = json!("avx512f");
        replace(body, &wide, &narrow);
    }));

    // The AVX2 detector does not vouch for AVX-512F.
    let set = |feature: Value| move |body: &mut Value| body["target_feature"] = feature;
    assert!(!hash64_admitted("hash64_large_avx2", set(json!("avx512f"))));

    // A backend must itself declare what its kernels need, and AVX-512F
    // implies AVX2.
    assert!(!hash64_admitted("hash64_large_avx512", set(json!("avx2"))));
    assert!(!hash64_admitted("hash64_large_avx2", set(Value::Null)));
    assert!(hash64_admitted("load_bytes_avx512", set(json!("avx2"))));
    assert!(!hash64_admitted("hash64_large_generic", |body| {
        let generic = json!(body_id("accumulate_stripe_generic"));
        replace(body, &generic, &json!(body_id("accumulate_stripe_avx2")));
    }));
}
