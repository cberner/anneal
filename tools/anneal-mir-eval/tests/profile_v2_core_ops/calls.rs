// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Calls between two captured bodies: which references may cross in either
//! direction, and what a panic of the callee does under each unwind action.

use super::*;

fn ret() -> Value {
    json!({ "kind": "ret" })
}

/// `dst = body_1(args..) -> [return: target, unwind]`.
fn call_body(args: &[Value], dst: usize, target: usize, unwind: Value) -> Value {
    json!({
        "kind": "call", "callee": 1, "args": args, "dst": dst, "target": target, "unwind": unwind,
    })
}

fn borrow(mutability: &str, local: usize) -> Value {
    let place = json!({ "local": local, "projection": [] });
    json!({ "kind": "ref", "mutability": mutability, "place": place })
}

/// `*local = value` for a `local` that points to a `u8`.
fn store(local: usize, value: u64) -> Value {
    json!({
        "kind": "assign_place",
        "place": { "local": local, "projection": [{ "kind": "deref" }] },
        "value": usage(constant(&U8, value)),
    })
}

/// A reference argument is checked when the callee is entered, although the
/// callee never reads through it.
#[test]
fn dangling_reference_arguments_are_undefined() {
    let byte_ref = reference(SHARED, U8);
    let storage = |kind: &str| json!({ "kind": kind, "local": 3 });
    let callee = body(1, &[Ty::Unit, byte_ref.clone()], &[block(&[], ret())]);
    let pass = |dies_early: bool| {
        // `_3` holds the byte, and `_2` points to it.
        let mut stmts =
            vec![storage("storage_live"), assign(3, usage(cp(1))), assign(2, borrow("shared", 3))];
        if dies_early {
            stmts.push(storage("storage_dead"));
        }
        let call = call_body(&[mv(2)], 0, 1, json!("continue"));
        let blocks = [block(&stmts, call), block(&[], ret())];
        let caller = body(1, &[Ty::Unit, U8, byte_ref.clone(), U8], &blocks);
        run_program(&program(&[caller, callee.clone()]), &[Val::u8(5)], &[]).0
    };
    assert_eq!(pass(false), Returned(Val::Unit));
    assert_eq!(pass(true), Undefined(Some(UbClass::InvalidReferenceProduced)));
}

/// The locals of the callee are gone when the caller receives its result,
/// although the caller never uses it.
#[test]
fn a_callee_cannot_return_a_reference_to_its_own_local() {
    let byte_ref = reference(SHARED, U8);
    let tys = [byte_ref.clone(), byte_ref.clone(), U8];
    let receive = |stmts: &[Value]| {
        let call = call_body(&[mv(1)], 2, 1, json!("continue"));
        let caller = body(
            1,
            &[Ty::Unit, byte_ref.clone(), byte_ref.clone()],
            &[block(&[], call), block(&[], ret())],
        );
        let callee = body(1, &tys, &[block(stmts, ret())]);
        run_program(&program(&[caller, callee]), &[ptr(1, 2)], &[alloc(1, MUT, &[1, 2, 3])]).0
    };
    assert_eq!(receive(&[assign(0, usage(mv(1)))]), Returned(Val::Unit));
    let local = [assign(2, usage(constant(&U8, 3))), assign(0, borrow("shared", 2))];
    assert_eq!(receive(&local), Undefined(Some(UbClass::InvalidReferenceProduced)));
}

/// Two `&mut` that overlap may not enter a callee together, nor leave it.
#[test]
fn overlapping_mutable_references_cannot_cross_a_call() {
    let byte_ref = reference(MUT, U8);
    let both = tuple(&[byte_ref.clone(), byte_ref.clone()]);
    let element = |local: usize, offset: u64| {
        let place = json!({
            "local": 1,
            "projection": [
                { "kind": "deref" },
                { "kind": "constant_index", "offset": offset, "min_length": 4, "from_end": false },
            ],
        });
        assign(local, json!({ "kind": "ref", "mutability": "mut", "place": place }))
    };
    let bytes = reference(MUT, array(U8, 4));
    let mem = [alloc(1, MUT, &[1, 2, 3, 4])];

    let two = body(2, &[Ty::Unit, byte_ref.clone(), byte_ref.clone()], &[block(&[], ret())]);
    let enter = |a, b| {
        let tys = [Ty::Unit, bytes.clone(), byte_ref.clone(), byte_ref.clone()];
        let call = call_body(&[mv(2), mv(3)], 0, 1, json!("continue"));
        let blocks = [block(&[element(2, a), element(3, b)], call), block(&[], ret())];
        run_program(&program(&[body(1, &tys, &blocks), two.clone()]), &[ptr(1, 0)], &mem).0
    };
    assert_eq!(enter(0, 1), Returned(Val::Unit));
    assert_eq!(enter(1, 1), Undefined(Some(UbClass::InvalidReferenceProduced)));

    let leave = |a, b| {
        let pair = json!({ "kind": "aggregate_tuple", "fields": [mv(2), mv(3)] });
        let tys = [both.clone(), bytes.clone(), byte_ref.clone(), byte_ref.clone()];
        let callee =
            body(1, &tys, &[block(&[element(2, a), element(3, b), assign(0, pair)], ret())]);
        let blocks = [block(&[], call_body(&[mv(1)], 2, 1, json!("continue"))), block(&[], ret())];
        let caller = body(1, &[Ty::Unit, bytes.clone(), both.clone()], &blocks);
        run_program(&program(&[caller, callee]), &[ptr(1, 0)], &mem).0
    };
    assert_eq!(leave(0, 1), Returned(Val::Unit));
    assert_eq!(leave(1, 1), Undefined(Some(UbClass::OverlappingMutRefsReturned)));
}

/// `f(p, x)` calls `g(p, x)`, which writes 7 through `p` and divides by `x`.
/// The panic of `g` for `x == 0` leaves its frame and does to `f` what the
/// call's `unwind` says. Block 2 of `f` writes 9. As a cleanup block it then
/// resumes the unwinding, and as an ordinary block it returns.
fn panicking_callee(unwind: &Value, cleanup: bool) -> Value {
    let byte_ref = reference(MUT, U8);
    let is_zero = json!({ "kind": "binary", "op": "eq", "left": cp(2), "right": constant(&U8, 0) });
    let assertion = json!({
        "kind": "assert",
        "cond": mv(3),
        "expected": false,
        "msg": { "kind": "div_by_zero" },
        "target": 1,
        "unwind": "continue",
    });
    let callee = body(
        2,
        &[Ty::Unit, byte_ref.clone(), U8, Ty::Bool],
        &[block(&[store(1, 7), assign(3, is_zero)], assertion), block(&[], ret())],
    );
    let end = if cleanup { json!({ "kind": "unwind_resume" }) } else { ret() };
    let mut handler = block(&[store(1, 9)], end);
    handler["cleanup"] = json!(cleanup);
    let reborrow = json!({
        "kind": "ref",
        "mutability": "mut",
        "place": { "local": 1, "projection": [{ "kind": "deref" }] },
    });
    let call = call_body(&[mv(3), cp(2)], 0, 1, unwind.clone());
    let blocks = [block(&[assign(3, reborrow)], call), block(&[], ret()), handler];
    program(&[body(2, &[Ty::Unit, byte_ref.clone(), U8, byte_ref], &blocks), callee])
}

#[test]
fn a_callee_panic_follows_the_unwind_action_of_the_call() {
    let run_with = |program: &Value, x| {
        let (got, mem) = run_program(program, &[ptr(1, 0), Val::u8(x)], &[alloc(1, MUT, &[1])]);
        (got, mem[0].bytes[0])
    };
    let byte = |byte| AllocByte::Init { byte, prov: None };
    let cleanup = json!({ "kind": "cleanup", "block": 2 });
    let undefined = Undefined(None);
    for (unwind, is_cleanup, want) in [
        (json!("continue"), true, (Unwound, byte(7))),
        (cleanup.clone(), true, (Unwound, byte(9))),
        (cleanup.clone(), false, (Unsupported, byte(1))),
        (json!("terminate"), true, (Aborted, byte(7))),
        (json!("unreachable"), true, (undefined, byte(1))),
    ] {
        let program = panicking_callee(&unwind, is_cleanup);
        assert_eq!(run_with(&program, 0), want, "{unwind}, cleanup block: {is_cleanup}");
        // Without a panic the unwind action does not matter.
        assert_eq!(run_with(&program, 1), (Returned(Val::Unit), byte(7)), "{unwind}");
    }

    // Under `panic = "abort"` the panic ends the run in the callee, and a call
    // with a cleanup edge is not modeled at all.
    for (unwind, panic, no_panic) in [
        (json!("continue"), (Aborted, byte(7)), (Returned(Val::Unit), byte(7))),
        (cleanup, (Unsupported, byte(1)), (Unsupported, byte(1))),
    ] {
        let mut program = panicking_callee(&unwind, true);
        program["panic"] = json!("abort");
        assert_eq!(run_with(&program, 0), panic, "{unwind}");
        assert_eq!(run_with(&program, 1), no_panic, "{unwind}");
    }
}
