// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Calls that reach a captured body in another way than by its name: `!=`
//! through `eq`, the comparison and clone wrappers of `core`, function
//! pointers, and trait objects.

use anneal_mir_eval::TargetLayout;

use super::{
    targets::{Target, on_each_target},
    *,
};

fn ret() -> Value {
    json!({ "kind": "ret" })
}

fn deref_place(local: usize) -> Value {
    copy_place(local, &[json!({ "kind": "deref" })])
}

/// The program `f(args..) { call }`, whose call returns to a block that
/// returns, and the callee body 1.
fn calling(ret_ty: &Ty, args: &[Ty], call: Value, callee: Value) -> Value {
    let mut locals = vec![ret_ty.clone()];
    locals.extend_from_slice(args);
    program(&[body(args.len(), &locals, &[block(&[], call), block(&[], ret())]), callee])
}

fn call(kind: &str, fields: Value, args: usize) -> Value {
    let operands: Vec<Value> = (1..=args).map(mv).collect();
    let mut call = json!({
        "kind": kind, "args": operands, "dst": 0, "target": 1, "unwind": "continue",
    });
    call.as_object_mut().unwrap().extend(fields.as_object().unwrap().clone());
    call
}

/// `fn eq(a: &u8, b: &u8) -> bool { *a == *b }`.
fn eq_body() -> Value {
    let byte_ref = reference(SHARED, U8);
    let same = json!({
        "kind": "binary", "op": "eq", "left": deref_place(1), "right": deref_place(2),
    });
    body(2, &[Ty::Bool, byte_ref.clone(), byte_ref], &[block(&[assign(0, same)], ret())])
}

#[test]
fn not_equal_negates_the_equality_of_the_callee() {
    on_each_target(|on| {
        let byte_ref = reference(SHARED, U8);
        let call = call("call_ne", json!({ "eq_callee": 1 }), 2);
        let program = calling(&Ty::Bool, &[byte_ref.clone(), byte_ref], call, eq_body());
        let differ = |a, b| on.run(program.clone(), &[ptr(1, a), ptr(1, b)], &on.memory()).0;
        assert_eq!(differ(0, 1), Returned(Val::Bool(true)));
        assert_eq!(differ(1, 1), Returned(Val::Bool(false)));
    });
}

/// `&a == &b` compares `a` with `b`. The caller holds references to
/// references, which a signature may not have.
#[test]
fn comparing_references_compares_what_they_point_to() {
    on_each_target(compare_through_references);
}

fn compare_through_references(on: Target) {
    let byte_ref = reference(SHARED, U8);
    let outer = reference(SHARED, byte_ref.clone());
    let borrow = |dst, src| {
        let place = json!({ "local": src, "projection": [] });
        assign(dst, json!({ "kind": "ref", "mutability": "shared", "place": place }))
    };
    for negate in [false, true] {
        let via = json!({ "kind": "ref_partial_eq", "negate": negate });
        let mut call = call("call_via", json!({ "via": via, "callee": 1 }), 0);
        call["args"] = json!([mv(3), mv(4)]);
        let locals = [Ty::Bool, byte_ref.clone(), byte_ref.clone(), outer.clone(), outer.clone()];
        let blocks = [block(&[borrow(3, 1), borrow(4, 2)], call), block(&[], ret())];
        let program = program(&[body(2, &locals, &blocks), eq_body()]);
        let compare = |a, b| on.run(program.clone(), &[ptr(1, a), ptr(1, b)], &on.memory()).0;
        assert_eq!(compare(2, 2), Returned(Val::Bool(!negate)));
        assert_eq!(compare(2, 3), Returned(Val::Bool(negate)));
    }
}

/// `<`, `<=`, `>` and `>=` from a `partial_cmp` that returns a constant.
#[test]
fn ordering_operators_read_the_result_of_partial_cmp() {
    on_each_target(ordering_operators);
}

fn ordering_operators(on: Target) {
    use anneal_mir_eval::OrderingVal::{Equal, Greater, Less};
    let byte_ref = reference(SHARED, U8);
    let variants = [strukt(201, 2, 0, &[]), strukt(202, 2, 0, &[(1, Ty::Ordering)])];
    let maybe_ordering = tagged(200, 2, 0, &variants);
    let outcomes = [None, Some(Less), Some(Equal), Some(Greater)];
    for (greater, or_equal, want) in [
        (false, false, [false, true, false, false]),
        (false, true, [false, true, true, false]),
        (true, false, [false, false, false, true]),
        (true, true, [false, false, true, true]),
    ] {
        for (outcome, want) in outcomes.into_iter().zip(want) {
            let tag = |ord| match ord {
                Less => 255,
                Equal => 0,
                Greater => 1,
            };
            let ordering =
                json!({ "kind": "aggregate_ordering", "tag_bits": outcome.map_or(0, tag) });
            let fields = if outcome.is_some() { json!([mv(3)]) } else { json!([]) };
            let value = json!({
                "kind": "aggregate_adt_enum", "ty": maybe_ordering,
                "variant_idx": usize::from(outcome.is_some()), "fields": fields,
            });
            let locals = [maybe_ordering.clone(), byte_ref.clone(), byte_ref.clone(), Ty::Ordering];
            let stmts = [assign(3, ordering), assign(0, value)];
            let callee = body(2, &locals, &[block(&stmts, ret())]);
            let via = json!({ "kind": "partial_ord", "greater": greater, "or_equal": or_equal });
            let call = call("call_via", json!({ "via": via, "callee": 1 }), 2);
            let program = calling(&Ty::Bool, &[byte_ref.clone(), byte_ref.clone()], call, callee);
            let got = on.run(program, &[ptr(1, 0), ptr(1, 1)], &on.memory()).0;
            assert_eq!(got, Returned(Val::Bool(want)), "{outcome:?} {greater} {or_equal}");
        }
    }
}

/// Both branches move the lease. Only true runs the closure.
#[test]
fn bool_then_checks_the_guard_and_wraps_the_callback_result() {
    on_each_target(|on| {
        use super::schema_walk::{opaque_handle, variant};
        let lease = reference(SHARED, opaque_handle());
        let env = targets::word_struct(309, 3, &[(0, lease), (1, range(USIZE))]);
        let empty = strukt(310, 2, 0, &[]);
        let full = strukt(311, 2, 0, &[(1, Ty::Bool)]);
        let dst = tagged(312, 2, 0, &[empty, full]);
        let result = assign(0, usage(constant(&Ty::Bool, 1)));
        let callee = body(1, &[Ty::Bool, env.clone()], &[block(&[result], ret())]);
        let call = call("call_via", json!({ "via": { "kind": "bool_then" }, "callee": 1 }), 2);
        let program = calling(&dst, &[Ty::Bool, env], call, callee);
        let run = |flag, id| {
            let captured = Val::Tuple(vec![ptr(id, 0), Val::range(1, 3)]);
            on.run(program.clone(), &[Val::Bool(flag), captured], &on.memory()).0
        };
        assert_eq!(run(false, 1), Returned(variant(0, &[])));
        assert_eq!(run(true, 1), Returned(variant(1, &[Val::Bool(true)])));
        for flag in [false, true] {
            assert!(matches!(run(flag, 99), Undefined(_)));
        }
    });
}

/// `Option::map_or` calls the empty closure only on `Some(header)`.
#[test]
fn option_map_or_selects_the_default_or_calls_the_closure() {
    on_each_target(|on| {
        let header = strukt(300, 8, 3, &[(0, U64)]);
        let variants = [strukt(301, 16, 3, &[]), strukt(302, 16, 3, &[(8, header.clone())])];
        let maybe = tagged(303, 16, 3, &variants);
        let env = strukt(304, 0, 0, &[]);
        let none = Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(vec![])) };
        let data = Val::Tuple(vec![Val::u64(42)]);
        let some = Val::AdtVal { variant: 1, payload: Box::new(Val::Tuple(vec![data])) };
        let run = |value: &Val, receiver: Ty, first: Value| {
            let result = assign(0, usage(copy_place(2, &[field(0, &U64)])));
            let callee =
                body(2, &[U64, receiver, header.clone()], &[first, block(&[result], ret())]);
            let call =
                call("call_via", json!({ "via": { "kind": "option_map_or" }, "callee": 1 }), 3);
            let program = calling(&U64, &[maybe.clone(), U64, env.clone()], call, callee);
            on.run(program, &[value.clone(), Val::u64(9), Val::Tuple(vec![])], &[]).0
        };
        let read = block(&[], json!({ "kind": "goto", "block": 1 }));
        let panic = block(
            &[],
            json!({
                "kind": "assert", "cond": constant(&Ty::Bool, 0), "expected": true,
                "msg": { "kind": "bounds_check" }, "target": 1, "unwind": "continue",
            }),
        );
        for receiver in [env.clone(), reference(SHARED, env.clone())] {
            assert_eq!(run(&some, receiver.clone(), read.clone()), Returned(Val::u64(42)));
            assert_eq!(run(&some, receiver.clone(), panic.clone()), Unwound);
            assert_eq!(run(&none, receiver, panic.clone()), Returned(Val::u64(9)));
        }
        assert_eq!(run(&none, U8, read), Unsupported);
    });
}

#[test]
fn index_map_rewraps_some_and_skips_the_callback_on_none() {
    on_each_target(|on| {
        let env = strukt(308, 0, 0, &[]);
        let run = |v, panic| {
            let stmt = assign(0, usage(cp(2)));
            let first = if panic {
                block(
                    &[],
                    json!({
                        "kind": "assert", "cond": constant(&Ty::Bool, 0), "expected": true,
                        "msg": { "kind": "bounds_check" }, "target": 1, "unwind": "continue",
                    }),
                )
            } else {
                block(&[], json!({ "kind": "goto", "block": 1 }))
            };
            let cb = body(2, &[USIZE, env.clone(), USIZE], &[first, block(&[stmt], ret())]);
            let call = call("call_via", json!({ "via": { "kind": "option_map" }, "callee": 1 }), 2);
            let program = calling(&option(USIZE), &[option(USIZE), env.clone()], call, cb);
            on.run(program, &[v, Val::Tuple(vec![])], &[]).0
        };
        let present = some(Val::usize_val(19));
        assert_eq!(run(present.clone(), false), Returned(present.clone()));
        assert_eq!(run(present, true), Unwound);
        assert_eq!(run(Val::OptionVal(None), true), Returned(Val::OptionVal(None)));
    });
}

fn adapter(kind: &str, args: &[Value], dst: usize, target: usize) -> Value {
    json!({
        "kind": "call_via", "via": {"kind": kind}, "callee": 1,
        "args": args, "dst": dst, "target": target, "unwind": "continue",
    })
}

fn aborting(caller: Value, callback: Value) -> Value {
    let mut p = program(&[caller, callback]);
    p["panic"] = json!("abort");
    p
}

#[test]
fn prefix_count_stops_at_the_first_false_pair() {
    targets::on_targets(targets::PTR64_TARGETS, |on| {
        let bytes = reference(SHARED, slice(U8));
        let env = strukt(300, 0, 0, &[]);
        let iter = iterator(targets::word_struct(301, 2, &[(0, bytes.clone())]));
        let zip = iterator(targets::word_struct(302, 6, &[(0, bytes.clone()), (2, bytes.clone())]));
        let prefix = iterator(targets::word_struct(
            303,
            7,
            &[(0, bytes.clone()), (2, bytes.clone()), (4, env.clone())],
        ));
        let locals = [USIZE, bytes.clone(), bytes, env.clone(), iter, zip, prefix];
        let blocks = [
            block(&[], core_call(json!({"kind":"slice_iter"}), &[mv(1)], 4, 1)),
            block(&[], core_call(json!({"kind":"slice_zip"}), &[mv(4), mv(2)], 5, 2)),
            block(&[], core_call(json!({"kind":"slice_take_while"}), &[mv(5), mv(3)], 6, 3)),
            block(&[], adapter("prefix_count", &[mv(6)], 0, 4)),
            block(&[], ret()),
        ];
        let byte = reference(SHARED, U8);
        let pair = targets::word_struct(304, 2, &[(0, byte.clone()), (1, byte.clone())]);
        let params =
            [Ty::Bool, reference(MUT, env), reference(SHARED, pair), byte.clone(), byte.clone()];
        let load = |i| usage(copy_place(2, &[json!({"kind":"deref"}), field(i, &byte)]));
        let equal =
            json!({"kind":"binary", "op":"eq", "left":deref_place(3), "right":deref_place(4)});
        let cb = body(
            2,
            &params,
            &[block(&[assign(3, load(0)), assign(4, load(1)), assign(0, equal)], ret())],
        );
        let p = aborting(body(3, &locals, &blocks), cb);
        let mem = [alloc(1, SHARED, &[1, 2, 3, 4]), alloc(2, SHARED, &[1, 2, 9])];
        for (offset, len, count) in [(0, 3, 2), (0, 2, 2), (0, 0, 0), (1, 2, 0)] {
            let args = [slice_at(1, 0, 4), slice_at(2, offset, len), Val::Tuple(vec![])];
            assert_eq!(on.run(p.clone(), &args, &mem).0, Returned(Val::usize_val(count)));
        }
    });
}

#[test]
fn windows_all_consumes_windows_until_the_predicate_fails() {
    targets::on_targets(targets::PTR64_TARGETS, |on| {
        let words = reference(SHARED, slice(USIZE));
        let width = Ty::NonZero(IntTy { width: IntWidth::Isize, signed: false });
        let iter = iterator(targets::word_struct(305, 3, &[(0, words.clone()), (2, width)]));
        let env = strukt(306, 0, 0, &[]);
        let locals = [Ty::Bool, words.clone(), env.clone(), iter.clone(), reference(MUT, iter)];
        let borrow = json!({"kind":"ref", "mutability":"mut", "place":{"local":3,"projection":[]}});
        let blocks = [
            block(
                &[],
                core_call(json!({"kind":"slice_windows"}), &[mv(1), constant(&USIZE, 2)], 3, 1),
            ),
            block(&[assign(4, borrow)], adapter("windows_all", &[mv(4), mv(2)], 0, 2)),
            block(&[], ret()),
        ];
        let params = [Ty::Bool, reference(MUT, env), words];
        let mem = [alloc(1, SHARED, &[0; 32])];
        for (len, keep, answer) in [(1, false, true), (4, false, false), (4, true, true)] {
            let result = usage(constant(&Ty::Bool, u64::from(keep)));
            let cb = body(2, &params, &[block(&[assign(0, result)], ret())]);
            let p = aborting(body(2, &locals, &blocks), cb);
            let args = [slice_at(1, 0, len), Val::Tuple(vec![])];
            assert_eq!(on.run(p, &args, &mem).0, Returned(Val::Bool(answer)));
        }
    });
}

/// Two stored pairs and an empty function environment. The second
/// argument of the callback must point to a pair in the source buffer.
#[test]
fn mapped_pairs_advance_before_call_and_sum_with_checked_overflow() {
    targets::on_targets(targets::PTR64_TARGETS, |on| {
        use targets::word_struct;

        use super::schema_walk::vec_of;
        let bytes = || reference(SHARED, slice(U8));
        let Ty::Struct(mut pair) = word_struct(274, 4, &[(0, bytes()), (2, bytes())]) else {
            unreachable!()
        };
        pair.lean_id = Some((7 << 32) + 274);
        let pair = Ty::Struct(pair);
        let buf = vec_of(pair.clone());
        let handle = |id| {
            let Ty::Struct(s) = word_struct(id, 1, &[]) else { unreachable!() };
            reference(SHARED, Ty::OpaqueHandle(s.layout))
        };
        let owner = word_struct(275, 5, &[(0, buf.clone()), (3, handle(276)), (4, handle(277))]);
        let view = reference(SHARED, slice(pair.clone()));
        let iter = iterator(word_struct(278, 2, &[(0, view.clone())]));
        let env = strukt(311, 0, 0, &[]);
        let map = iterator(word_struct(312, 2, &[(0, view.clone()), (2, env.clone())]));
        let take = json!({ "kind": "move_place", "place": { "local": 1, "projection": [field(0, &buf)] } });
        let mut mem = on.memory();
        let data = Val::Tuple(vec![slice_at(1, 1, 2), slice_at(1, 3, 1)]);
        let mut allocation = on.holding(7, &pair, &data);
        allocation.bytes.extend(on.holding(7, &pair, &data).bytes);
        mem.push(allocation);
        mem.push(alloc(8, MUT, &[0; 16]));
        let record =
            Val::Tuple(vec![Val::Vec { ptr: at(7, 0), cap: 2, len: 2 }, ptr(8, 0), ptr(8, 8)]);

        let run = |sum: bool, n: usize, value, checks| {
            let dst = if sum { USIZE } else { option(USIZE) };
            let locals = [
                dst,
                owner.clone(),
                buf.clone(),
                reference(SHARED, buf.clone()),
                view.clone(),
                iter.clone(),
                env.clone(),
                map.clone(),
                reference(MUT, map.clone()),
            ];
            let env_value = json!({"kind":"aggregate_struct", "ty":env, "fields":[]});
            let borrow = |m, local: usize| json!({ "kind":"ref", "mutability":m, "place": { "local":local, "projection":[] } });
            let mut blocks = vec![
                block(
                    &[assign(2, usage(take.clone())), assign(3, borrow("shared", 2))],
                    core_call(json!({"kind":"vec_deref"}), &[mv(3)], 4, 1),
                ),
                block(&[], core_call(json!({"kind":"slice_iter"}), &[mv(4)], 5, 2)),
                block(
                    &[assign(6, env_value)],
                    core_call(json!({"kind":"slice_map"}), &[mv(5), mv(6)], 7, 3),
                ),
            ];
            if sum {
                blocks.push(block(&[], adapter("mapped_sum", &[mv(7)], 0, 4)));
            } else {
                for i in 0..n {
                    blocks.push(block(
                        &[assign(8, borrow("mut", 7))],
                        adapter("map_next", &[mv(8)], 0, i + 4),
                    ));
                }
            }
            blocks.push(block(&[], ret()));
            let tys = [USIZE, reference(MUT, env.clone()), reference(SHARED, pair.clone())];
            let cb = body(2, &tys, &[block(&[assign(0, usage(constant(&USIZE, value)))], ret())]);
            let mut p = aborting(body(1, &locals, &blocks), cb);
            p["overflow_checks"] = json!(checks);
            on.run(p, std::slice::from_ref(&record), &mem).0
        };
        assert_eq!(run(false, 2, 5, true), Returned(some(Val::usize_val(5))));
        assert_eq!(run(false, 3, 5, true), Returned(none()));
        assert_eq!(run(true, 0, 5, true), Returned(Val::usize_val(10)));
        assert_eq!(run(true, 0, u64::MAX, true), Aborted);
        assert_eq!(run(true, 0, u64::MAX, false), Returned(Val::usize_val(u64::MAX - 1)));
    });
}

/// A single Option<u8> without a callback cannot invoke any adapter.
#[test]
fn unsupported_callback_signatures_are_refused() {
    on_each_target(|on| {
        let callee = body(1, &[U8, U8], &[block(&[assign(0, usage(cp(1)))], ret())]);
        for kind in ["option_map", "windows_all", "mapped_sum", "prefix_count"] {
            let call = call("call_via", json!({ "via": { "kind": kind }, "callee": 1 }), 1);
            let program = calling(&option(U8), &[option(U8)], call, callee.clone());
            assert_eq!(on.run(program, &[some(Val::u8(7))], &[]).0, Unsupported, "{kind}");
        }
    });
}

/// `Box::clone` allocates before it calls `T::clone`, and frees the new buffer
/// if that unwinds.
#[test]
fn cloning_a_box_fills_or_frees_its_new_buffer() {
    on_each_target(clone_a_box);
}

fn clone_a_box(on: Target) {
    let byte_box = Ty::Box { pointee: Box::new(U8) };
    let arg = reference(SHARED, byte_box.clone());
    let clone_with = |callee_block: Value| {
        let callee = body(
            1,
            &[U8, reference(SHARED, U8)],
            &[callee_block, block(&[assign(0, usage(deref_place(1)))], ret())],
        );
        let via = json!({ "kind": "box_clone", "pointee": U8 });
        let call = call("call_via", json!({ "via": via, "callee": 1 }), 1);
        let program = calling(&byte_box, std::slice::from_ref(&arg), call, callee);
        on.run(program, &[ptr(5, 0)], &on.memory())
    };
    let (got, mem) = clone_with(block(&[], json!({ "kind": "goto", "block": 1 })));
    assert_eq!(got, Returned(Val::BoxPtr { ptr: at(7, 0), len: None }));
    let copy = mem.iter().find(|alloc| alloc.alloc_id == 7).unwrap();
    assert_eq!(copy.bytes, [AllocByte::Init { byte: 31, prov: None }]);

    let panic = json!({
        "kind": "assert", "cond": constant(&Ty::Bool, 0), "expected": true,
        "msg": { "kind": "bounds_check" }, "target": 1, "unwind": "continue",
    });
    let (got, mem) = clone_with(block(&[], panic));
    assert_eq!((got, mem), (Unwound, on.memory()));
}

/// `f(p, x) { p(x) }` for a function pointer `p` and the callee
/// `g(x: u8) -> u8 { x }` with the given ABI.
fn call_pointer(on: Target, abi: Value, callee_abi: Value, arg: &Ty, pointer: Val) -> Got {
    let callee = {
        let mut callee = body(1, &[U8, U8], &[block(&[assign(0, usage(mv(1)))], ret())]);
        callee["abi"] = callee_abi;
        callee
    };
    let mut call = call("call_indirect", json!({ "abi": abi, "func": mv(1) }), 0);
    call["args"] = json!([mv(2)]);
    let program = calling(&U8, &[Ty::FnPtr { id: 1 }, arg.clone()], call, callee);
    let val = if *arg == U8 { Val::u8(9) } else { Val::u16(9) };
    on.run(program, &[pointer, val], &[]).0
}

#[test]
fn function_pointers_call_the_function_that_they_name() {
    on_each_target(function_pointers);
}

fn function_pointers(on: Target) {
    let rust = json!({ "kind": "rust" });
    let c = json!({ "kind": "c", "unwind": false });
    let to = |callee: u64| {
        Val::Ptr(PtrVal { alloc_id: Some(0), offset_bytes: callee + 1, width: IntWidth::Isize })
    };
    let call = |abi: &Value, callee_abi: &Value, arg: &Ty, pointer| {
        call_pointer(on, abi.clone(), callee_abi.clone(), arg, pointer)
    };
    assert_eq!(call(&rust, &rust, &U8, to(1)), Returned(Val::u8(9)));
    assert_eq!(call(&c, &c, &U8, to(1)), Returned(Val::u8(9)));
    // The wrong ABI, the wrong signature, and an address that is no function.
    assert_eq!(call(&c, &rust, &U8, to(1)), Undefined(None));
    assert_eq!(call(&rust, &rust, &U16, to(1)), Undefined(None));
    assert_eq!(call(&rust, &rust, &U8, Val::usize_val(4096)), Undefined(None));
    // The program was not captured with that function.
    assert_eq!(call(&rust, &rust, &U8, to(2)), Unsupported);
    let unwinding = json!({ "kind": "c", "unwind": true });
    assert_eq!(call(&unwinding, &c, &U8, to(1)), Unsupported);
}

/// `let p: fn(u8) -> u8 = g; p(x)`.
#[test]
fn a_reified_function_can_be_called() {
    on_each_target(call_reified);
}

fn call_reified(on: Target) {
    let ptr_ty = Ty::FnPtr { id: 1 };
    let item = json!({ "kind": "constant", "ty": { "kind": "fn_def", "id": 3 }, "lit": { "kind": "zero_sized" } });
    let reify = json!({ "kind": "reify_fn_ptr", "callee": 1, "operand": item, "ty": ptr_ty });
    let mut call = call("call_indirect", json!({ "func": mv(2) }), 1);
    call["args"] = json!([mv(1)]);
    let blocks = [block(&[assign(2, reify)], call), block(&[], ret())];
    let double = json!({ "kind": "binary", "op": "add", "left": cp(1), "right": cp(1) });
    let program = program(&[
        body(1, &[U8, U8, ptr_ty], &blocks),
        body(1, &[U8, U8], &[block(&[assign(0, double)], ret())]),
    ]);
    assert_eq!(on.run(program, &[Val::u8(9)], &[]).0, Returned(Val::u8(18)));
}

/// The address of a function is one more than the index of its body, and the
/// pointers of the target must hold it.
#[test]
fn a_function_beyond_the_address_space_has_no_pointer() {
    on_each_target(|on| {
        let pointer_to = |callee: u64| {
            let ty = Ty::FnPtr { id: 1 };
            let lit = json!({ "kind": "fn_ptr", "callee": callee });
            let pointer = json!({ "kind": "constant", "ty": ty, "lit": lit });
            let body = body(0, &[ty], &[block(&[assign(0, usage(pointer))], ret())]);
            on.run(program(&[body]), &[], &[]).0
        };
        let last = TargetLayout::current().usize_max();
        let highest = PtrVal { alloc_id: Some(0), offset_bytes: last, width: IntWidth::Isize };
        assert_eq!(pointer_to(last - 1), Returned(Val::Ptr(highest)));
        assert_eq!(pointer_to(last), Unsupported);
    });
}

/// `fn f(x: &u8) -> u8 { let d: &dyn Trait = x; d.method() }`, where the
/// receiver of `method` is `&mut self` if `takes_mut`.
fn call_method(on: Target, takes_mut: bool, receiver: &str, slot: usize) -> Got {
    let m = if receiver == "mut" { MUT } else { SHARED };
    let object = reference(m, Ty::DynTrait { trait_id: 9 });
    let unsize = json!({
        "kind": "cast", "cast_kind": "unsize", "operand": mv(1), "ty": object,
    });
    let mut call = call("vtable_call", json!({ "trait_id": 9, "slot_idx": slot }), 0);
    call["args"] = json!([mv(2)]);
    let blocks = [block(&[assign(2, unsize)], call), block(&[], ret())];
    let self_ty = reference(if takes_mut { MUT } else { SHARED }, U8);
    let mut program = program(&[
        body(1, &[U8, reference(m, U8), object], &blocks),
        body(1, &[U8, self_ty], &[block(&[assign(0, usage(deref_place(1)))], ret())]),
    ]);
    program["vtables"] = json!([{
        "trait_id": 9, "concrete_ty": U8, "size": 1, "align_log2": 0,
        "methods": [{ "slot_idx": 3, "callee": 1, "requires_mut": takes_mut }],
    }]);
    on.run(program, &[ptr(1, 4)], &on.memory()).0
}

#[test]
fn trait_objects_call_the_method_of_their_type() {
    on_each_target(|on| {
        assert_eq!(call_method(on, false, "shared", 3), Returned(Val::u8(5)));
        assert_eq!(call_method(on, false, "mut", 3), Returned(Val::u8(5)));
        assert_eq!(call_method(on, true, "mut", 3), Returned(Val::u8(5)));
        assert_eq!(call_method(on, true, "shared", 3), Undefined(None));
        assert_eq!(call_method(on, false, "shared", 4), Undefined(None));
    });
}

/// A value whose type the capture has no vtable for cannot become an object.
#[test]
fn unsizing_needs_a_captured_vtable() {
    let object = reference(SHARED, Ty::DynTrait { trait_id: 9 });
    let unsize = json!({
        "kind": "cast", "cast_kind": "unsize", "operand": mv(1), "ty": object,
    });
    let entry = body(1, &[object, reference(SHARED, U8)], &[block(&[assign(0, unsize)], ret())]);
    assert_eq!(run(entry, &[ptr(1, 0)], &[alloc(1, SHARED, &[1])]).0, Unsupported);
}
