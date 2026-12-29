// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 cursor operations and the callbacks that borrow or move them.

use anneal_mir_eval::{TargetLayout, decode_val, is_supported_v2_local_ty};

use super::{
    schema_walk::{bound, invalid_included, opaque_handle, tag_interval, variant, vec_of},
    targets::{PTR64_TARGETS, Target, on_each_target, on_targets, word_struct, words},
    *,
};

fn token(byte: u8) -> Val {
    Val::Bytes(vec![AllocByte::Init { byte, prov: None }; 4])
}

fn leaf() -> Ty {
    word_struct(270, 4, &[(0, opaque_handle()), (2, USIZE), (3, USIZE)])
}

fn position() -> Val {
    Val::Tuple(vec![token(7), Val::usize_val(2), Val::usize_val(5)])
}

/// An enum whose nonempty variants have a single word-aligned field.
fn choice(id: u32, size: u64, fields: &[Option<Ty>]) -> Ty {
    let variants: Vec<_> = fields
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let field: Vec<_> = f.iter().map(|t| (1, t.clone())).collect();
            word_struct(id + 1 + i as u32, size, &field)
        })
        .collect();
    tagged(id, words(size), TargetLayout::current().pointer_align_log2, &variants)
}

pub(super) fn map_some(on: Target, op: &Value) -> (Got, Got) {
    let input = choice(271, 5, &[Some(leaf()), Some(opaque_handle())]);
    let option = choice(274, 5, &[None, Some(leaf())]);
    let output = choice(277, 6, &[Some(option.clone()), Some(opaque_handle())]);
    let wrong = choice(277, 6, &[Some(option), Some(USIZE)]);
    let success = variant(0, &[position()]);
    let arg = (input.clone(), success.clone());
    assert_eq!(call_for(on.name, &[], op, &[arg], &wrong).0, Unsupported);
    let map = |v| call_for(on.name, &[], op, &[(input.clone(), v)], &output).0;
    let err = variant(1, &[token(3)]);
    let copied = core_call(op.clone(), &[cp(1)], 0, 1);
    let blocks = [block(&[], copied), block(&[], json!({ "kind": "ret" }))];
    let p = program_for(on.name, body(1, &[output.clone(), input.clone()], &blocks));
    for v in [&success, &err] {
        assert_eq!(run_program(&p, std::slice::from_ref(v), &[]).0, Unsupported);
    }
    assert_eq!(map(err.clone()), Returned(err));
    (map(success), Returned(variant(0, &[variant(1, &[position()])])))
}

fn read(on: Target, memory: &[Allocation], id: u64, ty: &Ty) -> Val {
    let allocation = memory.iter().find(|a| a.alloc_id == id && a.live).unwrap();
    decode_val(on.endian, ty, &allocation.bytes, true).unwrap().unwrap()
}

/// Check the header and the bytes of the backing allocation independently.
pub(super) fn word_op(on: Target, name: &str, op: &Value) -> (Got, Got) {
    let vec_ty = vec_of(USIZE);
    let array_ty = array(USIZE, 4);
    let vals = Val::Array(usizes(&[3, 7, 5, 99]));
    let header = Val::Vec { ptr: at(2, 0), cap: 4, len: 3 };
    let target = TargetLayout::current();
    let storage =
        Allocation { align_log2: target.pointer_align_log2, ..on.holding(2, &array_ty, &vals) };
    let mem = [on.holding(1, &vec_ty, &header), storage];
    let by_ref = |m| (reference(m, vec_ty.clone()), ptr(1, 0));
    let view = |m| (reference(m, slice(USIZE)), slice_at(2, 0, 3));
    let empty = Val::Vec {
        ptr: PtrVal {
            alloc_id: None,
            offset_bytes: 1 << target.pointer_align_log2,
            width: IntWidth::Isize,
        },
        cap: 0,
        len: 0,
    };
    let (arg, ret, want, after) = match name {
        "VecIsEmpty" => (by_ref(SHARED), Ty::Bool, Val::Bool(false), header.clone()),
        "VecClearWord" => {
            (by_ref(MUT), Ty::Unit, Val::Unit, Val::Vec { ptr: at(2, 0), cap: 4, len: 0 })
        }
        "VecTakeWord" => (by_ref(MUT), vec_ty.clone(), header.clone(), empty),
        "SliceFirstWord" => {
            (view(SHARED), option(reference(SHARED, USIZE)), some(ptr(2, 0)), header.clone())
        }
        "SliceReverseWord" => (view(MUT), Ty::Unit, Val::Unit, header.clone()),
        _ => unreachable!(),
    };
    let (got, memory) = call_for(on.name, &mem, op, &[arg], &ret);
    assert_eq!(read(on, &memory, 1, &vec_ty), after, "{name}: {got:?}");
    let expected =
        if name == "SliceReverseWord" { Val::Array(usizes(&[5, 7, 3, 99])) } else { vals };
    assert_eq!(read(on, &memory, 2, &array_ty), expected, "{name}: {got:?}");
    (got, Returned(want))
}

fn ret() -> Value {
    json!({"kind": "ret"})
}

fn via(kind: &str, args: &[Value], dst: usize, target: usize) -> Value {
    json!({"kind": "call_via", "via": {"kind": kind}, "callee": 1,
        "args": args, "dst": dst, "target": target, "unwind": "continue"})
}

fn adapter(kind: &str, out: &Ty, inputs: &[Ty], cb: Value) -> Value {
    let mut locals = vec![out.clone()];
    locals.extend_from_slice(inputs);
    let args: Vec<_> = (1..=inputs.len()).map(mv).collect();
    let blocks = [block(&[], via(kind, &args, 0, 1)), block(&[], ret())];
    let mut capture = program(&[body(inputs.len(), &locals, &blocks), cb]);
    capture["panic"] = json!("abort");
    capture
}

fn build(ty: &Ty, fields: &[Value]) -> Value {
    json!({"kind": "aggregate_struct", "ty": ty, "fields": fields})
}

fn empty_env() -> Ty {
    strukt(280, 0, 0, &[])
}

fn empty() -> Val {
    Val::Tuple(vec![])
}

#[test]
fn word_operations_reject_wrong_shapes_and_check_empty_slices() {
    on_each_target(|on| {
        let mem = [on.holding(1, &array(USIZE, 2), &Val::Array(usizes(&[3, 9])))];
        let view = |m, n| (reference(m, slice(USIZE)), slice_at(1, 0, n));
        let op = json!({"kind": "slice_reverse_word"});
        let reverse = |m, n| call_for(on.name, &mem, &op, &[view(m, n)], &Ty::Unit);
        assert_eq!(reverse(SHARED, 2).0, Unsupported);
        if TargetLayout::current().pointer_bits == 64 {
            for n in 0..=1 {
                assert_eq!(reverse(MUT, n), (Returned(Val::Unit), mem.to_vec()));
            }
            let (got, after) = reverse(MUT, 2);
            assert_eq!(got, Returned(Val::Unit));
            assert_eq!(read(on, &after, 1, &array(USIZE, 2)), Val::Array(usizes(&[9, 3])));
        } else {
            assert_eq!(reverse(MUT, 2).0, Unsupported);
        }
        let get = json!({"kind": "slice_first_word"});
        let item = reference(SHARED, USIZE);
        assert_eq!(
            call_for(on.name, &mem, &get, &[view(SHARED, 0)], &option(item.clone())).0,
            Returned(none())
        );
        let adt = choice(281, 2, &[None, Some(item.clone())]);
        assert_eq!(
            call_for(on.name, &mem, &get, &[view(SHARED, 2)], &adt).0,
            Returned(variant(1, &[ptr(1, 0)]))
        );
        let take_first = |n| {
            let Returned(value) = call_for(on.name, &mem, &get, &[view(SHARED, n)], &adt).0 else {
                panic!("slice::first did not return");
            };
            let unwrap = json!({"kind":"option_unwrap","inner":item});
            call_for(on.name, &mem, &unwrap, &[(adt.clone(), value)], &item).0
        };
        assert_eq!(take_first(2), Returned(ptr(1, 0)));
        assert_eq!(take_first(0), Unwound);
        let then = json!({"kind": "bool_then_some"});
        let args = [(Ty::Bool, Val::Bool(false)), (USIZE, Val::usize_val(7))];
        assert_eq!(call_for(on.name, &[], &then, &args, &option(USIZE)).0, Returned(none()));
        assert_eq!(call_for(on.name, &[], &then, &args, &option(U8)).0, Unsupported);
        for name in ["vec_take_word", "vec_clear_word", "vec_is_empty"] {
            let arg = (
                reference(if name == "vec_is_empty" { SHARED } else { MUT }, vec_of(U8)),
                ptr(3, 0),
            );
            let dst = match name {
                "vec_take_word" => vec_of(U8),
                "vec_clear_word" => Ty::Unit,
                _ => Ty::Bool,
            };
            assert_eq!(
                call_for(on.name, &on.memory(), &json!({"kind": name}), &[arg], &dst).0,
                Unsupported
            );
        }
    });
}

#[test]
fn borrow_uses_the_active_field_offset_and_preserves_mutability() {
    on_each_target(|on| {
        let src = choice(285, 5, &[None, Some(leaf())]);
        for m in [MUT, SHARED] {
            let arg = (reference(m, src.clone()), ptr(1, 0));
            let dst = option(reference(m, leaf()));
            let borrow = |v: Val, access| {
                let op = json!({"kind": "option_borrow", "mutability": access, "inner": leaf()});
                call_for(on.name, &[on.holding(1, &src, &v)], &op, std::slice::from_ref(&arg), &dst)
                    .0
            };
            assert_eq!(borrow(variant(0, &[]), m), Returned(none()));
            assert_eq!(borrow(variant(1, &[position()]), m), Returned(some(ptr(1, words(1)))));
            assert_eq!(borrow(variant(0, &[]), if m == MUT { SHARED } else { MUT }), Unsupported);
        }
    });
}

#[test]
fn record_map_checks_both_layouts_even_when_the_option_is_empty() {
    on_each_target(|on| {
        let src = word_struct(288, 2, &[(0, USIZE), (1, USIZE)]);
        let dst = word_struct(289, 1, &[(0, USIZE)]);
        let input = choice(290, 3, &[None, Some(src.clone())]);
        let output = choice(293, 2, &[None, Some(dst.clone())]);
        let select = assign(0, build(&dst, &[copy_place(2, &[field(1, &USIZE)])]));
        let cb = body(2, &[dst, reference(SHARED, empty_env()), src], &[block(&[select], ret())]);
        let map = |src, dst: &Ty, v| {
            let p = adapter("option_map", dst, &[src, empty_env()], cb.clone());
            on.run(p, &[v, empty()], &[]).0
        };
        let present = variant(1, &[Val::Tuple(usizes(&[9, 4]))]);
        assert_eq!(
            map(input.clone(), &output, present),
            Returned(variant(1, &[Val::Tuple(usizes(&[4]))]))
        );
        let absent = variant(0, &[]);
        assert_eq!(map(input.clone(), &output, absent.clone()), Returned(absent.clone()));
        let invalid = |mut t| {
            let Ty::AdtEnum(ref mut e) = t else { unreachable!() };
            e.layout.discriminants.swap(0, 1);
            t
        };
        assert_eq!(map(invalid(input.clone()), &output, absent.clone()), Unsupported);
        assert_eq!(map(input, &invalid(output), absent), Unsupported);
    });
}

#[test]
fn bound_map_preserves_both_tags_and_validates_the_unused_mapper() {
    on_targets(PTR64_TARGETS, |on| {
        let key = reference(SHARED, U64);
        let input = bound(351, 1, key.clone());
        let output = bound(355, 3, vec_of(U8));
        let env = reference(SHARED, empty_env());
        let mapper = |receiver, result, abort| {
            let make = core_call(json!({"kind":"vec_new","elem":U8}), &[], 0, 1);
            let entry = if abort { always_abort() } else { block(&[], make) };
            let cb = body(2, &[result, receiver, key.clone()], &[entry, block(&[], ret())]);
            adapter("bound_map", &output, &[input.clone(), empty_env()], cb)
        };
        let mem = [on.holding(7, &U64, &Val::u64(42))];
        let run = |p, endpoint| on.run(p, &[endpoint, empty()], &mem).0;
        for tag in [0, 1] {
            let endpoint = variant(tag, &[ptr(7, 0)]);
            let p = mapper(env.clone(), vec_of(U8), false);
            assert_eq!(run(p, endpoint.clone()), Returned(variant(tag, &[empty_vec(1)])));
            assert_eq!(run(mapper(env.clone(), vec_of(U8), true), endpoint), Aborted);
            let dangling = variant(tag, &[ptr(7, 8)]);
            assert!(matches!(run(mapper(env.clone(), vec_of(U8), true), dangling), Undefined(_)));
        }

        let none = || variant(2, &[]);
        assert_eq!(run(mapper(env.clone(), vec_of(U8), true), none()), Returned(none()));
        for (src, dst) in [
            (invalid_included(input.clone()), output.clone()),
            (input.clone(), invalid_included(output.clone())),
            (tag_interval(input.clone(), 2, 0), output.clone()),
            (input.clone(), tag_interval(output.clone(), 0, 1)),
        ] {
            let cb = body(2, &[vec_of(U8), env.clone(), key.clone()], &[always_abort()]);
            let bad = adapter("bound_map", &dst, &[src, empty_env()], cb);
            assert_eq!(run(bad, none()), Unsupported);
        }
        let wrong = mapper(reference(MUT, empty_env()), vec_of(U8), true);
        assert_eq!(run(wrong, none()), Unsupported);
        assert_eq!(run(mapper(env.clone(), U64, true), none()), Unsupported);
        let mut unwinding = mapper(env, vec_of(U8), true);
        unwinding["panic"] = json!("unwind");
        assert_eq!(run(unwinding, none()), Unsupported);
    });
}

#[test]
fn none_or_checks_both_loans_and_only_invokes_a_present_predicate() {
    on_targets(PTR64_TARGETS, |on| {
        let word = reference(SHARED, USIZE);
        let env = word_struct(296, 1, &[(0, word.clone())]);
        let compare = json!({"kind": "binary", "op": "gt",
            "left": copy_place(2, &[json!({"kind":"deref"})]),
            "right": copy_place(3, &[json!({"kind":"deref"})])});
        let bound = assign(3, usage(copy_place(1, &[field(0, &word)])));
        let cb = body(
            2,
            &[Ty::Bool, env.clone(), word.clone(), word.clone()],
            &[block(&[bound, assign(0, compare)], ret())],
        );
        let p = adapter("option_none_or", &Ty::Bool, &[option(word), env], cb);
        let mem =
            [on.holding(1, &USIZE, &Val::usize_val(3)), on.holding(2, &USIZE, &Val::usize_val(9))];
        let run = |v, id| on.run(p.clone(), &[v, Val::Tuple(vec![ptr(id, 0)])], &mem).0;
        assert_eq!(run(none(), 1), Returned(Val::Bool(true)));
        assert_eq!(run(some(ptr(1, 0)), 2), Returned(Val::Bool(false)));
        assert_eq!(run(some(ptr(2, 0)), 1), Returned(Val::Bool(true)));
        assert!(matches!(run(none(), 3), Undefined(_)));
        let loan = reference(SHARED, leaf());
        let cb = body(
            2,
            &[Ty::Bool, empty_env(), loan.clone()],
            &[block(&[assign(0, usage(constant(&Ty::Bool, 0)))], ret())],
        );
        let check_leaf = |ty| adapter("option_none_or", &Ty::Bool, &[ty, empty_env()], cb.clone());
        let p = check_leaf(option(loan.clone()));
        let mem = [on.holding(1, &leaf(), &position())];
        assert_eq!(on.run(p.clone(), &[none(), empty()], &mem).0, Returned(Val::Bool(true)));
        assert_eq!(on.run(p, &[some(ptr(1, 0)), empty()], &mem).0, Returned(Val::Bool(false)));

        // A captured Option<&Leaf> uses the null pointer niche. The same
        // fields with a separate tag must fail even on the absent arm.
        let direct = choice(377, 2, &[None, Some(loan.clone())]);
        let absent = [variant(0, &[]), empty()];
        assert_eq!(on.run(check_leaf(direct), &absent, &mem).0, Unsupported);
        let vars = [word_struct(378, 1, &[]), word_struct(379, 1, &[(0, loan)])];
        let mut niche = json!(tagged(377, 8, 3, &vars));
        niche["layout"]["tag"] = json!({"width":"isize","signed":false});
        niche["layout"]["tag_valid_end"] = json!(u64::MAX.to_string());
        niche["layout"]["encoding"] =
            json!({"kind":"niche","untagged":1,"first":0,"last":0,"start":"0"});
        let p = check_leaf(ty(niche));
        assert_eq!(on.run(p.clone(), &absent, &mem).0, Returned(Val::Bool(true)));
        let present = [variant(1, &[ptr(1, 0)]), empty()];
        assert_eq!(on.run(p, &present, &mem).0, Returned(Val::Bool(false)));
    });
}

fn frame() -> Ty {
    let child = if words(1) < 4 { 2 } else { 1 };
    word_struct(297, child + 1, &[(0, opaque_handle()), (child, USIZE)])
}

fn frames(n: u64) -> Val {
    Val::Array((0..n).map(|i| pair(token(10 + i as u8), Val::usize_val(20 + i))).collect())
}

pub(super) fn push_path(on: Target, op: &Value) -> (Got, Got) {
    let buf = vec_of(frame());
    let header = |len| Val::Vec { ptr: at(2, 0), cap: 2, len };
    let storage = Allocation {
        align_log2: TargetLayout::current().pointer_align_log2,
        ..on.holding(2, &array(frame(), 2), &frames(2))
    };
    let mem = [on.holding(1, &buf, &header(1)), storage];
    let receiver = reference(MUT, buf.clone());
    let next = pair(token(42), Val::usize_val(7));
    let copied = core_call(op.clone(), &[mv(1), cp(2)], 0, 1);
    let blocks = [block(&[], copied), block(&[], json!({ "kind": "ret" }))];
    let types = [Ty::Unit, receiver.clone(), frame()];
    let p = program_for(on.name, body(2, &types, &blocks));
    assert_eq!(run_program(&p, &[ptr(1, 0), next.clone()], &mem).0, Unsupported);
    let args = [(receiver, ptr(1, 0)), (frame(), next.clone())];
    let plain = json!({"kind": "vec_push"});
    assert_eq!(call_for(on.name, &mem, &plain, &args, &Ty::Unit).0, Unsupported);
    let (got, after) = call_for(on.name, &mem, op, &args, &Ty::Unit);
    assert_eq!(read(on, &after, 1, &buf), header(2), "{got:?}");
    let entries = Val::Array(vec![pair(token(10), Val::usize_val(20)), next]);
    assert_eq!(read(on, &after, 2, &array(frame(), 2)), entries);
    (got, Returned(Val::Unit))
}

#[test]
fn path_zip_keeps_independent_pointers_and_stops_at_the_shorter_end() {
    on_targets(PTR64_TARGETS, |on| {
        let view = reference(SHARED, slice(frame()));
        let iter = iterator(word_struct(298, 2, &[(0, view.clone())]));
        let zip =
            iterator(word_struct(299, 6, &[(0, view.clone()), (2, view), (4, USIZE), (5, USIZE)]));
        // The private state may be advanced but neither index is a
        // public field. Check opacity even before initializing the local.
        let read = copy_place(1, &[field(2, &USIZE)]);
        let blocks = [block(&[assign(0, usage(read))], ret())];
        let p = program(&[body(0, &[USIZE, zip.clone()], &blocks)]);
        assert_eq!(on.run(p, &[], &[]).0, Unsupported);
        let buf = vec_of(frame());
        let arg = |id| (reference(SHARED, buf.clone()), ptr(id, 0));
        let loan = reference(SHARED, frame());
        for (n, m) in [(3, 2), (2, 3), (0, 3)] {
            let header =
                |id, len| on.holding(id, &buf, &Val::Vec { ptr: at(id + 2, 0), cap: 3, len });
            let mem = [
                header(1, n),
                header(2, m),
                on.holding(3, &array(frame(), 3), &frames(3)),
                on.holding(4, &array(frame(), 3), &frames(3)),
            ];
            let query = json!({"kind":"vec_is_empty"});
            assert_eq!(
                call_for(on.name, &mem, &query, &[arg(1)], &Ty::Bool).0,
                Returned(Val::Bool(n == 0))
            );
            let make = [
                ("slice_iter", &[1][..], iter.clone()),
                ("slice_zip", &[3, 2], zip.clone()),
                ("slice_into_iter", &[4], zip.clone()),
            ];
            let items = items_for(
                on.name,
                "slice_next",
                &tuple(&[loan.clone(), loan.clone()]),
                &[arg(1), arg(2)],
                &make,
                &mem,
            );
            let expected: Vec<_> =
                (0..n.min(m)).map(|i| pair(ptr(3, i * 16), ptr(4, i * 16))).collect();
            assert_eq!(items, expected);
        }
    });
}

fn path_map(dst: &Ty) -> Value {
    let src = vec_of(frame());
    let item = Ty::FnDef { id: 7 };
    let into = iterator(word_struct(301, 4, &[(0, src.clone())]));
    let map = iterator(word_struct(302, 4, &[(0, src.clone()), (3, item.clone())]));
    let make = core_call(json!({"kind":"vec_into_iter"}), &[mv(1)], 2, 1);
    let mapper = json!({"kind":"constant","ty": item,"lit":{"kind":"zero_sized"}});
    let apply = core_call(json!({"kind":"slice_map"}), &[mv(2), mapper], 3, 2);
    let blocks = [
        block(&[], make),
        block(&[], apply),
        block(&[], via("path_collect", &[mv(3)], 0, 3)),
        block(&[], ret()),
    ];
    let caller = body(1, &[vec_of(dst.clone()), src, into, map], &blocks);
    let get = assign(2, usage(copy_place(1, &[field(1, &USIZE)])));
    let page = json!({"kind":"move","local":1,"projection":[field(0, &opaque_handle())]});
    let cb = body(
        1,
        &[dst.clone(), frame(), USIZE],
        &[block(&[get, assign(0, build(dst, &[page, mv(2)]))], ret())],
    );
    let mut p = program(&[caller, cb]);
    p["panic"] = json!("abort");
    p["bodies"][1]["identity"] = json!("convert");
    p["bodies"][0]["blocks"][2]["terminator"]["via"] =
        json!({"kind":"path_collect","mapper":7,"identity":"convert"});
    p
}

#[test]
fn path_collect_checks_shape_before_reading_the_buffer() {
    use anneal_mir_eval::{LocalSlot, MachineState, Operand, StepOutcome, Terminator};

    on_targets(PTR64_TARGETS, |on| {
        let dst = word_struct(303, 2, &[(1, opaque_handle()), (0, USIZE)]);
        let p = on.load(path_map(&dst));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let mut st = MachineState::init(&p, 0, &[empty_vec(8)], &config).unwrap();
        for _ in 0..2 {
            assert!(matches!(st.step(&p, &config), StepOutcome::Stepped { .. }));
        }
        st.frames[0].locals[3] = LocalSlot::Immediate { val: None };
        for (extra, dst, expected) in [
            (true, None, FaultKind::Unsupported),
            (false, Some(Ty::Bool), FaultKind::Unsupported),
            (false, Some(USIZE), FaultKind::Undefined),
            (false, None, FaultKind::Undefined),
        ] {
            let mut call = p.clone();
            let body = &mut call.bodies[0];
            if extra {
                let Terminator::CallVia { args, .. } = &mut body.blocks[2].terminator else {
                    unreachable!()
                };
                args.push(Operand::Move { local: 2, projection: vec![] });
            }
            if let Some(ty) = dst {
                body.local_tys[0] = ty;
            }
            // Even a malformed frame must propagate an earlier operand fault.
            let mut long = st.clone();
            long.frames[0].locals.push(LocalSlot::Dead);
            for mut state in [st.clone(), long] {
                let got = state.step(&call, &config);
                let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
                assert_eq!(fault.kind, expected, "{fault:?}");
            }
        }
    });
}

#[test]
fn path_collect_rejects_a_malformed_buffer_after_checking_the_mapper() {
    use anneal_mir_eval::{LocalSlot, MachineState, StepOutcome};

    on_targets(PTR64_TARGETS, |on| {
        let dst = word_struct(303, 2, &[(1, opaque_handle()), (0, USIZE)]);
        let mut p = on.load(path_map(&dst));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let mut st = MachineState::init(&p, 0, &[empty_vec(8)], &config).unwrap();
        st.frames[0].block_idx = 2;
        st.frames[0].locals[3] = LocalSlot::Immediate { val: Some(pair(Val::Unit, Val::Unit)) };
        for (name, expected) in
            [("other", FaultKind::Unsupported), ("convert", FaultKind::Undefined)]
        {
            p.bodies[1].identity = name.into();
            let got = st.clone().step(&p, &config);
            let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
            assert_eq!(fault.kind, expected, "{fault:?}");
        }

        // Overlapping output fields would fail a store, but the input
        // vector is invalid before the first element can be converted.
        let bad = word_struct(303, 2, &[(0, opaque_handle()), (0, USIZE)]);
        p.bodies[0].local_tys[0] = vec_of(bad.clone());
        p.bodies[1].local_tys[0] = bad;
        let got = st.step(&p, &config);
        let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
        assert_eq!(fault.kind, FaultKind::Undefined, "{fault:?}");
    });
}

#[test]
fn path_collect_checks_nested_references_in_a_counting_fold() {
    use anneal_mir_eval::{LocalSlot, MachineState, StepOutcome};

    on_targets(PTR64_TARGETS, |on| {
        let dst = word_struct(303, 2, &[(1, opaque_handle()), (0, USIZE)]);
        let mut p = on.load(path_map(&dst));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let mut st = MachineState::init(&p, 0, &[empty_vec(8)], &config).unwrap();
        st.frames[0].block_idx = 2;
        p.bodies[0].local_tys[0] = USIZE;
        let holder = word_struct(375, 3, &[(0, reference(SHARED, slice(U8))), (2, USIZE)]);
        p.bodies[0].local_tys[3] = reference(SHARED, holder.clone());
        st.frames[0].locals[3] = LocalSlot::Immediate { val: Some(ptr(8, 0)) };
        st.mem.allocations.push(alloc(9, SHARED, &[1, 2]));
        for (id, expected) in [(9, FaultKind::Unsupported), (10, FaultKind::Undefined)] {
            let mut s = st.clone();
            let value = pair(slice_at(id, 0, 2), Val::usize_val(1));
            s.mem.allocations.push(on.holding(8, &holder, &value));
            let got = s.step(&p, &config);
            let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
            assert_eq!(fault.kind, expected, "{fault:?}");
        }
    });
}

#[test]
fn path_collect_checks_the_whole_allocation_at_the_call() {
    use anneal_mir_eval::{LocalSlot, MachineState, StepOutcome};

    on_targets(PTR64_TARGETS, |on| {
        let dst = word_struct(303, 2, &[(1, opaque_handle()), (0, USIZE)]);
        let p = on.load(path_map(&dst));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let mut st = MachineState::init(&p, 0, &[empty_vec(8)], &config).unwrap();
        st.frames[0].block_idx = 2;
        st.mem.allocations.push(on.holding(1, &array(frame(), 3), &frames(3)));
        for cap in [2, 3] {
            let mut s = st.clone();
            let v = Val::Vec { ptr: at(1, 0), cap, len: 1 };
            s.frames[0].locals[3] = LocalSlot::Immediate { val: Some(pair(v, Val::Unit)) };
            let got = s.step(&p, &config);
            if cap == 3 {
                assert!(matches!(got, StepOutcome::Stepped { .. }), "{got:?}");
            } else {
                let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
                assert_eq!(fault.kind, FaultKind::Undefined, "{fault:?}");
                assert!(fault.reason.contains("whole allocation"), "{fault:?}");
            }
        }
    });
}

#[test]
fn path_collect_checks_the_mapper_before_the_destination() {
    use anneal_mir_eval::{LocalSlot, MachineState, StepOutcome};

    on_targets(PTR64_TARGETS, |on| {
        let dst = word_struct(303, 2, &[(1, opaque_handle()), (0, USIZE)]);
        let p = on.load(path_map(&dst));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let mut st = MachineState::init(&p, 0, &[empty_vec(8)], &config).unwrap();
        for _ in 0..2 {
            assert!(matches!(st.step(&p, &config), StepOutcome::Stepped { .. }));
        }
        assert_eq!(st.frames[0].block_idx, 2);
        st.frames[0].locals[0] = LocalSlot::Dead;
        for (name, expected) in
            [("convert", FaultKind::Undefined), ("other", FaultKind::Unsupported)]
        {
            let mut call = p.clone();
            call.bodies[1].identity = name.into();
            let got = st.clone().step(&call, &config);
            let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
            assert_eq!(fault.kind, expected, "{fault:?}");
        }
    });
}

#[test]
fn path_collect_reuses_the_allocation_and_converts_only_its_live_prefix() {
    on_targets(PTR64_TARGETS, |on| {
        let dst = word_struct(303, 2, &[(1, opaque_handle()), (0, USIZE)]);
        let source = on.holding(1, &array(frame(), 3), &frames(3));
        let mut expected = on.holding(1, &array(dst.clone(), 2), &frames(2));
        expected.bytes.extend_from_slice(&source.bytes[32..]);
        let collect = |p, len| {
            let arg = Val::Vec { ptr: at(1, 0), cap: 3, len };
            on.run(p, &[arg], std::slice::from_ref(&source))
        };
        let src = vec_of(frame());
        let into = iterator(word_struct(301, 4, &[(0, src.clone())]));
        let map = iterator(word_struct(302, 4, &[(0, src), (3, Ty::FnDef { id: 7 })]));
        for state in [into, map] {
            assert!(!admits(1, &[Ty::Unit, state.clone()]));
            assert!(!admits(0, &[state]));
        }
        let p = path_map(&dst);
        assert!(admits_body(&p));
        for (n, after) in [(0, source.clone()), (2, expected)] {
            assert_eq!(
                collect(p.clone(), n),
                (Returned(Val::Vec { ptr: at(1, 0), cap: 3, len: n }), vec![after])
            );
        }
        let mut wrong = p.clone();
        wrong["panic"] = json!("unwind");
        assert_eq!(collect(wrong, 0).0, Unsupported);
        // Neither a same-signature substitution nor a stale FnDef can
        // be excused by a zero-length input.
        for n in [0, 2] {
            let mut wrong = p.clone();
            wrong["bodies"][1]["identity"] = json!("different");
            assert_eq!(collect(wrong, n).0, Unsupported);
            let mut wrong = p.clone();
            wrong["bodies"][0]["blocks"][2]["terminator"]["via"]["mapper"] = json!(8);
            assert_eq!(collect(wrong, n).0, Unsupported);
        }
        let mut wrong = p.clone();
        wrong["bodies"][0]["blocks"][2]["terminator"]["args"][0] = cp(3);
        // Profile v2 checks a whole operand in termIteratorsOpaqueV2.
        // startSliceFoldV2 requires the move when the call executes.
        assert!(admits_body(&wrong));
        assert_eq!(collect(wrong, 2).0, Unsupported);
        let mut wrong = p;
        wrong["bodies"][1]["local_tys"][1] = json!(dst);
        assert_eq!(collect(wrong, 0).0, Unsupported);
        let wider = word_struct(304, 3, &[(0, opaque_handle()), (2, USIZE)]);
        assert_eq!(collect(path_map(&wider), 0).0, Unsupported);
        assert!(matches!(collect(path_map(&dst), 4).0, Undefined(_)));
    });
}

fn hint() -> Ty {
    ty(json!({
        "kind": "enum", "id": 305, "discr_width": "isize", "discr_signed": true,
        "tag_repr": { "kind": "scalar", "width": "i8", "signed": false },
        "discriminants": ["0", "7"],
    }))
}

fn page() -> Ty {
    word_struct(306, 1, &[(0, USIZE)])
}

fn batch() -> Ty {
    word_struct(307, 7, &[(0, schema_walk::ring_types().0), (4, vec_of(U8))])
}

fn run_ty() -> Ty {
    word_struct(308, 12, &[(0, page()), (1, hint()), (2, range(USIZE)), (4, batch()), (11, U64)])
}

fn pending() -> Ty {
    schema_walk::boxed(word_struct(
        309,
        15,
        &[(0, hint()), (1, option(vec_of(U8))), (4, option(vec_of(U8))), (7, batch()), (14, U64)],
    ))
}

fn path_position() -> Ty {
    word_struct(310, 7, &[(0, vec_of(frame())), (3, leaf())])
}

fn vacant() -> Ty {
    choice(311, 13, &[None, Some(run_ty())])
}

fn empty_vec(align: u64) -> Val {
    Val::Vec {
        ptr: PtrVal { alloc_id: None, offset_bytes: align, width: IntWidth::Isize },
        cap: 0,
        len: 0,
    }
}

fn edit_state() -> (Ty, Val) {
    let ty = word_struct(
        314,
        27,
        &[
            (0, choice(315, 8, &[None, Some(path_position())])),
            (8, vec_of(USIZE)),
            (11, Ty::Bool),
            (12, Ty::Bool),
            (13, vacant()),
            (26, option(pending())),
        ],
    );
    let value = Val::Tuple(vec![
        variant(0, &[]),
        empty_vec(8),
        Val::Bool(false),
        Val::Bool(false),
        variant(0, &[]),
        none(),
    ]);
    (ty, value)
}

#[test]
fn batch_defaults_are_empty_and_cannot_synthesize_an_owner() {
    on_targets(PTR64_TARGETS, |on| {
        let (state, value) = edit_state();
        let (Ty::Struct(record), Val::Tuple(fields)) = (state, value) else { unreachable!() };
        let default =
            |t: &Ty| call_for(on.name, &[], &json!({"kind":"default_val","ty":t}), &[], t);
        for (ty, val) in record.fields.iter().zip(fields) {
            assert_eq!(default(ty), (Returned(val), vec![]));
        }
        assert_eq!(default(&vec_of(U8)), (Returned(empty_vec(1)), vec![]));
        assert_eq!(
            default(&schema_walk::ring_types().0),
            (Returned(pair(empty_vec(8), Val::usize_val(0))), vec![])
        );
        for ty in [opaque_handle(), leaf(), vec_of(frame()), option(opaque_handle())] {
            assert_eq!(default(&ty).0, Unsupported);
        }
        let slot = option(pending());
        let check = json!({"kind":"option_is_none", "inner":pending()});
        let arg = (reference(SHARED, slot.clone()), ptr(1, 0));
        assert_eq!(
            call_for(on.name, &[on.holding(1, &slot, &none())], &check, &[arg], &Ty::Bool).0,
            Returned(Val::Bool(true))
        );
    });
}

fn edit_receiver(on: Target) -> (Ty, Vec<Allocation>) {
    let (owner, _, mut memory) = schema_walk::transaction(on);
    let Val::Tuple(mut values) = read(on, &memory, 7, &owner) else { unreachable!() };
    let Ty::Struct(s) = owner else { unreachable!() };
    let (state, initial) = edit_state();
    let mut fields: Vec<_> = s
        .fields
        .into_iter()
        .enumerate()
        .map(|(i, t)| (if i < 4 { i as u64 } else { 31 }, t))
        .collect();
    fields.insert(4, (4, state));
    values.insert(4, initial);
    let cursor = word_struct(318, 31, &fields);
    memory[6] = on.holding(7, &cursor, &Val::Tuple(values));
    (reference(MUT, cursor), memory)
}

#[test]
fn edit_constructor_checks_the_loans_and_moves_the_owned_state() {
    on_targets(PTR64_TARGETS, |on| {
        let (Ty::Ref { pointee, .. }, mut mem) = edit_receiver(on) else { unreachable!() };
        let Ty::Struct(record) = &*pointee else { unreachable!() };
        let Val::Tuple(values) = read(on, &mem, 7, &pointee) else { unreachable!() };
        mem.pop();
        let marker = &record.fields[7];
        let mut locals = vec![(*pointee).clone()];
        locals.extend_from_slice(&record.fields[..5]);
        locals.push(marker.clone());
        let unit = json!({"kind":"constant","ty":Ty::Unit,"lit":{"kind":"zero_sized"}});
        let fields = [mv(1), mv(2), mv(3), mv(4), mv(5), unit.clone(), unit.clone(), mv(6)];
        let stmts = [assign(6, build(marker, &[unit])), assign(0, build(&pointee, &fields))];
        let ctor = body(5, &locals, &[block(&stmts, ret())]);
        let direct = program(std::slice::from_ref(&ctor));
        assert_eq!(on.run(direct, &values[..5], &mem).0, Returned(Val::Tuple(values.clone())));

        // Reborrow the four loans and install fresh state. The caller can
        // inspect fields, but cannot move or copy the entire receiver.
        mem.push(on.holding(7, &pointee, &Val::Tuple(values.clone())));
        let mut args: Vec<_> = record.fields[..4]
            .iter()
            .enumerate()
            .map(|(i, ty)| copy_place(1, &[json!({"kind":"deref"}), field(i, ty)]))
            .collect();
        args.push(mv(2));
        let call = json!({"kind":"call","callee":1,"args":args,"dst":3,
            "target":1,"unwind":"continue"});
        let input = [ptr(7, 0), values[4].clone()];
        let tys = [
            Ty::Unit,
            reference(MUT, (*pointee).clone()),
            record.fields[4].clone(),
            (*pointee).clone(),
            (*pointee).clone(),
        ];
        let make = |op| {
            let blocks = [block(&[], call.clone()), block(&[assign(4, usage(op))], ret())];
            program(&[body(2, &tys, &blocks), ctor.clone()])
        };
        let run = |p| on.run(p, &input, &mem).0;
        let state = copy_place(3, &[field(5, &Ty::Unit)]);
        let checked = |op| {
            let mut p = make(op);
            p["bodies"][0]["local_tys"][4] = json!(Ty::Unit);
            p
        };
        assert_eq!(run(checked(state.clone())), Returned(Val::Unit));
        assert_eq!(run(make(mv(3))), Unsupported);
        assert_eq!(run(make(cp(3))), Unsupported);
        let mut wrong = checked(state);
        wrong["bodies"][1]["local_tys"][5] = json!(USIZE);
        assert_eq!(run(wrong), Unsupported);
    });
}

fn storage_failure() -> Ty {
    choice(320, 3, &[Some(USIZE), Some(Ty::OpaqueBoxedError), Some(Ty::OpaquePanicLocation)])
}

fn lease_guard() -> Ty {
    let backing = choice(
        324,
        4,
        &[Some(opaque_handle()), Some(opaque_handle()), Some(vec_of(U8)), Some(opaque_handle())],
    );
    let mode = choice(329, 1, &[None, None]);
    word_struct(332, 7, &[(0, backing), (4, USIZE), (5, USIZE), (6, mode), (7, Ty::Unit)])
}

fn edit_item() -> Ty {
    let pair = word_struct(333, 14, &[(0, lease_guard()), (7, lease_guard())]);
    choice(334, 15, &[None, Some(pair)])
}

fn aggregate(t: &Ty, variant: usize, fields: &[Value]) -> Value {
    json!({"kind":"aggregate_adt_enum", "ty":t, "variant_idx":variant, "fields":fields})
}

fn always_abort() -> Value {
    block(
        &[],
        json!({"kind":"assert","cond":constant(&Ty::Bool,0),"expected":true,
        "msg":{"kind":"bounds_check"},"target":1,"unwind":"continue"}),
    )
}

fn edit_program(receiver: &Ty, inspect: bool, abort: bool) -> Value {
    let env = word_struct(337, 1, &[(0, receiver.clone())]);
    let ok = if inspect { Ty::Bool } else { Ty::Unit };
    let result = choice(338, 4, &[Some(ok), Some(storage_failure())]);
    let dst = if inspect {
        result.clone()
    } else {
        choice(341, 16, &[Some(edit_item()), Some(storage_failure())])
    };
    let kind = if inspect { "result_inspect_err" } else { "result_and_then" };
    let capture = assign(3, build(&env, &[mv(1)]));
    let caller = body(
        2,
        &[dst.clone(), receiver.clone(), result, env.clone()],
        &[block(&[capture], via(kind, &[mv(2), mv(3)], 0, 1)), block(&[], ret())],
    );
    let start = if abort { always_abort() } else { block(&[], json!({"kind":"goto","block":1})) };
    let cb = if inspect {
        let field = copy_place(
            2,
            &[
                json!({"kind":"deref"}),
                json!({"kind":"downcast","variant_idx":0}),
                field(0, &USIZE),
            ],
        );
        let types = [Ty::Unit, env, reference(SHARED, storage_failure()), USIZE];
        body(2, &types, &[start, block(&[assign(3, usage(field))], ret())])
    } else {
        let stmts =
            [assign(3, aggregate(&edit_item(), 0, &[])), assign(0, aggregate(&dst, 0, &[mv(3)]))];
        body(2, &[dst, env, Ty::Unit, edit_item()], &[start, block(&stmts, ret())])
    };
    let mut p = program(&[caller, cb]);
    p["panic"] = json!("abort");
    p
}

#[test]
fn result_callbacks_move_the_receiver_once_and_preserve_errors() {
    on_targets(PTR64_TARGETS, |on| {
        let (receiver, mem) = edit_receiver(on);
        let err = variant(1, &[variant(0, &[Val::usize_val(11)])]);
        let seek = variant(0, &[Val::Unit]);
        let success = variant(0, &[Val::Bool(true)]);
        let run = |p, result: &Val| on.run(p, &[ptr(7, 0), result.clone()], &mem).0;
        let bind = |abort| edit_program(&receiver, false, abort);
        let observe = |abort| edit_program(&receiver, true, abort);
        assert_eq!(run(bind(false), &seek), Returned(variant(0, &[variant(0, &[])])));
        assert_eq!(run(bind(true), &seek), Aborted);
        assert_eq!(run(bind(true), &err), Returned(err.clone()));
        assert_eq!(run(observe(false), &err), Returned(err.clone()));
        assert_eq!(run(observe(true), &err), Aborted);
        assert_eq!(run(observe(true), &success), Returned(success.clone()));
        // An opaque panic location has no in-memory representation.
        let opaque = variant(1, &[variant(2, &[ptr(0, 5)])]);
        assert_eq!(run(observe(false), &opaque), Unsupported);
        for mut p in [bind(false), observe(false)] {
            p["panic"] = json!("unwind");
            assert_eq!(run(p.clone(), &err), Unsupported);
            p["panic"] = json!("abort");
            p["bodies"][0]["blocks"][0]["terminator"]["args"][1] = cp(3);
            assert_eq!(run(p, &err), Unsupported);
        }
    });
}

#[test]
fn edit_arity_precedes_reading_the_result() {
    use anneal_mir_eval::{LocalSlot, MachineState, StepOutcome, Terminator};

    on_targets(PTR64_TARGETS, |on| {
        let (receiver, allocations) = edit_receiver(on);
        let p = on.load(edit_program(&receiver, false, false));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let args = [ptr(7, 0), variant(0, &[Val::Unit])];
        let caller = CallerMemory { allocations };
        let mut st = MachineState::init_with_caller_mem(&p, 0, &args, caller, &config).unwrap();
        assert!(matches!(st.step(&p, &config), StepOutcome::Stepped { .. }));
        st.frames[0].locals[2] = LocalSlot::Immediate { val: None };
        for (n, expected) in [(1, FaultKind::Unsupported), (2, FaultKind::Undefined)] {
            let mut call = p.clone();
            let Terminator::CallVia { args, .. } = &mut call.bodies[0].blocks[0].terminator else {
                unreachable!()
            };
            args.truncate(n);
            // Even a malformed frame must propagate an earlier operand fault.
            let mut long = st.clone();
            long.frames[0].locals.push(LocalSlot::Dead);
            for mut state in [st.clone(), long] {
                let got = state.step(&call, &config);
                let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
                assert_eq!(fault.kind, expected, "{fault:?}");
            }
        }
    });
}

#[test]
fn edit_callback_rechecks_nested_loans_at_the_call() {
    use anneal_mir_eval::{MachineState, StepOutcome};

    on_targets(PTR64_TARGETS, |on| {
        let (receiver, allocations) = edit_receiver(on);
        let p = on.load(edit_program(&receiver, false, false));
        let config = EvalConfig::for_program(&p, None).unwrap();
        let args = [ptr(7, 0), variant(0, &[Val::Unit])];
        let caller = CallerMemory { allocations };
        let mut st = MachineState::init_with_caller_mem(&p, 0, &args, caller, &config).unwrap();
        assert!(matches!(st.step(&p, &config), StepOutcome::Stepped { .. }));
        let mut valid = st.clone();
        assert!(matches!(valid.step(&p, &config), StepOutcome::Stepped { .. }));

        // After moving the receiver into the environment, overlap its
        // shared service loan with the mutable root. Test the terminator
        // directly so the entry checks cannot mask the call-site check.
        let Ty::Ref { pointee, .. } = receiver else { unreachable!() };
        let mem = &mut st.mem.allocations;
        let Val::Tuple(mut fields) = read(on, mem, 7, &pointee) else { unreachable!() };
        fields[1] = ptr(1, 0);
        let allocation = mem.iter_mut().find(|a| a.alloc_id == 7).unwrap();
        *allocation = on.holding(7, &pointee, &Val::Tuple(fields));
        let got = st.step(&p, &config);
        let StepOutcome::Fault(fault) = got else { panic!("{got:?}") };
        assert_eq!(fault.kind, FaultKind::Undefined, "{fault:?}");
        assert_eq!(fault.ub_class, Some(UbClass::InvalidReferenceProduced));
    });
}

fn insert_program(abort: bool) -> Value {
    let refs = [page(), USIZE, hint()].map(|t| reference(SHARED, t));
    let env =
        word_struct(344, 3, &[(0, refs[0].clone()), (1, refs[1].clone()), (2, refs[2].clone())]);
    let ring = schema_walk::ring_types().0;
    let args = [reference(MUT, vacant()), env.clone()];
    let mut types = vec![run_ty(), env];
    types.extend_from_slice(&refs);
    types.extend([ring.clone(), vec_of(U8), batch(), range(USIZE), page(), hint()]);
    let loads: Vec<_> = refs
        .iter()
        .enumerate()
        .map(|(i, t)| assign(2 + i, usage(copy_place(1, &[field(i, t)]))))
        .collect();
    let default = |ty, dst, to| core_call(json!({"kind":"default_val", "ty":ty}), &[], dst, to);
    let deref = |i| copy_place(i, &[json!({"kind":"deref"})]);
    let initialize = [
        assign(7, build(&batch(), &[mv(5), mv(6)])),
        assign(
            8,
            json!({"kind":"aggregate_range","elem_ty":USIZE,"start":deref(3),"end":deref(3)}),
        ),
        assign(9, usage(deref(2))),
        assign(10, usage(deref(4))),
        assign(0, build(&run_ty(), &[mv(9), mv(10), mv(8), mv(7), constant(&U64, 42)])),
    ];
    let first = if abort { always_abort() } else { block(&loads, default(ring, 5, 1)) };
    let cb =
        body(1, &types, &[first, block(&[], default(vec_of(U8), 6, 2)), block(&initialize, ret())]);
    adapter("option_insert_with", &reference(MUT, run_ty()), &args, cb)
}

#[test]
fn insertion_writes_once_and_returns_the_field_in_the_original_slot() {
    on_targets(PTR64_TARGETS, |on| {
        let Ty::Enum(e) = hint() else { unreachable!() };
        let mode = Val::EnumVal { ty: e, variant: 1 };
        let root = Val::Tuple(usizes(&[11]));
        let mem = [
            on.holding(1, &vacant(), &variant(0, &[])),
            on.holding(2, &page(), &root),
            on.holding(3, &USIZE, &Val::usize_val(9)),
            on.holding(4, &hint(), &mode),
        ];
        let args = |idx| [ptr(1, 0), Val::Tuple(vec![ptr(2, 0), idx, ptr(4, 0)])];
        let inputs = args(ptr(3, 0));
        let (got, after) = on.run(insert_program(false), &inputs, &mem);
        assert_eq!(got, Returned(ptr(1, 8)));
        let items = pair(pair(empty_vec(8), Val::usize_val(0)), empty_vec(1));
        let run = Val::Tuple(vec![root, mode, Val::range(9, 9), items, Val::u64(42)]);
        assert_eq!(read(on, &after, 1, &vacant()), variant(1, &[run]));
        assert_eq!(on.run(insert_program(true), &inputs, &mem).0, Aborted);
        assert_eq!(on.run(insert_program(true), &inputs, &after), (got, after.clone()));
        assert!(matches!(on.run(insert_program(false), &args(ptr(1, 8)), &after).0, Undefined(_)));
    });
}

#[test]
fn opaque_fallback_checks_even_the_unused_loan() {
    on_each_target(|on| {
        let service = opaque_handle();
        let loan = reference(SHARED, service.clone());
        let opt = choice(345, 3, &[None, Some(service.clone())]);
        let mem =
            [on.holding(1, &service, &token(1)), on.holding(2, &opt, &variant(1, &[token(2)]))];
        let borrow = |m| {
            let op = json!({"kind":"option_borrow","mutability":m,"inner":service});
            let args = [(reference(m, opt.clone()), ptr(2, 0))];
            call_for(on.name, &mem, &op, &args, &option(reference(m, service.clone()))).0
        };
        let field = ptr(2, words(1));
        assert_eq!(borrow(SHARED), Returned(some(field.clone())));
        assert_eq!(borrow(MUT), Unsupported);
        let run = |value, id| {
            let op = json!({"kind":"option_fallback","use_default":false});
            let args = [(option(loan.clone()), value), (loan.clone(), ptr(id, 0))];
            call_for(on.name, &mem, &op, &args, &loan).0
        };
        assert_eq!(run(none(), 1), Returned(ptr(1, 0)));
        assert_eq!(run(some(field.clone()), 1), Returned(field.clone()));
        assert!(matches!(run(some(field), 3), Undefined(_)));
    });
}

/// A lease mapper can only be created by a lookup with the matching cache,
/// service, and key arguments. Its environment borrows the local view.
fn lookup(cache: &Ty, index: Option<u64>, abort: bool) -> Value {
    let service = reference(SHARED, opaque_handle());
    let key = reference(SHARED, slice(U8));
    let view = word_struct(348, 2, &[(0, key.clone())]);
    let loan = reference(SHARED, view.clone());
    let env = word_struct(349, 2, &[(0, loan.clone()), (1, service.clone())]);
    let out = choice(350, 8, &[None, Some(lease_guard())]);
    let types = [out, cache.clone(), service, key, view.clone(), loan, env.clone(), option(USIZE)];
    let build_env = [
        assign(4, build(&view, &[mv(3)])),
        assign(5, json!({"kind":"ref","mutability":"shared","place":{"local":4,"projection":[]}})),
        assign(6, build(&env, &[mv(5), mv(2)])),
        assign(
            7,
            json!({"kind":"aggregate_option","variant_idx":usize::from(index.is_some()),
            "inner_ty":USIZE,"payload":index.map(|n| constant(&USIZE, n))}),
        ),
    ];
    let caller = body(
        3,
        &types,
        &[block(&build_env, via("option_map", &[mv(7), mv(6)], 0, 1)), block(&[], ret())],
    );
    let Ty::Struct(guard) = lease_guard() else { unreachable!() };
    let backing = &guard.fields[0];
    let mode = &guard.fields[3];
    let make = if abort {
        always_abort()
    } else {
        block(&[], core_call(json!({"kind":"default_val","ty":vec_of(U8)}), &[], 3, 1))
    };
    let unit = json!({"kind":"constant","ty":Ty::Unit,"lit":{"kind":"zero_sized"}});
    let result = [
        assign(4, aggregate(backing, 2, &[mv(3)])),
        assign(5, aggregate(mode, 0, &[])),
        assign(0, build(&lease_guard(), &[mv(4), cp(2), cp(2), mv(5), unit])),
    ];
    let types = [lease_guard(), env, USIZE, vec_of(U8), backing.clone(), mode.clone()];
    let cb = body(2, &types, &[make, block(&result, ret())]);
    let mut p = program(&[caller, cb]);
    p["panic"] = json!("abort");
    p
}

fn cache_ty() -> Ty {
    let slot = choice(353, 2, &[None, Some(opaque_handle())]);
    word_struct(356, 4, &[(0, opaque_handle()), (1, opaque_handle()), (2, slot)])
}

#[test]
fn leased_lookup_checks_the_callback_before_selecting_a_branch() {
    on_targets(PTR64_TARGETS, |on| {
        let cache = cache_ty();
        let mem = [
            on.holding(1, &cache, &Val::Tuple(vec![token(1), token(2), variant(0, &[])])),
            on.holding(2, &opaque_handle(), &token(3)),
            alloc(3, SHARED, &[11, 12]),
        ];
        let cache = reference(SHARED, cache);
        let args = [ptr(1, 0), ptr(2, 0), slice_at(3, 0, 2)];
        let run = |p| on.run(p, &args, &mem).0;
        let guard = Val::Tuple(vec![
            variant(2, &[empty_vec(1)]),
            Val::usize_val(13),
            Val::usize_val(13),
            variant(0, &[]),
            Val::Unit,
        ]);
        assert_eq!(run(lookup(&cache, None, true)), Returned(variant(0, &[])));
        assert_eq!(run(lookup(&cache, Some(13), true)), Aborted);
        assert_eq!(run(lookup(&cache, Some(13), false)), Returned(variant(1, &[guard])));
        let mut wrong = lookup(&cache, None, false);
        wrong["bodies"][1]["local_tys"][2] = json!(U8);
        assert_eq!(run(wrong), Unsupported);
    });
}

#[test]
fn cursor_option_follows_only_the_active_path() {
    on_targets(PTR64_TARGETS, |on| {
        let cursor = read_cursor();
        let loan = reference(SHARED, cursor.clone());
        let opt = choice(361, 2, &[None, Some(loan.clone())]);
        let arg = (reference(SHARED, opt.clone()), ptr(1, 0));
        let op = json!({"kind":"option_is_some","inner":loan});
        let Ty::Enum(mode) = hint() else { unreachable!() };
        let run = |value, id| {
            let record = Val::Tuple(vec![
                Val::Tuple(usizes(&[11])),
                Val::Vec { ptr: at(id, 0), cap: 1, len: 1 },
                variant(1, &[position()]),
                token(8),
                Val::EnumVal { ty: mode.clone(), variant: 0 },
                Val::Bool(false),
                Val::Unit,
                Val::Unit,
            ]);
            let mem = [
                on.holding(1, &opt, &value),
                on.holding(2, &cursor, &record),
                on.holding(3, &array(frame(), 1), &frames(1)),
            ];
            call_for(on.name, &mem, &op, std::slice::from_ref(&arg), &Ty::Bool).0
        };
        let some = variant(1, &[ptr(2, 0)]);
        assert_eq!(run(variant(0, &[]), 4), Returned(Val::Bool(false)));
        assert_eq!(run(some.clone(), 3), Returned(Val::Bool(true)));
        assert!(matches!(run(some, 4), Undefined(_)));
        assert!(matches!(run(variant(1, &[ptr(4, 0)]), 3), Undefined(_)));
    });
}

#[test]
fn table_validates_each_service_and_keeps_the_release_queue_separate() {
    on_targets(PTR64_TARGETS, |on| {
        let (_, Ty::Ref { pointee: arc, .. }, mem) = schema_walk::transaction(on) else {
            unreachable!()
        };
        let tracker = Val::Tuple(vec![ptr(6, 0)]);
        let opaque = ty(json!({
            "kind":"opaque_handle", "id":364, "size":8, "align_log2":3, "field_offsets":[],
        }));
        let bytes = Val::Bytes(vec![AllocByte::Init { byte: 0, prov: None }; 8]);
        for (queue, value) in [(opaque, bytes), ((*arc).clone(), Val::Tuple(vec![ptr(8, 0)]))] {
            let table = word_struct(
                365,
                8,
                &[
                    (0, opaque_handle()),
                    (1, opaque_handle()),
                    (2, USIZE),
                    (3, queue.clone()),
                    (4, vec_of(U8)),
                    (7, (*arc).clone()),
                    (8, Ty::Unit),
                    (8, Ty::Unit),
                ],
            );
            for i in [2, 4] {
                let Ty::Struct(mut t) = table.clone() else { unreachable!() };
                let cell = |ty: Ty| Ty::UnsafeCell { inner: Box::new(ty) };
                t.fields[i] = if i == 2 { cell(USIZE) } else { vec_of(cell(U8)) };
                assert!(!admits(1, &[Ty::Unit, reference(MUT, Ty::Struct(t))]));
            }
            let locals = [Ty::Unit, reference(MUT, table.clone())];
            assert!(admits(1, &locals));
            let status = |temp| [Ty::Unit, locals[1].clone(), USIZE, Ty::Unit, Ty::Bool, temp];
            // Table methods use the ordinary receiver rule even with the
            // same number of temporaries as cursor status inspection.
            assert!(admits(2, &status(locals[1].clone())));
            assert!(admits(1, &status(reference(MUT, USIZE))));
            assert!(admits(2, &status(reference(SHARED, USIZE))));
            let split = |kind| reference(kind, slice(schema_walk::byte_cow()));
            assert!(admits(1, &[Ty::Unit, locals[1].clone(), split(SHARED)]));
            assert!(!admits(1, &[Ty::Unit, locals[1].clone(), split(MUT)]));
            assert!(!admits(1, &[reference(SHARED, USIZE), locals[1].clone()]));
            let bytes = reference(SHARED, slice(U8));
            let Ty::Struct(mut pair) = word_struct(393, 4, &[(0, bytes.clone()), (2, bytes)])
            else {
                unreachable!()
            };
            pair.lean_id = Some((7 << 32) + 393);
            let width = reference(SHARED, option(USIZE));
            let factory = word_struct(
                394,
                5,
                &[
                    (0, reference(SHARED, opaque_handle())),
                    (1, reference(SHARED, (*arc).clone())),
                    (2, width.clone()),
                    (3, width),
                    (4, reference(SHARED, vec_of(Ty::Struct(pair)))),
                ],
            );
            let accepts = |temp| admits(1, &[Ty::Unit, locals[1].clone(), temp]);
            // A split can be held locally, including in Result. The two page
            // handles must agree and the separator may borrow its bytes.
            let record = |right| {
                word_struct(
                    395,
                    5,
                    &[(0, opaque_handle()), (1, schema_walk::byte_cow()), (4, right)],
                )
            };
            let children = record(opaque_handle());
            let wrapped = |ok| choice(396, 6, &[Some(ok), Some(USIZE)]);
            assert!(accepts(children.clone()));
            assert!(accepts(wrapped(children.clone())));
            assert!(!admits(2, &[Ty::Unit, locals[1].clone(), children.clone()]));
            assert!(!admits(1, &[children, locals[1].clone()]));
            let Ty::OpaqueHandle(mut other) = opaque_handle() else { unreachable!() };
            other.id += 1;
            assert!(!accepts(record(Ty::OpaqueHandle(other))));
            assert!(!accepts(record(USIZE)));
            assert!(!accepts(wrapped(record(USIZE))));
            let (edit, _) = edit_receiver(on);
            let method = |temp| admits(1, &[Ty::Unit, edit.clone(), temp]);
            for t in [factory.clone(), reference(SHARED, factory.clone())] {
                assert!(accepts(t.clone()));
                assert!(method(t));
            }
            let writer = reference(MUT, factory);
            assert!(!accepts(writer.clone()));
            assert!(!method(writer));
            let failure = storage_failure();
            let status = choice(372, 4, &[Some(Ty::Bool), Some(failure.clone())]);
            for temp in [failure, status] {
                assert!(!admits(1, &[Ty::Unit, locals[1].clone(), reference(SHARED, temp)]));
            }
            let p = program(&[body(1, &locals, &[block(&[], ret())])]);
            let run = |buffer, bad| {
                let owner = Val::Tuple(vec![
                    token(1),
                    token(2),
                    Val::usize_val(2),
                    value.clone(),
                    buffer,
                    tracker.clone(),
                    Val::Unit,
                    Val::Unit,
                ]);
                let mut memory = vec![
                    mem[5].clone(),
                    on.holding(7, &table, &owner),
                    Allocation { alloc_id: 8, ..mem[5].clone() },
                ];
                if let Some(i) = bad {
                    memory[i as usize].bytes[8] = AllocByte::Init { byte: 0, prov: None };
                }
                on.run(p.clone(), &[ptr(7, 0)], &memory).0
            };
            assert_eq!(run(empty_vec(1), None), Returned(Val::Unit));
            for (index, id) in [(0, 6), (2, 8)] {
                if index == 2 && queue != *arc {
                    assert_eq!(run(empty_vec(1), Some(index)), Returned(Val::Unit));
                    continue;
                }
                assert!(matches!(run(empty_vec(1), Some(index)), Undefined(_)));
                let alias = Val::Vec { ptr: at(id, 0), cap: 0, len: 0 };
                assert!(matches!(run(alias, None), Undefined(_)));
            }
        }
    });
}

#[test]
fn a_nested_key_argument_cannot_borrow_the_transaction_root() {
    on_targets(PTR64_TARGETS, |on| {
        let (txn, _, mut mem) = schema_walk::transaction(on);
        let bytes = reference(SHARED, slice(U8));
        let slot = reference(SHARED, bytes.clone());
        let locals = [Ty::Unit, reference(MUT, txn), slot];
        let p = program(&[body(2, &locals, &[block(&[], ret())])]);
        mem.push(alloc(8, SHARED, &[7]));
        for id in [8, 1] {
            mem.push(on.holding(9, &bytes, &slice_at(id, 0, 1)));
            let got = on.run(p.clone(), &[ptr(7, 0), ptr(9, 0)], &mem).0;
            if id == 1 {
                assert!(matches!(got, Undefined(_)));
            } else {
                assert_eq!(got, Returned(Val::Unit));
            }
            mem.pop();
        }
    });
}

#[test]
fn a_seek_keeps_the_position_key_apart_from_the_cursor_fields() {
    on_targets(PTR64_TARGETS, |on| {
        let bytes = reference(SHARED, slice(U8));
        let pos = choice(366, 3, &[None, None, Some(bytes.clone()), Some(bytes)]);
        let opt = choice(371, 5, &[None, Some(leaf())]);
        let path = vec_of(frame());
        let env = word_struct(
            374,
            6,
            &[
                (0, reference(SHARED, page())),
                (1, reference(MUT, path.clone())),
                (2, reference(MUT, opt.clone())),
                (3, reference(MUT, opaque_handle())),
                (4, reference(MUT, hint())),
                (5, reference(SHARED, pos.clone())),
            ],
        );
        assert!(is_supported_v2_local_ty(&env));
        assert!(is_supported_v2_local_ty(&reference(MUT, env.clone())));
        assert!(is_supported_v2_local_ty(&reference(SHARED, env.clone())));
        let only_position = word_struct(375, 1, &[(0, reference(SHARED, pos.clone()))]);
        assert!(is_supported_v2_local_ty(&only_position));
        let Ty::Enum(mode) = hint() else { unreachable!() };
        let loans = Val::Tuple((1..=6).map(|id| ptr(id, 0)).collect());
        let locals = [Ty::Unit, reference(MUT, env.clone())];
        let p = program(&[body(1, &locals, &[block(&[], ret())])]);
        let run = |position| {
            let mem = [
                on.holding(1, &page(), &Val::Tuple(usizes(&[3]))),
                on.holding(2, &path, &empty_vec(8)),
                on.holding(3, &opt, &variant(0, &[])),
                on.holding(4, &opaque_handle(), &token(9)),
                on.holding(5, &hint(), &Val::EnumVal { ty: mode.clone(), variant: 1 }),
                on.holding(6, &pos, &position),
                on.holding(7, &env, &loans),
                alloc(8, SHARED, &[1]),
            ];
            on.run(p.clone(), &[ptr(7, 0)], &mem).0
        };
        for i in [0, 1] {
            assert_eq!(run(variant(i, &[])), Returned(Val::Unit));
        }
        for i in [2, 3] {
            assert_eq!(run(variant(i, &[slice_at(8, 0, 1)])), Returned(Val::Unit));
            assert!(matches!(run(variant(i, &[slice_at(4, 0, 1)])), Undefined(_)));
            assert!(matches!(run(variant(i, &[slice_at(9, 0, 1)])), Undefined(_)));
        }
    });
}

#[test]
fn a_nested_search_key_can_share_the_read_view() {
    on_targets(PTR64_TARGETS, |on| {
        let bytes = reference(SHARED, slice(U8));
        let slot = reference(SHARED, bytes.clone());
        let view = word_struct(375, 3, &[(0, bytes.clone()), (2, USIZE)]);
        let mem = [
            on.holding(1, &cache_ty(), &Val::Tuple(vec![token(1), token(2), variant(0, &[])])),
            on.holding(2, &bytes, &slice_at(3, 0, 2)),
            alloc(3, SHARED, &[11, 12]),
            on.holding(4, &view, &pair(slice_at(3, 0, 2), Val::usize_val(1))),
            on.holding(5, &bytes, &slice_at(3, 1, 2)),
        ];
        let nested = |id, ty, slot_id| {
            let locals = [Ty::Unit, reference(SHARED, ty), slot.clone()];
            let p = program(&[body(2, &locals, &[block(&[], ret())])]);
            on.run(p, &[ptr(id, 0), ptr(slot_id, 0)], &mem).0
        };
        for (id, ty) in [(1, cache_ty()), (4, view.clone())] {
            assert_eq!(nested(id, ty.clone(), 2), Returned(Val::Unit));
            assert!(matches!(nested(id, ty, 5), Undefined(_)));
        }

        // A plain accessor takes a direct key and can read its count.
        let locals = [USIZE, reference(SHARED, view), bytes];
        let count = copy_place(1, &[json!({"kind":"deref"}), field(1, &USIZE)]);
        let p = program(&[body(2, &locals, &[block(&[assign(0, usage(count))], ret())])]);
        let got = on.run(p, &[ptr(4, 0), slice_at(3, 0, 2)], &mem).0;
        assert_eq!(got, Returned(Val::usize_val(1)));
    });
}

#[test]
fn a_shared_path_iterator_only_advances_through_its_private_loan() {
    on_targets(PTR64_TARGETS, |on| {
        let (receiver, mut mem) = edit_receiver(on);
        mem.push(on.holding(8, &array(frame(), 2), &frames(2)));
        let vec = vec_of(frame());
        let view = reference(SHARED, slice(frame()));
        let iter = iterator(word_struct(376, 2, &[(0, view)]));
        let item = reference(SHARED, frame());
        let locals = [
            USIZE,
            receiver,
            vec.clone(),
            reference(SHARED, vec),
            iter.clone(),
            reference(MUT, iter),
            option(item.clone()),
            item.clone(),
        ];
        let borrow = |m, local| {
            json!({"kind":"ref", "mutability":m,
            "place":{"local":local,"projection":[]}})
        };
        let step = |bb| {
            block(
                &[assign(5, borrow(MUT, 4))],
                core_call(json!({"kind":"slice_next"}), &[mv(5)], 6, bb),
            )
        };
        let read = copy_place(7, &[json!({"kind":"deref"}), field(1, &USIZE)]);
        let blocks = [
            block(
                &[assign(3, borrow(SHARED, 2))],
                core_call(json!({"kind":"slice_iter"}), &[mv(3)], 4, 1),
            ),
            step(2),
            step(3),
            block(&[], core_call(json!({"kind":"option_unwrap","inner":item}), &[mv(6)], 7, 4)),
            block(&[assign(0, usage(read))], ret()),
        ];
        let mut p = program(&[body(2, &locals, &blocks)]);
        p["panic"] = json!("abort");
        let run = |p, len| {
            let args = [ptr(7, 0), Val::Vec { ptr: at(8, 0), cap: 2, len }];
            on.run(p, &args, &mem).0
        };
        assert_eq!(run(p.clone(), 2), Returned(Val::usize_val(21)));
        assert_eq!(run(p.clone(), 1), Aborted);
        // An ordinary projection cannot expose the iterator's slice.
        p["bodies"][0]["blocks"][2]["statements"][0]["value"]["place"]["projection"] =
            json!([field(0, &reference(SHARED, slice(frame())))]);
        assert_eq!(run(p, 2), Unsupported);
    });
}

fn read_cursor() -> Ty {
    word_struct(
        357,
        12,
        &[
            (0, page()),
            (1, vec_of(frame())),
            (4, choice(358, 5, &[None, Some(leaf())])),
            (9, opaque_handle()),
            (10, hint()),
            (11, Ty::Bool),
            (12, Ty::Unit),
            (12, Ty::Unit),
        ],
    )
}

fn admits(arity: usize, locals: &[Ty]) -> bool {
    admits_body(&program(&[body(arity, locals, &[block(&[], ret())])]))
}

fn admits_body(wire: &Value) -> bool {
    let program = CaptureInput::from_json_str(&wire.to_string()).unwrap().into_program();
    let config = EvalConfig::profile_v2(anneal_mir_eval::TargetEndian::Little);
    anneal_mir_eval::eval::validate_body_in_program(&program, &program.bodies[0], &config).is_ok()
}

// Exercise encode_bounds both directly and inside BtreeCursorRange::new,
// with the same keys and header as the Lean kernel cases.
fn check_encoded_ranges(program: &anneal_mir_eval::Program, config: &EvalConfig, on: Target) {
    let root = variant(1, &[Val::Tuple(vec![Val::u32(1), Val::u32(2), Val::u8(0)])]);
    let manager = Val::Bytes(alloc(0, SHARED, &[7; 8]).bytes);
    let unbounded = variant(2, &[]);
    for (encode, fixed, full) in
        [(272, false, false), (275, false, true), (278, true, false), (281, true, true)]
    {
        let mut memory = vec![];
        let mut arg = Val::Ptr(PtrVal { alloc_id: None, ..at(0, 1) });
        let (lo, hi): (&[u8], &[u8]) = if fixed {
            (&257u64.to_le_bytes(), &1024u64.to_le_bytes())
        } else {
            (&[8, 9], &[11, 12, 13])
        };
        if !full {
            arg = ptr(3, 0);
            let Ty::Ref { pointee, .. } = &program.bodies[encode].local_tys[1] else {
                unreachable!()
            };
            let keys = if fixed {
                pair(Val::u64(257), Val::u64(1024))
            } else {
                pair(slice_at(4, 0, 2), slice_at(5, 0, 3))
            };
            memory.push(Allocation { mutability: SHARED, ..on.holding(3, pointee, &keys) });
            if !fixed {
                memory.extend([alloc(4, SHARED, lo), alloc(5, SHARED, hi)]);
            }
        }

        for id in [encode, encode + 1] {
            let mut args = vec![arg.clone()];
            if id != encode {
                let Ty::Enum(hint) = &program.bodies[id].local_tys[4] else { unreachable!() };
                args.extend([
                    root.clone(),
                    manager.clone(),
                    Val::EnumVal { ty: hint.clone(), variant: 0 },
                ]);
            }
            let run = |allocations| {
                eval_body_with_caller_mem(
                    program,
                    id,
                    &args,
                    CallerMemory { allocations },
                    1_000,
                    config,
                )
            };
            if !fixed && !full {
                let bad = run(memory[..2].to_vec());
                assert_eq!(bad.steps_executed, 0);
                let Outcome::Fault(error) = bad.outcome else { panic!("missing backing") };
                assert_eq!(error.kind, FaultKind::Undefined);
            }
            let result = run(memory.clone());
            let Outcome::Returned(TerminalOut::Returned { ret, caller_mem }) = result.outcome
            else {
                panic!("body {id}: {:?}", result.outcome);
            };
            let bounds = if id == encode {
                let Val::Tuple(fields) = &ret else { panic!("{ret:?}") };
                fields.as_slice()
            } else {
                let Val::AdtVal { variant: 0, payload } = &ret else { panic!("{ret:?}") };
                let Val::Tuple(result) = &**payload else { panic!("{ret:?}") };
                let [Val::Tuple(fields)] = result.as_slice() else { panic!("{ret:?}") };
                assert_eq!(fields[0], root);
                assert_eq!(&fields[5..], &[variant(0, &[]), variant(0, &[]), Val::Bool(false)]);
                &fields[1..3]
            };
            assert_eq!(bounds.len(), 2);
            for (i, bytes) in [lo, hi].into_iter().enumerate() {
                if full {
                    assert_eq!(bounds[i], unbounded);
                    continue;
                }
                let Val::AdtVal { variant, payload } = &bounds[i] else { panic!("{bounds:?}") };
                assert_eq!(*variant, i);
                let Val::Tuple(items) = &**payload else { panic!("{payload:?}") };
                let [Val::Vec { ptr, cap, len }] = items.as_slice() else { panic!("{items:?}") };
                let buf = caller_mem
                    .allocations
                    .iter()
                    .find(|a| Some(a.alloc_id) == ptr.alloc_id)
                    .unwrap();
                assert!(buf.live && len <= cap);
                assert_eq!((*len as usize, ptr.offset_bytes), (bytes.len(), 0));
                assert_eq!(buf.bytes[..bytes.len()], alloc(0, SHARED, bytes).bytes);
            }
        }
    }
}

// The ordered census emits V2.program.json after checking the same
// 518 bodies with MirBodyAdmittedV2. The 41 service signatures have no
// executable blocks and must fail the interpreter's entry check.
#[test]
#[ignore = "set ANNEAL_TEST_REDB_RECEIPTS to the captures_pinned_redb_ordered output directory"]
fn pinned_redb_ordered_admission() {
    use anneal_mir_eval::eval::validate_body_in_program;

    let dir = std::path::PathBuf::from(std::env::var_os("ANNEAL_TEST_REDB_RECEIPTS").unwrap());
    let input = std::fs::read_to_string(dir.join("V2.program.json")).unwrap();
    let program = CaptureInput::from_json_str(&input).unwrap().into_program();
    assert_eq!(program.mir_profile_version, 2);
    let config = EvalConfig::profile_v2(anneal_mir_eval::TargetEndian::Little);
    let mut services = 0;
    let mut errors = Vec::new();
    for (i, body) in program.bodies.iter().enumerate() {
        let check = validate_body_in_program(&program, body, &config);
        if body.is_external {
            assert!(body.blocks.is_empty() && check.is_err(), "service {i}");
            services += 1;
        } else if let Err(error) = check {
            errors.push(format!("{i} {} {error:?}", body.identity));
        }
    }
    assert_eq!((program.bodies.len(), services), (518, 41));
    assert!(errors.is_empty(), "{}", errors.join("\n"));

    on_targets(&[X86_64], |on| check_encoded_ranges(&program, &config, on));

    // Match the kernel calls in writer/OrderedCases.lean using the
    // captured locals and blocks, including the callees of Default.
    let check = |id, args: &[Val], expected| {
        let caller = CallerMemory { allocations: vec![] };
        let answer = eval_body_with_caller_mem(&program, id, args, caller, 1_000, &config);
        let Outcome::Returned(TerminalOut::Returned { ret, caller_mem }) = answer.outcome else {
            panic!("body {id}: {:?}", answer.outcome);
        };
        assert_eq!(ret, expected, "body {id}");
        assert!(caller_mem.allocations.is_empty());
    };
    check(8, &[], pair(pair(empty_vec(8), Val::usize_val(0)), empty_vec(1)));
    check(9, &[], edit_state().1);
    let page = Val::Bytes(vec![AllocByte::Init { byte: 74, prov: None }; 32]);
    let frame = pair(page, Val::usize_val(13));
    check(169, std::slice::from_ref(&frame), frame.clone());
}

#[test]
fn appending_a_leaf_run_takes_a_shared_slice_of_indices() {
    on_targets(PTR64_TARGETS, |_| {
        let view = word_struct(381, 3, &[(0, reference(SHARED, slice(U8))), (2, USIZE)]);
        let mut locals = [
            Ty::Unit,
            reference(MUT, run_ty()),
            opaque_handle(),
            USIZE,
            reference(SHARED, slice(USIZE)),
            reference(SHARED, view),
            reference(SHARED, vec_of(schema_walk::byte_cow())),
        ];
        // The view alone now qualifies as a reference holder. Add a
        // borrowed builder so this specifically checks the call shape.
        assert!(is_supported_v2_local_ty(&locals[5]));
        assert!(!is_supported_v2_local_ty(&locals[6]));
        assert!(admits(4, &locals));
        assert!(!admits(3, &locals));
        locals[4] = reference(MUT, slice(USIZE));
        assert!(!admits(4, &locals));
        locals[4] = reference(SHARED, slice(U8));
        assert!(!admits(4, &locals));
    });
}

#[test]
fn edit_arguments_do_not_fall_back_to_transaction_inputs() {
    on_targets(PTR64_TARGETS, |on| {
        let (edit, _) = edit_receiver(on);
        let accepts = |t| admits(2, &[Ty::Unit, edit.clone(), reference(SHARED, t)]);
        assert!(accepts(slice(USIZE)));
        assert!(accepts(slice(U8)));
        assert!(!accepts(USIZE));
        assert!(!accepts(reference(SHARED, slice(U8))));

        let builder = reference(SHARED, vec_of(schema_walk::byte_cow()));
        let locals = [Ty::Unit, edit, builder];
        assert!(admits(1, &locals));
        assert!(!admits(2, &locals));
    });
}

#[test]
fn a_shared_writer_lends_only_shared_bytes() {
    on_targets(PTR64_TARGETS, |on| {
        let view = |m| word_struct(388, 3, &[(0, reference(m, slice(U8))), (2, USIZE)]);
        let reader = view(SHARED);
        assert!(admits(1, &[Ty::Unit, reference(SHARED, reader.clone())]));
        assert!(admits(1, &[Ty::Unit, reference(MUT, reader)]));
        let writer = view(MUT);
        assert!(admits(1, &[Ty::Unit, reference(MUT, writer.clone())]));
        let value = pair(slice_at(3, 0, 2), Val::usize_val(1));
        let mem = [
            on.holding(1, &writer, &value),
            on.holding(2, &writer, &value),
            alloc(3, MUT, &[8, 9]),
        ];
        let run = |m| {
            let locals =
                [Ty::Unit, reference(m, writer.clone()), reference(SHARED, writer.clone())];
            let p = program(&[body(2, &locals, &[block(&[], ret())])]);
            on.run(p, &[ptr(1, 0), ptr(2, 0)], &mem).0
        };
        assert_eq!(run(SHARED), Returned(Val::Unit));
        assert!(matches!(run(MUT), Undefined(_)));
    });
}

#[test]
fn a_shared_status_requires_the_cursor_and_matching_owned_result() {
    on_targets(PTR64_TARGETS, |_| {
        let result = choice(372, 4, &[Some(Ty::Bool), Some(storage_failure())]);
        let mut locals = [
            result.clone(),
            reference(MUT, read_cursor()),
            result.clone(),
            Ty::Unit,
            Ty::Bool,
            reference(SHARED, result),
        ];
        assert!(!is_supported_v2_local_ty(&locals[5]));
        assert!(!is_supported_v2_local_ty(&reference(SHARED, storage_failure())));
        assert!(admits(2, &locals));
        assert!(!admits(1, &locals));
        locals[0] = Ty::Unit;
        assert!(!admits(2, &locals));
        locals[0] = locals[2].clone();
        locals[1] = reference(MUT, page());
        assert!(!admits(2, &locals));
    });
}
