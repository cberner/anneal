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
    schema_walk::{opaque_handle, variant, vec_of},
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
fn none_or_checks_the_loan_and_only_invokes_a_present_predicate() {
    on_targets(PTR64_TARGETS, |on| {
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

fn empty_vec(align: u64) -> Val {
    Val::Vec {
        ptr: PtrVal { alloc_id: None, offset_bytes: align, width: IntWidth::Isize },
        cap: 0,
        len: 0,
    }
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
        block(&[], core_call(json!({"kind":"vec_new","elem":U8}), &[], 3, 1))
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
            assert!(accepts(factory.clone()));
            assert!(accepts(reference(SHARED, factory.clone())));
            assert!(!accepts(reference(MUT, factory)));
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
    let wire = program(&[body(arity, locals, &[block(&[], ret())])]);
    let program = CaptureInput::from_json_str(&wire.to_string()).unwrap().into_program();
    let config = EvalConfig::profile_v2(anneal_mir_eval::TargetEndian::Little);
    anneal_mir_eval::eval::validate_body_in_program(&program, &program.bodies[0], &config).is_ok()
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
