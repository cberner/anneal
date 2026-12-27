// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Private iterator states that run mapped collections on a branch.

use super::{
    schema_walk::{service, transaction, vec_of},
    targets::{PTR64_TARGETS, Target, on_targets, word_struct},
    *,
};

fn ret() -> Value {
    json!({"kind":"ret"})
}

fn make(dst: usize, ty: &Ty, fields: &[Value]) -> Value {
    assign(dst, json!({"kind":"aggregate_struct", "ty":ty, "fields":fields}))
}

fn borrow(dst: usize, src: usize, mutability: &str) -> Value {
    assign(dst, json!({"kind":"ref","mutability":mutability,"place":{"local":src,"projection":[]}}))
}

fn via(kind: &str, args: &[Value], dst: usize, target: usize) -> Value {
    json!({"kind":"call_via", "via":{"kind":kind}, "callee":1, "args":args,
        "dst":dst,"target":target,"unwind":"continue"})
}

fn call(kind: &str, args: &[Value], dst: usize, target: usize) -> Value {
    core_call(json!({"kind":kind}), args, dst, target)
}

fn page() -> Ty {
    word_struct(320, 2, &[(0, USIZE), (1, USIZE)])
}

fn spliced() -> Ty {
    strukt(321, 64, 4, &[(0, page()), (16, int(IntWidth::I128, false)), (32, option(vec_of(U8)))])
}

pub(super) fn child_mapper(out: &Ty, page: &Ty, env: Ty, item: Ty, panic: bool) -> Value {
    let ty = reference(SHARED, slice(U8));
    let locals = [out.clone(), env, item, page.clone(), option(ty.clone())];
    let mut blocks = vec![];
    if panic {
        blocks.push(block(
            &[],
            json!({"kind":"assert","cond":constant(&Ty::Bool,0),"expected":true,
            "msg":{"kind":"bounds_check"},"target":1,"unwind":"continue"}),
        ));
    }
    let sum = constant(&int(IntWidth::I128, false), 0);
    let stmts = [
        make(3, page, &[constant(&USIZE, 0), constant(&USIZE, 1)]),
        assign(4, json!({"kind":"aggregate_option","variant_idx":0,"inner_ty":ty})),
        assign(0, json!({"kind":"aggregate_tuple","fields":[mv(3),sum,mv(4)]})),
    ];
    blocks.push(block(&stmts, ret()));
    body(2, &locals, &blocks)
}

fn spliced_mapper(param: Ty, item: Ty) -> Value {
    let v = vec_of(U8);
    let u = int(IntWidth::I128, false);
    let locals = [spliced(), param, item, page(), option(v.clone())];
    let index = if locals[2] == USIZE { cp(2) } else { constant(&USIZE, 7) };
    let stmts = [
        make(3, &page(), &[index, constant(&USIZE, 8)]),
        assign(4, json!({"kind":"aggregate_option","variant_idx":0,"inner_ty":v})),
        make(0, &spliced(), &[mv(3), constant(&u, 11), mv(4)]),
    ];
    body(2, &locals, &[block(&stmts, ret())])
}

fn run_range(on: Target, extend: bool, start: u64, end: u64) -> Got {
    let (owner, _, mem) = transaction(on);
    let handle = reference(SHARED, service(41));
    let reader = word_struct(322, 4, &[(0, handle.clone()), (1, USIZE), (2, option(USIZE))]);
    let read = reference(SHARED, reader.clone());
    let env = word_struct(323, 1, &[(0, read.clone())]);
    let param = reference(MUT, env.clone());
    let map = iterator(word_struct(324, 3, &[(0, range(USIZE)), (2, env.clone())]));
    let item = if extend { spliced() } else { page() };
    let dst = vec_of(item.clone());
    let mut locals = vec![
        dst.clone(),
        reference(MUT, owner),
        handle,
        USIZE,
        option(USIZE),
        range(USIZE),
        reader.clone(),
        read,
        env.clone(),
        map,
    ];
    let init =
        [make(6, &reader, &[mv(2), mv(3), mv(4)]), borrow(7, 6, "shared"), make(8, &env, &[mv(7)])];
    let mut blocks = vec![block(&init, call("slice_map", &[mv(5), mv(8)], 9, 1))];
    let cb = if extend {
        locals.extend([dst.clone(), reference(MUT, dst), Ty::Unit]);
        blocks.push(block(&[], core_call(json!({"kind":"vec_new","elem":item}), &[], 10, 2)));
        blocks.push(block(&[borrow(11, 10, "mut")], via("extend_map", &[mv(11), mv(9)], 12, 3)));
        blocks.push(block(&[assign(0, usage(mv(10)))], ret()));
        spliced_mapper(param, USIZE)
    } else {
        blocks.push(block(&[], via("collect_map", &[mv(9)], 0, 2)));
        blocks.push(block(&[], ret()));
        let stmts = [make(0, &page(), &[cp(2), constant(&USIZE, 4)])];
        body(2, &[page(), param, USIZE], &[block(&stmts, ret())])
    };
    let mut p = program(&[body(5, &locals, &blocks), cb]);
    p["panic"] = json!("abort");
    let args = [ptr(7, 0), ptr(2, 0), Val::usize_val(5), none(), Val::range(start, end)];
    let (got, after) = on.run(p, &args, &mem);
    if let Returned(Val::Vec { ptr, len, .. }) = &got
        && *len != 0
    {
        assert_eq!(*len, end.saturating_sub(start));
        let buf = after.iter().find(|a| a.live && Some(a.alloc_id) == ptr.alloc_id).unwrap();
        let mut off = ptr.offset_bytes as usize;
        for i in start..end {
            let page = pair(Val::usize_val(i), Val::usize_val(if extend { 8 } else { 4 }));
            let value = if extend { Val::Tuple(vec![page, Val::u128(11), none()]) } else { page };
            let expected = on.holding(buf.alloc_id, &item, &value).bytes;
            assert_eq!(buf.bytes[off..off + expected.len()], expected, "index {i}");
            off += expected.len();
        }
    }
    got
}

#[test]
fn collected_and_extended_ranges_preserve_the_indices_in_order() {
    on_targets(PTR64_TARGETS, |on| {
        for extend in [false, true] {
            assert_eq!(run_range(on, extend, 0, u64::MAX), Aborted);
            for (start, end, n) in [(2, 5, 3), (3, 3, 0), (9, 0, 0)] {
                let got = run_range(on, extend, start, end);
                assert!(
                    matches!(got, Returned(Val::Vec{len,cap,..}) if len==n && cap>=len),
                    "extend={extend}, {start}..{end}: {got:?}"
                );
            }
        }
    });
}

/// IntoIter owns the original page/key vector. Its allocation is
/// retired exactly when the collection publishes the output vector.
#[test]
fn collect_consumes_the_whole_owning_iterator() {
    on_targets(PTR64_TARGETS, |on| {
        let (txn, _, mut mem) = transaction(on);
        let item = word_struct(328, 5, &[(0, page()), (2, vec_of(U8))]);
        let buf = vec_of(item.clone());
        let empty = strukt(329, 0, 0, &[]);
        let it = iterator(word_struct(330, 4, &[(0, buf.clone())]));
        let map = iterator(word_struct(331, 4, &[(0, buf.clone()), (3, empty.clone())]));
        let locals = [vec_of(spliced()), reference(MUT, txn), buf, empty.clone(), it, map];
        let init = make(3, &empty, &[]);
        let blocks = [
            block(&[init], call("vec_into_iter", &[mv(2)], 4, 1)),
            block(&[], call("slice_map", &[mv(4), mv(3)], 5, 2)),
            block(&[], via("collect_map", &[mv(5)], 0, 3)),
            block(&[], ret()),
        ];
        let child = pair(Val::usize_val(5), Val::usize_val(8));
        let key = Val::Vec { ptr: PtrVal { alloc_id: None, ..at(0, 1) }, cap: 0, len: 0 };
        mem.push(on.holding(8, &item, &pair(child, key)));
        let cb = spliced_mapper(reference(MUT, empty), item);
        let mut p = program(&[body(2, &locals, &blocks), cb]);
        p["panic"] = json!("abort");
        let src = Val::Vec { ptr: at(8, 0), cap: 1, len: 1 };
        let (got, after) = on.run(p, &[ptr(7, 0), src], &mem);
        assert!(matches!(got, Returned(Val::Vec { cap: 1, len: 1, .. })), "{got:?}");
        assert!(!after.iter().find(|a| a.alloc_id == 8).unwrap().live);
    });
}

fn borrow_field(src: usize, i: usize, ty: &Ty) -> Value {
    json!({"kind":"ref","mutability":"shared","place":{"local":src,"projection":[
        {"kind":"deref"}, field(i,ty)]}})
}

// Derive both slices from the actual entry and its two ranges. An
// invalid range must abort even when it belongs to the wrapped part.
fn entry_mapper(env: Ty, item: Ty, entry_ref: Ty, bytes: &Ty) -> Value {
    let data = vec_of(U8);
    let bounds = range(USIZE);
    let locals = [
        tuple(&[bytes.clone(), bytes.clone()]),
        reference(MUT, env),
        reference(SHARED, item),
        entry_ref.clone(),
        reference(SHARED, data.clone()),
        reference(SHARED, bounds.clone()),
        bounds.clone(),
        bytes.clone(),
        bytes.clone(),
    ];
    let mut blocks = vec![];
    for i in 0..2 {
        let fields = [
            assign(3, usage(copy_place(1, &[json!({"kind":"deref"}), field(0, &entry_ref)]))),
            assign(4, borrow_field(3, 1, &data)),
            assign(5, borrow_field(2, i, &bounds)),
        ];
        blocks.push(block(&fields, call("range_clone", &[mv(5)], 6, i * 2 + 1)));
        blocks.push(block(&[], call("vec_index_range", &[mv(4), mv(6)], 7 + i, i * 2 + 2)));
    }
    let take = assign(0, json!({"kind":"aggregate_tuple","fields":[mv(7),mv(8)]}));
    blocks.push(block(&[take], ret()));
    body(2, &locals, &blocks)
}

fn mapped_ring(on: Target, bad_end: u64) -> Got {
    let (txn, _, mut mem) = transaction(on);
    let (ring, item) = super::schema_walk::ring_types();
    let entry = word_struct(332, 7, &[(0, ring.clone()), (4, vec_of(U8))]);
    let entry_ref = reference(SHARED, entry.clone());
    let env = word_struct(333, 1, &[(0, entry_ref.clone())]);
    let view = reference(SHARED, slice(item.clone()));
    let it = iterator(word_struct(334, 4, &[(0, view.clone()), (2, view.clone())]));
    let map = iterator(word_struct(335, 5, &[(0, view.clone()), (2, view), (4, env.clone())]));
    let bytes = reference(SHARED, slice(U8));
    let Ty::Struct(mut stored) = word_struct(336, 4, &[(0, bytes.clone()), (2, bytes.clone())])
    else {
        unreachable!()
    };
    stored.lean_id = Some((7 << 32) + 336);
    let out = vec_of(Ty::Struct(stored));
    let locals = [
        USIZE,
        reference(MUT, txn),
        entry_ref.clone(),
        reference(SHARED, ring.clone()),
        it,
        env.clone(),
        map,
        out.clone(),
        reference(SHARED, out),
    ];
    let blocks = [
        block(&[assign(3, borrow_field(2, 0, &ring))], call("slice_iter", &[mv(3)], 4, 1)),
        block(&[make(5, &env, &[cp(2)])], call("slice_map", &[mv(4), mv(5)], 6, 2)),
        block(&[], via("collect_map", &[mv(6)], 7, 3)),
        block(&[borrow(8, 7, "shared")], call("vec_len", &[mv(8)], 0, 4)),
        block(&[], ret()),
    ];
    let cb = entry_mapper(env, item.clone(), entry_ref, &bytes);
    let mut p = program(&[body(2, &locals, &blocks), cb]);
    p["panic"] = json!("abort");

    let record =
        |i, j| on.holding(8, &item, &pair(Val::range(i, i + 1), Val::range(i + 1, j))).bytes;
    let mut slots = record(1, 3);
    slots.extend(record(2, bad_end));
    slots.resize(96, AllocByte::Uninit);
    slots.extend(record(0, 2));
    mem.push(Allocation { alloc_id: 8, align_log2: 3, mutability: MUT, live: true, bytes: slots });
    mem.push(Allocation { align_log2: 0, ..alloc(9, MUT, &[1, 2, 3, 4]) });
    let header = pair(Val::Vec { ptr: at(8, 0), cap: 4, len: 3 }, Val::usize_val(3));
    let data = Val::Vec { ptr: at(9, 0), cap: 4, len: 4 };
    mem.push(on.holding(10, &entry, &pair(header, data)));
    on.run(p, &[ptr(7, 0), ptr(10, 0)], &mem).0
}

#[test]
fn collect_visits_both_live_slices_of_a_wrapped_ring() {
    on_targets(PTR64_TARGETS, |on| {
        assert_eq!(mapped_ring(on, 4), Returned(Val::usize_val(3)));
        assert_eq!(mapped_ring(on, 5), Aborted);
    });
}

/// The captured reader stays live while each element is borrowed.
/// Distinct values expose a repeated first index or a byte stride.
#[test]
fn mapped_indices_use_the_element_stride() {
    on_targets(PTR64_TARGETS, |on| {
        let reader = word_struct(337, 2, &[(0, reference(SHARED, slice(U8)))]);
        let read = reference(SHARED, reader.clone());
        let env = word_struct(338, 1, &[(0, read.clone())]);
        let data = reference(SHARED, slice(USIZE));
        let iter = iterator(word_struct(339, 2, &[(0, data.clone())]));
        let map = iterator(word_struct(340, 3, &[(0, data.clone()), (2, env.clone())]));
        let locals = [USIZE, read, data, iter, env.clone(), map];
        let blocks = [
            block(&[], call("slice_iter", &[mv(2)], 3, 1)),
            block(&[make(4, &env, &[cp(1)])], call("slice_map", &[mv(3), mv(4)], 5, 2)),
            block(&[], via("mapped_sum", &[mv(5)], 0, 3)),
            block(&[], ret()),
        ];
        let item = copy_place(2, &[json!({"kind":"deref"})]);
        let cb = body(
            2,
            &[USIZE, reference(MUT, env), reference(SHARED, USIZE)],
            &[block(&[assign(0, usage(item))], ret())],
        );
        let mut p = program(&[body(2, &locals, &blocks), cb]);
        p["panic"] = json!("abort");
        let mut mem = on.memory();
        mem.push(on.holding(7, &reader, &Val::Tuple(vec![slice_at(1, 0, 2)])));
        let mut arr = on.holding(8, &USIZE, &Val::usize_val(17));
        arr.bytes.extend(on.holding(8, &USIZE, &Val::usize_val(25)).bytes);
        mem.push(arr);
        for (len, total) in [(0, 0), (1, 17), (2, 42)] {
            assert_eq!(
                on.run(p.clone(), &[ptr(7, 0), slice_at(8, 0, len)], &mem).0,
                Returned(Val::usize_val(total))
            );
        }
    });
}
