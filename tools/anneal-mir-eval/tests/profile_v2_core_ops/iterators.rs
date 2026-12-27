// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The operations of iterators with private state
//! (`Trusted.MirSemantics.Iterators`), and the uses of such an iterator that
//! would show its state.

use anneal_mir_eval::{StructLayout, UnionTy, decode_val, encode_val};

use super::{
    references_and_admission::{borrow, deref, ret},
    schema_walk::vec_of,
    targets::{PTR64_TARGETS, Target, on_each_target, on_targets, word_struct, words},
    *,
};

fn iterator_op(op: &str) -> Value {
    json!({ "kind": "iterator", "op": { "kind": op } })
}

/// `(usize, Option<usize>)`, which capture lowers to a struct.
fn hint_ty() -> Ty {
    word_struct(60, 3, &[(2, USIZE), (0, option(USIZE))])
}

fn bytes_iter() -> Ty {
    iterator(word_struct(61, 2, &[(0, reference(SHARED, slice(U8)))]))
}

/// A body that makes an iterator with the state `state` from its argument by
/// the operation `make`, borrows it as `&mut`, and makes each call of `ops`,
/// whose results are `rets`. It returns the result of the last call.
fn after((make, arg, state): (Value, Ty, Ty), ops: &[(Value, Option<u64>)], rets: &[Ty]) -> Value {
    let mut tys = vec![rets[rets.len() - 1].clone(), arg, state.clone()];
    let make = core_call(make, &[mv(1)], 2, 1);
    let mut blocks = vec![block(&[], make)];
    for (i, ((op, count), ret)) in ops.iter().zip(rets).enumerate() {
        let is_hint = op["op"]["kind"] == "size_hint";
        let mutability = if is_hint { SHARED } else { MUT };
        let receiver = tys.len();
        tys.push(reference(mutability, state.clone()));
        let borrow = json!({
            "kind": "ref", "mutability": mutability, "place": { "local": 2, "projection": [] },
        });
        let mut args = vec![mv(receiver)];
        args.extend(count.map(|n| constant(&USIZE, n)));
        let dst = if i + 1 == ops.len() { 0 } else { tys.len() };
        if dst != 0 {
            tys.push(ret.clone());
        }
        blocks.push(block(&[assign(receiver, borrow)], core_call(op.clone(), &args, dst, i + 2)));
    }
    blocks.push(block(&[], json!({ "kind": "ret" })));
    body(1, &tys, &blocks)
}

/// The result of the last of `ops` on an iterator over five bytes.
pub(super) fn last_of(on: Target, ops: &[(&str, Option<u64>)]) -> Got {
    let item = option(reference(SHARED, U8));
    let calls: Vec<_> = ops
        .iter()
        .map(|&(op, count)| match op {
            "next" => (json!({ "kind": "slice_next" }), None),
            _ => (iterator_op(op), count),
        })
        .collect();
    let rets: Vec<_> = ops
        .iter()
        .map(|(op, _)| if *op == "size_hint" { hint_ty() } else { item.clone() })
        .collect();
    let mem = [alloc(1, SHARED, &[1, 2, 3, 4, 5])];
    let make = (json!({ "kind": "slice_iter" }), reference(SHARED, slice(U8)), bytes_iter());
    on.run(program(&[after(make, &calls, &rets)]), &[slice_at(1, 0, 5)], &mem).0
}

pub(super) fn hint(n: u64) -> Got {
    Returned(pair(Val::usize_val(n), some(Val::usize_val(n))))
}

#[test]
fn slices_are_taken_from_both_ends() {
    let item = |offset| Returned(some(ptr(1, offset)));
    let (next, back) = (("next", None), ("slice_next_back", None));
    on_each_target(|on| {
        assert_eq!(last_of(on, &[back]), item(4));
        assert_eq!(last_of(on, &[back, back]), item(3));
        assert_eq!(last_of(on, &[next, back, next]), item(1));
        assert_eq!(last_of(on, &[next, back, next, back, next]), item(2));
        // Neither end yields an item twice.
        assert_eq!(last_of(on, &[next, back, next, back, next, back]), Returned(none()));
        assert_eq!(last_of(on, &[back, back, back, back, back, next]), Returned(none()));
    });
}

#[test]
fn nth_skips_items_and_counts_from_the_front() {
    let nth = |n| ("slice_nth", Some(n));
    on_each_target(|on| {
        assert_eq!(last_of(on, &[nth(0)]), Returned(some(ptr(1, 0))));
        assert_eq!(last_of(on, &[nth(3)]), Returned(some(ptr(1, 3))));
        assert_eq!(last_of(on, &[nth(1), nth(1)]), Returned(some(ptr(1, 3))));
        // Past the end, the iterator is empty afterwards.
        assert_eq!(last_of(on, &[nth(5)]), Returned(none()));
        assert_eq!(last_of(on, &[nth(TargetLayout::current().usize_max())]), Returned(none()));
        assert_eq!(last_of(on, &[nth(9), ("next", None)]), Returned(none()));
    });
}

#[test]
fn size_hint_is_the_number_of_items_left() {
    let hinted = ("size_hint", None);
    on_each_target(|on| {
        assert_eq!(last_of(on, &[hinted]), hint(5));
        assert_eq!(last_of(on, &[("next", None), ("slice_next_back", None), hinted]), hint(3));
        assert_eq!(last_of(on, &[("slice_nth", Some(1)), hinted]), hint(3));
        assert_eq!(last_of(on, &[("slice_nth", Some(7)), hinted]), hint(0));
    });
}

/// A shared query uses the position of a reversible range iterator.
/// The page-bound iterator still owns the entire buffer before Map.
#[test]
fn size_hint_before_rev_and_map() {
    on_targets(PTR64_TARGETS, |on| {
        let pair = word_struct(71, 4, &[(0, range(USIZE)), (2, range(USIZE))]);
        let buf = vec_of(pair.clone());
        let cursor = iterator(word_struct(72, 4, &[(0, buf.clone()), (3, USIZE)]));
        let make = (json!({ "kind": "vec_into_iter" }), buf, cursor);
        let next = (json!({ "kind": "vec_into_iter_next" }), None);
        let query = (iterator_op("size_hint"), None);
        let item = tagged(76, 40, 3, &[word_struct(77, 5, &[]), word_struct(78, 5, &[(1, pair)])]);
        let mut data = alloc(1, MUT, &[0; 96]);
        data.bytes.resize(128, AllocByte::Uninit);
        let args = [Val::Vec { ptr: at(1, 0), cap: 4, len: 3 }];
        let mem = [data];
        for (consumed, expected) in [(1, 2), (3, 0)] {
            let mut ops = vec![next.clone(); consumed];
            let mut types = vec![item.clone(); consumed];
            ops.push(query.clone());
            types.push(hint_ty());
            let b = after(make.clone(), &ops, &types);
            assert_eq!(on.run(program(&[b]), &args, &mem).0, hint(expected));
        }

        let page = word_struct(73, 2, &[(0, USIZE), (1, USIZE)]);
        let bound = word_struct(74, 5, &[(0, page), (2, vec_of(U8))]);
        let buf = vec_of(bound.clone());
        let cursor = iterator(word_struct(75, 4, &[(0, buf.clone())]));
        let make = (json!({ "kind": "vec_into_iter" }), buf, cursor);
        let b = after(make, &[query], &[hint_ty()]);
        let row = Val::Tuple(vec![Val::Tuple(vec![Val::usize_val(7); 2]), vec_at(2, 1)]);
        let mut data = on.holding(1, &bound, &row);
        data.bytes.resize(80, AllocByte::Uninit);
        let mem = [data, byte_buffer(2, &[12])];
        let buf = Val::Vec { ptr: at(1, 0), cap: 2, len: 1 };
        assert_eq!(on.run(program(&[b]), &[buf], &mem).0, hint(1));
    });
}

/// `Rev<Iter>` is an ordinary struct around the iterator, whose methods borrow
/// the field. The items may be structs.
#[test]
fn an_adapter_borrows_the_iterator_in_it() {
    on_each_target(|on| {
        let entry = strukt(62, 2, 0, &[(0, U8), (1, U8)]);
        let entries = reference(SHARED, slice(entry.clone()));
        let iter = iterator(word_struct(63, 2, &[(0, entries.clone())]));
        let rev = word_struct(64, 2, &[(0, iter.clone())]);
        let tys = [
            option(reference(SHARED, entry)),
            entries,
            iter.clone(),
            rev.clone(),
            reference(MUT, rev.clone()),
            reference(MUT, iter.clone()),
        ];
        let wrap = json!({ "kind": "aggregate_struct", "ty": rev, "fields": [mv(2)] });
        let inner = [
            assign(3, wrap),
            assign(4, borrow("mut", 3, &[])),
            assign(5, borrow("mut", 4, &[deref(), field(0, &iter)])),
        ];
        let blocks = [
            block(&[], core_call(json!({ "kind": "slice_iter" }), &[mv(1)], 2, 1)),
            block(&inner, core_call(iterator_op("slice_next_back"), &[mv(5)], 0, 2)),
            block(&[], ret()),
        ];
        let mem = [alloc(1, SHARED, &[1, 2, 3, 4])];
        let got = on.run(program(&[body(1, &tys, &blocks)]), &[slice_at(1, 0, 2)], &mem).0;
        assert_eq!(got, Returned(some(ptr(1, 2))));
    });
}

/// The state of an iterator may move as a whole, but nothing reads or builds a
/// part of it. The same fields in a struct of the crate are ordinary data. A
/// block that capture has left out does not count, because it cannot run.
#[test]
fn nothing_looks_inside_an_iterator() {
    let bytes = reference(SHARED, slice(U8));
    let iter = bytes_iter();
    let own = strukt(65, 16, 3, &[(0, bytes.clone())]);
    let through = |state: &Ty, stmts: &[Value], ret_ty: &Ty| {
        let make = core_call(json!({ "kind": "slice_iter" }), &[cp(1)], 2, 1);
        let left_out = block(&[], json!({ "kind": "unsupported" }));
        let blocks = [block(&[], make), block(stmts, ret()), left_out];
        let tys = [ret_ty.clone(), bytes.clone(), iter.clone(), state.clone(), state.clone()];
        run(body(1, &tys, &blocks), &[slice_at(1, 0, 1)], &[alloc(1, SHARED, &[1])]).0
    };
    let build = |state: &Ty| {
        assign(3, json!({ "kind": "aggregate_struct", "ty": state, "fields": [cp(1)] }))
    };
    let moved = |from| assign(4, usage(mv(from)));
    let read = assign(0, usage(copy_place(4, &[field(0, &bytes)])));
    let unit = assign(0, json!({ "kind": "aggregate_tuple", "fields": [] }));
    let whole = [build(&own), moved(3), read.clone()];
    assert_eq!(through(&own, &whole, &bytes), Returned(slice_at(1, 0, 1)));
    assert_eq!(through(&iter, &[moved(2), unit.clone()], &Ty::Unit), Returned(Val::Unit));
    assert_eq!(through(&iter, &[build(&iter), unit], &Ty::Unit), Unsupported);
    assert_eq!(through(&iter, &[moved(2), read], &bytes), Unsupported);
}

/// A constant can have a type that no local has. No body reads the bytes of one
/// that holds the state of an iterator.
#[test]
fn nothing_looks_inside_a_constant_with_an_iterator() {
    let (items, bytes) = (array(USIZE, 1), array(U8, 24));
    let own = word_struct(65, 3, &[(0, USIZE), (1, USIZE), (2, items.clone())]);
    let transmute = |state: &Ty| {
        let lit = json!({ "kind": "rodata_bytes", "bytes": vec![json!({ "kind": "init", "byte": 1 }); 24] });
        let constant = json!({ "kind": "constant", "ty": state, "lit": lit });
        let cast = json!({
            "kind": "cast", "cast_kind": "transmute", "operand": constant, "ty": bytes,
        });
        run(body(0, std::slice::from_ref(&bytes), &[block(&[assign(0, cast)], ret())]), &[], &[]).0
    };
    assert_eq!(transmute(&own), Returned(u8s(&[1; 24])));
    assert_eq!(transmute(&array_iter_state(&items, 1)), Unsupported);
}

/// Neither does a body build a union that holds the state, or reach a field of
/// one: another field has the same bytes.
#[test]
fn nothing_looks_inside_a_union_with_an_iterator() {
    let items = array(USIZE, 3);
    let state = array_iter_state(&items, 3);
    let own = word_struct(65, 5, &[(0, USIZE), (1, USIZE), (2, items)]);
    let through = |state: &Ty, stmts: &dyn Fn(&Ty) -> Vec<Value>, ret_ty: &Ty| {
        let layout = json!({ "id": 66, "size": 40, "align_log2": 3, "field_offsets": [0, 0] });
        let shape = ty(json!({ "kind": "union", "layout": layout, "fields": [USIZE, state] }));
        run(body(0, &[ret_ty.clone(), shape.clone()], &[block(&stmts(&shape), ret())]), &[], &[]).0
    };
    let build = |shape: &Ty| {
        let val = constant(&USIZE, 7);
        let kind = "aggregate_union";
        assign(1, json!({ "kind": kind, "union_ty": shape, "field_idx": 0, "val": val }))
    };
    let unit = || assign(0, json!({ "kind": "aggregate_tuple", "fields": [] }));
    let read = || assign(0, usage(copy_place(1, &[field(0, &USIZE)])));
    let got = through(&own, &|shape| vec![build(shape), read()], &USIZE);
    assert_eq!(got, Returned(Val::usize_val(7)));
    assert!(matches!(through(&own, &|_| vec![read()], &USIZE), Undefined(_)));
    assert_eq!(through(&state, &|_| vec![unit()], &Ty::Unit), Returned(Val::Unit));
    assert_eq!(through(&state, &|shape| vec![build(shape), unit()], &Ty::Unit), Unsupported);
    assert_eq!(through(&state, &|_| vec![read()], &USIZE), Unsupported);
}

fn allocation(mem: &[Allocation], alloc_id: u64) -> &Allocation {
    mem.iter().find(|alloc| alloc.alloc_id == alloc_id).expect("known allocation")
}

/// The first `len` bytes of an allocation.
fn bytes_of(mem: &[Allocation], alloc_id: u64, len: usize) -> Vec<u8> {
    let alloc = allocation(mem, alloc_id);
    let init = |b: &AllocByte| match b {
        AllocByte::Init { byte, .. } => *byte,
        AllocByte::Uninit => panic!("uninitialized byte in allocation {alloc_id}"),
    };
    alloc.bytes[..len].iter().map(init).collect()
}

/// A buffer of values of type `elem`, whose alignment is `1 << align_log2`.
fn buffer(on: Target, alloc_id: u64, align_log2: u32, elem: &Ty, vals: &[Val]) -> Allocation {
    let encode = |val| encode_val(on.endian, elem, val, true).unwrap();
    let bytes = vals.iter().flat_map(encode).collect();
    Allocation { alloc_id, align_log2, mutability: MUT, bytes, live: true }
}

fn byte_buffer(alloc_id: u64, bytes: &[u8]) -> Allocation {
    Allocation { align_log2: 0, ..alloc(alloc_id, MUT, bytes) }
}

/// A full `Vec` of bytes, which has allocated only if it is not empty.
fn vec_at(alloc_id: u64, len: u64) -> Val {
    let unallocated = PtrVal { alloc_id: None, ..at(0, 1) };
    let ptr = if len == 0 { unallocated } else { at(alloc_id, 0) };
    Val::Vec { ptr, cap: len, len }
}

/// The ids of the allocations that are left.
fn live(mem: &[Allocation]) -> Vec<u64> {
    mem.iter().filter(|alloc| alloc.live).map(|alloc| alloc.alloc_id).collect()
}

fn array_iter_state(items: &Ty, len: u64) -> Ty {
    iterator(word_struct(69, 2 + len, &[(0, USIZE), (1, USIZE), (2, items.clone())]))
}

/// The result of the last of `ops` on `[10, 20, 30].into_iter()`.
pub(super) fn last_of_array(on: Target, ops: &[&str]) -> Got {
    let items = array(USIZE, 3);
    let make = (iterator_op("array_into_iter"), items.clone(), array_iter_state(&items, 3));
    let calls: Vec<_> = ops.iter().map(|op| (iterator_op(op), None)).collect();
    let ret = |op: &&str| if *op == "size_hint" { hint_ty() } else { option(USIZE) };
    let rets: Vec<_> = ops.iter().map(ret).collect();
    let arg = Val::Array([10, 20, 30].map(Val::usize_val).to_vec());
    on.run(program(&[after(make, &calls, &rets)]), &[arg], &[]).0
}

#[test]
fn an_array_gives_its_items_away_in_order() {
    on_each_target(|on| {
        for (count, item) in [(1, 10), (2, 20), (3, 30)] {
            let got = last_of_array(on, &["array_next"; 3][..count]);
            assert_eq!(got, Returned(some(Val::usize_val(item))));
        }
        assert_eq!(last_of_array(on, &["array_next"; 4]), Returned(none()));
        assert_eq!(last_of_array(on, &["array_next"; 6]), Returned(none()));
        assert_eq!(last_of_array(on, &["size_hint"]), hint(3));
        assert_eq!(last_of_array(on, &["array_next", "array_next", "size_hint"]), hint(1));
    });
}

/// The state of a `vec::IntoIter` over items of the given type, size, and
/// alignment.
fn into_iter_state(item: &Ty, size: u64, align_log2: u32) -> Ty {
    let slot = strukt(66, size, align_log2, &[]);
    let fields = [(0, vec_of(slot)), (3, USIZE), (4, array(item.clone(), 0))];
    iterator(word_struct(67, 4, &fields))
}

fn drain_state(item: &Ty) -> Ty {
    let drained = reference(MUT, vec_of(item.clone()));
    iterator(word_struct(68, 5, &[(0, drained), (1, USIZE), (2, USIZE), (3, USIZE)]))
}

/// Make an iterator in local `state` by the call `make`, call `next` on it
/// `count` times, and end with `last`, a terminator that goes on to the block
/// with the given index. It returns the last item.
fn iterate(
    on: Target,
    (make, next, last): (Value, &str, impl Fn(usize) -> Value),
    count: usize,
    tys: &[Ty],
    args: &[Val],
    mem: &[Allocation],
) -> (Got, Vec<Allocation>) {
    let state = args.len() + 1;
    let mut blocks = vec![block(&[], make)];
    for _ in 0..count {
        let call = core_call(iterator_op(next), &[mv(state + 1)], 0, blocks.len() + 1);
        blocks.push(block(&[assign(state + 1, borrow("mut", state, &[]))], call));
    }
    let end = blocks.len() + 1;
    blocks.push(block(&[assign(state + 1, borrow("mut", state, &[]))], last(end)));
    blocks.push(block(&[], json!({ "kind": "ret" })));
    let mut tys = tys.to_vec();
    tys.push(reference(MUT, tys[state].clone()));
    // A run without a call returns `None`.
    if count == 0 {
        let Ty::Option { elem } = &tys[0] else { unreachable!() };
        let none = json!({ "kind": "aggregate_option", "variant_idx": 0, "inner_ty": elem });
        blocks[1]["statements"].as_array_mut().unwrap().push(assign(0, none));
    }
    on.run(program(&[body(args.len(), &tys, &blocks)]), args, mem)
}

/// `count` items of `vec.into_iter()`, which is dropped afterwards.
pub(super) fn into_iter(
    on: Target,
    layout: (&Ty, u64, u32),
    vec: Val,
    count: usize,
    mem: &[Allocation],
) -> (Got, Vec<Allocation>) {
    into_iter_as(on, option(layout.0.clone()), layout, vec, count, mem)
}

/// [`into_iter`] with `ret` as the type `Option<item>`.
fn into_iter_as(
    on: Target,
    ret: Ty,
    (item, size, align_log2): (&Ty, u64, u32),
    vec: Val,
    count: usize,
    mem: &[Allocation],
) -> (Got, Vec<Allocation>) {
    let state = into_iter_state(item, size, align_log2);
    let tys = [ret, vec_of(item.clone()), state];
    let make = core_call(iterator_op("vec_into_iter"), &[mv(1)], 2, 1);
    let drop = |target| {
        json!({
            "kind": "drop", "place": { "local": 2, "projection": [] },
            "target": target, "unwind": "continue",
        })
    };
    iterate(on, (make, "vec_next", drop), count, &tys, &[vec], mem)
}

#[test]
fn a_vec_gives_its_items_away_in_order() {
    on_each_target(|on| {
        let mem = [byte_buffer(1, &[7, 8, 9]), byte_buffer(2, &[0])];
        let taken = |count| {
            let (got, mem) = into_iter(on, (&U8, 1, 0), vec_at(1, 3), count, &mem);
            // The iterator frees the buffer, however many items are left.
            assert_eq!(live(&mem), [2], "after {count} items");
            got
        };
        assert_eq!(taken(0), Returned(none()));
        for (count, item) in [(1, 7), (2, 8), (3, 9)] {
            assert_eq!(taken(count), Returned(some(Val::u8(item))));
        }
        assert_eq!(taken(4), Returned(none()));
        assert_eq!(taken(6), Returned(none()));
    });
}

/// An item takes what it owns with it. The iterator drops the items that are
/// left, and no others.
#[test]
fn items_with_buffers_have_one_owner() {
    on_each_target(|on| {
        let inner = vec_of(U8);
        let rows = [vec_at(2, 1), vec_at(3, 2), vec_at(4, 1)];
        let align_log2 = TargetLayout::current().pointer_align_log2;
        let layout = (&inner, words(3), align_log2);
        let mem = [
            buffer(on, 1, align_log2, &inner, &rows),
            byte_buffer(2, &[1]),
            byte_buffer(3, &[2, 3]),
            byte_buffer(4, &[4]),
        ];
        let taken = |count| {
            let (got, mem) = into_iter(on, layout, vec_at(1, 3), count, &mem);
            (got, live(&mem))
        };
        assert_eq!(taken(0), (Returned(none()), vec![]));
        assert_eq!(taken(1), (Returned(some(rows[0].clone())), vec![2]));
        // This body does not drop the item that it overwrites.
        assert_eq!(taken(2), (Returned(some(rows[1].clone())), vec![2, 3]));
        assert_eq!(taken(4), (Returned(none()), vec![2, 3, 4]));
    });
}

/// A move of an item is a typed copy, which loses the bytes of a union that no
/// field has data in.
#[test]
fn an_item_loses_the_padding_of_a_union() {
    on_each_target(|on| {
        let layout = StructLayout { id: 71, size: 2, align_log2: 1, field_offsets: vec![0, 0] };
        let padded = strukt(72, 2, 1, &[(0, U8)]);
        let union = Ty::Union(UnionTy { layout, fields: vec![U8, padded] });
        let mem = [Allocation { align_log2: 1, ..byte_buffer(1, &[7, 8, 9, 10]) }];
        let variants = [strukt(74, 4, 1, &[]), strukt(75, 4, 1, &[(2, union.clone())])];
        let ret = tagged(73, 4, 1, &variants);
        let (got, _) = into_iter_as(on, ret, (&union, 2, 1), vec_at(1, 2), 1, &mem);
        let bytes = vec![AllocByte::Init { byte: 7, prov: None }, AllocByte::Uninit];
        let payload = Box::new(Val::Tuple(vec![Val::Bytes(bytes)]));
        assert_eq!(got, Returned(Val::AdtVal { variant: 1, payload }));
    });
}

/// `count` items of `vec.drain(start..end)` for the `Vec<u8>` at allocation 1,
/// and then the drop of the `Drain`, unless it is `leaked`. The second result
/// is the contents of the `Vec`.
pub(super) fn drain(
    on: Target,
    bytes: &[u8],
    (start, end): (u64, u64),
    count: usize,
    leaked: bool,
) -> (Got, Vec<u8>) {
    let vec = vec_of(U8);
    let mem = [buffer(on, 1, 3, &vec, &[vec_at(2, bytes.len() as u64)]), byte_buffer(2, bytes)];
    let done = 4;
    let tys = [option(U8), reference(MUT, vec.clone()), range(USIZE), drain_state(&U8)];
    let make = core_call(iterator_op("vec_drain"), &[mv(1), mv(2)], 3, 1);
    let drop = |target| {
        if leaked {
            json!({ "kind": "goto", "block": target })
        } else {
            core_call(iterator_op("drain_drop"), &[mv(done)], done + 1, target)
        }
    };
    let state = drain_state(&U8);
    let tys = [&tys[..], &[reference(MUT, state), Ty::Unit]].concat();
    let args = [ptr(1, 0), Val::range(start, end)];
    let (got, mem) = iterate(on, (make, "drain_next", drop), count, &tys, &args, &mem);
    let left = decode_val(on.endian, &vec, &allocation(&mem, 1).bytes, true).unwrap();
    let Some(Val::Vec { len, .. }) = left else { panic!("not a `Vec`: {left:?}") };
    (got, bytes_of(&mem, 2, len as usize))
}

#[test]
fn draining_removes_a_range_and_keeps_the_rest() {
    let bytes = [1, 2, 3, 4, 5, 6];
    let item = |x| Returned(some(Val::u8(x)));
    on_each_target(|on| {
        let drain = |bytes: &[u8], range, count| drain(on, bytes, range, count, false);
        assert_eq!(drain(&bytes, (1, 4), 1), (item(2), vec![1, 5, 6]));
        assert_eq!(drain(&bytes, (1, 4), 3), (item(4), vec![1, 5, 6]));
        assert_eq!(drain(&bytes, (1, 4), 4), (Returned(none()), vec![1, 5, 6]));
        // The items that are left go away with the `Drain`.
        assert_eq!(drain(&bytes, (1, 4), 0), (Returned(none()), vec![1, 5, 6]));
        assert_eq!(drain(&bytes, (0, 6), 2), (item(2), vec![]));
        assert_eq!(drain(&bytes, (4, 6), 1), (item(5), vec![1, 2, 3, 4]));
        assert_eq!(drain(&bytes, (3, 3), 1), (Returned(none()), bytes.to_vec()));
        assert_eq!(drain(&[], (0, 0), 1), (Returned(none()), vec![]));
        // Leaking the `Drain` leaks the items and the rest.
        assert_eq!(super::iterators::drain(on, &bytes, (1, 4), 1, true), (item(2), vec![1]));
    });
}

/// Only `drain_drop` ends a `Drain`. A plain `Drop` must not pass for a drop of
/// a value without drop glue, which does nothing.
#[test]
fn a_drain_has_no_plain_drop() {
    on_each_target(|on| {
        let vec = vec_of(U8);
        let mem = [buffer(on, 1, 3, &vec, &[vec_at(2, 3)]), byte_buffer(2, &[1, 2, 3])];
        let tys = [Ty::Unit, reference(MUT, vec), range(USIZE), drain_state(&U8)];
        let make = core_call(iterator_op("vec_drain"), &[mv(1), mv(2)], 3, 1);
        let drop = json!({
            "kind": "drop", "place": { "local": 3, "projection": [] },
            "target": 2, "unwind": "continue",
        });
        let blocks = [block(&[], make), block(&[], drop), block(&[], ret())];
        let args = [ptr(1, 0), Val::range(0, 1)];
        let got = on.run(program(&[body(2, &tys, &blocks)]), &args, &mem).0;
        assert_eq!(got, Unsupported);
    });
}

#[test]
fn draining_outside_of_the_vec_panics() {
    on_each_target(|on| {
        let max = TargetLayout::current().usize_max();
        for range in [(2, 1), (0, 4), (4, 4), (max, max)] {
            let got = drain(on, &[1, 2, 3], range, 1, false);
            assert_eq!(got, (Unwound, vec![1, 2, 3]), "{range:?}");
        }
    });
}

/// A raw pointer to the field next to the state in a struct could reach it.
#[test]
fn a_body_with_an_iterator_has_no_raw_pointer() {
    let items = array(USIZE, 1);
    let own = word_struct(65, 3, &[(0, USIZE), (1, USIZE), (2, items.clone())]);
    for (state, want) in [(own, Returned(Val::Unit)), (array_iter_state(&items, 1), Unsupported)] {
        let outer = word_struct(66, 4, &[(0, state), (3, USIZE)]);
        let tys = [Ty::Unit, outer, raw(SHARED, USIZE)];
        assert_eq!(run(body(0, &tys, &[block(&[], ret())]), &[], &[]).0, want);
    }
}

/// The state of a slice iterator over one byte in allocation 1 with the fields
/// `rest` after the slice, and a value of it.
fn with_fields(rest: &[(u64, Ty, Val)]) -> (Ty, Val) {
    let (mut fields, mut vals) = (vec![(0, reference(SHARED, slice(U8)))], vec![slice_at(1, 0, 1)]);
    for (at, ty, val) in rest {
        fields.push((*at, ty.clone()));
        vals.push(val.clone());
    }
    (iterator(word_struct(61, 4, &fields)), Val::Tuple(vals))
}

/// An argument could have any count or width, also one that the library never
/// makes, so no parameter is an `Enumerate`, a `ChunksExact`, or an `Enumerate`
/// of one. A `Zip` has no such number.
#[test]
fn an_iterator_with_a_number_is_no_parameter() {
    let idle = |arg_count: usize, rest: &[(u64, Ty, Val)]| {
        let (ty, val) = with_fields(rest);
        let body = body(arg_count, &[Ty::Unit, ty], &[block(&[], ret())]);
        run(body, &vec![val; arg_count], &[alloc(1, SHARED, &[1])]).0
    };
    let number = |at| (at, USIZE, Val::usize_val(1));
    for rest in [&[number(2)][..], &[number(2), (3, Ty::Unit, Val::Unit)], &[number(2), number(3)]]
    {
        assert_eq!(idle(0, rest), Returned(Val::Unit));
        assert_eq!(idle(1, rest), Unsupported);
    }
    let bytes = (2, reference(SHARED, slice(U8)), slice_at(1, 0, 1));
    assert_eq!(idle(1, &[bytes]), Returned(Val::Unit));
}

/// The library's own methods run on the fields of any other `Enumerate`, which
/// starts to count at 0. A body makes no other one, neither from its fields nor
/// from other bytes, and takes none.
#[test]
fn an_enumerate_counts_from_zero() {
    let own = word_struct(62, 3, &[(0, range(USIZE)), (2, USIZE)]);
    let Ty::Struct(mut marked) = own.clone() else { unreachable!() };
    marked.lean_id = Some((5 << 32) + 62);
    let marked = Ty::Struct(marked);
    let idle = |ty: &Ty, stmts: &[Value]| {
        let tys = [Ty::Unit, ty.clone(), range(USIZE), array(USIZE, 3), USIZE];
        let ranges = json!({
            "kind": "aggregate_range", "elem_ty": USIZE,
            "start": constant(&USIZE, 2), "end": constant(&USIZE, 5),
        });
        let words = json!({
            "kind": "aggregate_array", "elem_ty": USIZE,
            "elems": [constant(&USIZE, 2), constant(&USIZE, 5), constant(&USIZE, 1)],
        });
        let stmts =
            [&[assign(2, ranges), assign(3, words), assign(4, usage(constant(&USIZE, 0)))], stmts];
        run(body(0, &tys, &[block(&stmts.concat(), ret())]), &[], &[]).0
    };
    let build = |ty: &Ty, count: Value| {
        assign(1, json!({ "kind": "aggregate_struct", "ty": ty, "fields": [cp(2), count] }))
    };
    let step = {
        let at = |i, ty: &Ty| copy_place(1, &[field(i, ty)]);
        [assign(4, usage(at(1, &USIZE))), assign(2, usage(at(0, &range(USIZE))))]
    };
    for (ty, only_zero) in [(&own, false), (&marked, true)] {
        let want = |refused| if refused { Unsupported } else { Returned(Val::Unit) };
        let zero = [&[build(ty, constant(&USIZE, 0))], &step[..]].concat();
        assert_eq!(idle(ty, &zero), Returned(Val::Unit));
        assert_eq!(idle(ty, &[build(ty, constant(&USIZE, 1))]), want(only_zero));
        assert_eq!(idle(ty, &[build(ty, cp(4))]), want(only_zero));
    }
    let transmute =
        json!({ "kind": "cast", "cast_kind": "transmute", "operand": cp(3), "ty": marked });
    assert_eq!(idle(&marked, &[assign(1, transmute)]), Unsupported);

    let takes = |ty: &Ty| {
        let val = Val::Tuple(vec![Val::Range { start: 2, end: 5 }, Val::usize_val(7)]);
        run(body(1, &[Ty::Unit, ty.clone()], &[block(&[], ret())]), &[val], &[]).0
    };
    assert_eq!(takes(&own), Returned(Val::Unit));
    assert_eq!(takes(&marked), Unsupported);
}

/// The items that a `Windows` has left are not the elements of its slice.
#[test]
fn windows_have_no_hint() {
    let hint_of = |state: Ty, val: Val, mem: Allocation| {
        let borrow = json!({
            "kind": "ref", "mutability": SHARED, "place": { "local": 1, "projection": [] },
        });
        let call = core_call(iterator_op("size_hint"), &[mv(2)], 0, 1);
        let tys = [hint_ty(), state.clone(), reference(SHARED, state)];
        let blocks = [block(&[assign(2, borrow)], call), block(&[], ret())];
        run(body(1, &tys, &blocks), &[val], &[mem]).0
    };
    let (iter, val) = with_fields(&[]);
    assert_eq!(hint_of(iter, val, alloc(1, SHARED, &[1])), hint(1));
    let slots = reference(SHARED, slice(USIZE));
    let width = Ty::NonZero(IntTy { width: IntWidth::Isize, signed: false });
    let windows = iterator(word_struct(61, 3, &[(0, slots), (2, width)]));
    let val = Val::Tuple(vec![slice_at(1, 0, 3), Val::usize_val(2)]);
    assert_eq!(hint_of(windows, val, alloc(1, SHARED, &[0; 24])), Unsupported);
}

/// A caller cannot pass the state of an iterator that owns items, and no other
/// type has its operations.
#[test]
fn owning_iterators_stay_in_their_body() {
    let idle =
        |arg_count, state: &Ty| body(arg_count, &[Ty::Unit, state.clone()], &[block(&[], ret())]);
    // Another body makes the iterator, which tells its state from a crate's own
    // struct.
    let make_array = core_call(iterator_op("array_into_iter"), &[mv(1)], 2, 1);
    let make_iter = core_call(iterator_op("vec_into_iter"), &[mv(1)], 2, 1);
    let make_drain = core_call(iterator_op("vec_drain"), &[mv(1), mv(2)], 3, 1);
    let vec = vec_of(U8);
    let items = array(USIZE, 1);
    let array_tys = [Ty::Unit, items.clone(), array_iter_state(&items, 1)];
    let into_iter_tys = [Ty::Unit, vec.clone(), into_iter_state(&U8, 1, 0)];
    let drain_tys = [Ty::Unit, reference(MUT, vec), range(USIZE), drain_state(&U8)];
    for (make, tys) in
        [(make_array, &array_tys[..]), (make_iter, &into_iter_tys), (make_drain, &drain_tys)]
    {
        let state = tys.last().unwrap();
        let make = body(tys.len() - 2, tys, &[block(&[], make), block(&[], ret())]);
        let run = |entry, args: &[Val]| run_program(&program(&[entry, make.clone()]), args, &[]).0;
        assert_eq!(run(idle(0, state), &[]), Returned(Val::Unit));
        assert_eq!(run(idle(1, state), &[Val::Unit]), Unsupported);
    }
    for op in ["array_into_iter", "array_next", "vec_into_iter", "vec_next"] {
        assert_eq!(call(iterator_op(op), &[(USIZE, Val::usize_val(0))], &U8), Unsupported);
    }
    for op in ["vec_drain", "drain_next", "drain_drop"] {
        assert_eq!(call(iterator_op(op), &[(USIZE, Val::usize_val(0))], &U8), Unsupported);
    }
    // The state holds an array of the same length and type.
    let state = array_iter_state(&items, 1);
    let isize = int(IntWidth::Isize, true);
    for (arg, len, want) in
        [(items, 1, hint(1)), (array(USIZE, 2), 2, Unsupported), (array(isize, 1), 1, Unsupported)]
    {
        let make = (iterator_op("array_into_iter"), arg, state.clone());
        let hinted = after(make, &[(iterator_op("size_hint"), None)], &[hint_ty()]);
        let arg = Val::Array(vec![Val::usize_val(7); len]);
        assert_eq!(run(hinted, &[arg], &[]).0, want);
    }
    // The slots of the state need the size and the alignment of an item.
    on_each_target(|on| {
        let mem = [byte_buffer(1, &[7, 8, 9])];
        for (size, align_log2) in [(2, 0), (1, 1)] {
            let (got, _) = into_iter(on, (&U8, size, align_log2), vec_at(1, 3), 1, &mem);
            assert_eq!(got, Unsupported);
        }
    });
}
