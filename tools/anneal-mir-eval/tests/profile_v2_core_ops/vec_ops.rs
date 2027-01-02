// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `VecOp`, `BTreeSetOp`, and operations on values that own buffers, compared
//! with what the standard library does.

use std::{collections::BTreeSet, fmt::Debug};

use anneal_mir_eval::{FloatWidth, TargetLayout, decode_val};

use super::{
    library_ops::ordering,
    schema_walk::vec_of,
    targets::{PTR64_TARGETS, Target, on_each_target, on_targets, word_struct},
    *,
};

/// `BTreeSet<u8>`.
pub(super) fn set_ty() -> Ty {
    word_struct(99, 3, &[(0, vec_of(U8))])
}

/// The memory of a caller that holds the given `Vec<u8>`s. The handle of the
/// one at index `i` is allocation `2 * i + 1`, and its buffer the one after.
fn memory(on: Target, vecs: &[&[u8]]) -> Vec<Allocation> {
    let mut mem = Vec::new();
    for (i, elems) in vecs.iter().enumerate() {
        let (id, len) = (2 * i as u64 + 1, elems.len() as u64);
        assert!(!elems.is_empty(), "an empty `Vec` has no buffer");
        let handle = Val::Vec { ptr: at(id + 1, 0), cap: len, len };
        mem.push(on.holding(id, &vec_of(U8), &handle));
        mem.push(Allocation { align_log2: 0, ..alloc(id + 1, MUT, elems) });
    }
    mem
}

/// The elements that `ptr` points to.
fn elems(mem: &[Allocation], ptr: PtrVal, len: u64) -> Vec<u8> {
    if len == 0 {
        return Vec::new();
    }
    let buffer = mem.iter().find(|a| Some(a.alloc_id) == ptr.alloc_id && a.live).expect("live");
    let start = ptr.offset_bytes as usize;
    let bytes = buffer.bytes[start..start + len as usize].iter();
    let byte = |b: &AllocByte| match b {
        AllocByte::Init { byte, .. } => *byte,
        AllocByte::Uninit => panic!("uninitialized element"),
    };
    bytes.map(byte).collect()
}

fn vec_elems(mem: &[Allocation], val: &Val) -> Vec<u8> {
    let Val::Vec { ptr, cap, len } = val else { panic!("{val:?}") };
    assert!(len <= cap);
    elems(mem, *ptr, *len)
}

/// The `Vec<elem>` whose handle is allocation `id`.
fn vec_val(on: Target, mem: &[Allocation], id: u64, elem: Ty) -> Val {
    let bytes = &mem.iter().find(|a| a.alloc_id == id).unwrap().bytes;
    decode_val(on.endian, &vec_of(elem), bytes, true).unwrap().unwrap()
}

/// The elements of the `Vec<u8>` whose handle is allocation `id`.
fn vec_at(on: Target, mem: &[Allocation], id: u64) -> Vec<u8> {
    vec_elems(mem, &vec_val(on, mem, id, U8))
}

fn vec_op(kind: &str, fields: Value) -> Value {
    let mut op = fields;
    op["kind"] = json!(kind);
    json!({ "kind": "vec", "op": op })
}

fn the_vec(m: Mutability) -> (Ty, Val) {
    (reference(m, vec_of(U8)), ptr(1, 0))
}

fn count(n: usize) -> (Ty, Val) {
    (USIZE, Val::usize_val(n as u64))
}

/// The capacity of the `Vec<u8>` whose handle is allocation `id`.
fn cap_at(on: Target, mem: &[Allocation], id: u64) -> usize {
    let Val::Vec { cap, .. } = vec_val(on, mem, id, U8) else { panic!("not a `Vec`") };
    cap as usize
}

/// Run the operation `kind` on `&mut v` and `args`, and compare it with `real`
/// on a `Vec` of the same elements. `None` stands for a panic. The capacities
/// must agree, too, because raw pointers can read the words of a `Vec`.
#[track_caller]
fn check_mut<R: Debug + PartialEq>(
    on: Target,
    v: &[u8],
    kind: &str,
    args: &[(Ty, Val)],
    ret: &Ty,
    read: impl Fn(Val) -> R,
    real: impl Fn(&mut Vec<u8>) -> Option<R>,
) {
    let mut all = vec![the_vec(MUT)];
    all.extend_from_slice(args);
    let mut want = v.to_vec();
    let op = vec_op(kind, json!({}));
    let (got, mem) = call_for(on.name, &memory(on, &[v]), &op, &all, ret);
    match (real(&mut want), got) {
        (Some(val), Returned(got)) => assert_eq!(read(got), val, "{kind} of {v:?}, {args:?}"),
        (None, Unwound) => {}
        (_, got) => panic!("{kind} of {v:?}, {args:?}: {got:?}"),
    }
    assert_eq!(vec_at(on, &mem, 1), want, "after {kind} of {v:?}, {args:?}");
    assert_eq!(cap_at(on, &mem, 1), want.capacity(), "after {kind} of {v:?}, {args:?}");
}

fn unit(val: Val) {
    assert_eq!(val, Val::Unit);
}

fn byte(val: Val) -> u8 {
    let Val::Scalar(sv) = val else { panic!("{val:?}") };
    sv.bits as u8
}

fn move_elements(on: Target, v: &[u8]) {
    let pop = |val| match val {
        Val::OptionVal(val) => val.map(|val| byte(*val)),
        other => panic!("{other:?}"),
    };
    check_mut(on, v, "pop", &[], &option(U8), pop, |v| Some(v.pop()));
    check_mut(on, v, "clear", &[], &Ty::Unit, unit, |v| {
        v.clear();
        Some(())
    });
    for i in 0..=v.len() + 1 {
        let idx = [count(i)];
        check_mut(on, v, "truncate", &idx, &Ty::Unit, unit, |v| {
            v.truncate(i);
            Some(())
        });
        check_mut(on, v, "remove", &idx, &U8, byte, |v| (i < v.len()).then(|| v.remove(i)));
        let swap_remove = |v: &mut Vec<u8>| (i < v.len()).then(|| v.swap_remove(i));
        check_mut(on, v, "swap_remove", &idx, &U8, byte, swap_remove);
        let args = [count(i), (U8, Val::u8(9))];
        let insert = |v: &mut Vec<u8>| (i <= v.len()).then(|| v.insert(i, 9));
        check_mut(on, v, "insert", &args, &Ty::Unit, unit, insert);
    }
}

#[test]
fn elements_move_as_in_a_real_vec() {
    let all = [3, 1, 4, 1, 5];
    on_each_target(|on| (1..=all.len()).for_each(|len| move_elements(on, &all[..len])));
}

#[test]
fn an_empty_vec_pops_nothing() {
    let empty = Val::Vec { ptr: PtrVal { alloc_id: None, ..at(0, 1) }, cap: 0, len: 0 };
    let blocks = [
        block(
            &[assign(
                2,
                json!({ "kind": "ref", "mutability": "mut",
                        "place": { "local": 1, "projection": [] } }),
            )],
            core_call(vec_op("pop", json!({})), &[mv(2)], 0, 1),
        ),
        block(&[], json!({ "kind": "ret" })),
    ];
    let tys = [option(U8), vec_of(U8), reference(MUT, vec_of(U8))];
    on_each_target(|on| {
        let program = program(&[body(1, &tys, &blocks)]);
        let got = on.run(program, std::slice::from_ref(&empty), &[]).0;
        assert_eq!(got, Returned(none()));
    });
}

/// Elements without a size take no memory, but the length is a `usize`.
#[test]
fn a_vec_has_at_most_usize_max_elements() {
    on_each_target(|on| {
        let insert_into = |len| {
            let empty = PtrVal { alloc_id: None, ..at(0, 1) };
            let vec = on.holding(1, &vec_of(Ty::Unit), &Val::Vec { ptr: empty, cap: 0, len });
            let arg = (reference(MUT, vec_of(Ty::Unit)), ptr(1, 0));
            let args = [arg, count(0), (Ty::Unit, Val::Unit)];
            let op = vec_op("insert", json!({}));
            let (got, mem) = call_for(on.name, &[vec], &op, &args, &Ty::Unit);
            let Val::Vec { len, .. } = vec_val(on, &mem, 1, Ty::Unit) else { panic!() };
            (got, len)
        };
        let max = TargetLayout::current().usize_max();
        assert_eq!(insert_into(max - 1), (Returned(Val::Unit), max));
        assert_eq!(insert_into(max), (Unwound, max));
    });
}

#[test]
fn a_vec_extends_another_vec_but_not_itself() {
    on_each_target(|on| {
        let mem = memory(on, &[&[1, 2], &[3, 4, 5]]);
        let extend = |src| {
            let args = [the_vec(MUT), (reference(SHARED, vec_of(U8)), ptr(src, 0))];
            call_for(on.name, &mem, &vec_op("extend_vec", json!({})), &args, &Ty::Unit)
        };
        let (got, mem) = extend(3);
        assert_eq!(got, Returned(Val::Unit));
        assert_eq!([1, 3].map(|id| vec_at(on, &mem, id)), [vec![1, 2, 3, 4, 5], vec![3, 4, 5]]);
        let mut real = vec![1u8, 2];
        real.extend(&vec![3, 4, 5]);
        assert_eq!([1, 3].map(|id| cap_at(on, &mem, id)), [real.capacity(), 3]);
        assert!(matches!(extend(1).0, Undefined(_)));
    });
}

fn index_by_ranges(on: Target) {
    let v = [1, 2, 3, 4];
    let mem = memory(on, &[&v]);
    let index = |ty: Ty, val: Val| {
        let op = vec_op("index_range", json!({ "mutability": "mut" }));
        let ret = reference(MUT, slice(U8));
        match call_for(on.name, &mem, &op, &[the_vec(MUT), (ty, val)], &ret).0 {
            Returned(Val::SlicePtr { ptr, len }) => Some(elems(&mem, ptr, len)),
            Unwound => None,
            other => panic!("{other:?}"),
        }
    };
    let bound = |n: u64| if n == 6 { TargetLayout::current().usize_max() } else { n };
    for lo in (0..=6).map(bound) {
        let from = Ty::RangeFrom { elem: Box::new(USIZE) };
        assert_eq!(index(from, Val::range_from(lo)), v.get(lo as usize..).map(<[u8]>::to_vec));
        let to = Ty::RangeTo { elem: Box::new(USIZE) };
        assert_eq!(index(to, Val::range_to(lo)), v.get(..lo as usize).map(<[u8]>::to_vec));
        let to_incl = word_struct(165, 1, &[(0, USIZE)]);
        let want = v.get(..=lo as usize).map(<[u8]>::to_vec);
        assert_eq!(index(to_incl, Val::Tuple(vec![Val::usize_val(lo)])), want);
        for hi in (0..=6).map(bound) {
            let want = v.get(lo as usize..hi as usize).map(<[u8]>::to_vec);
            assert_eq!(index(range(USIZE), Val::range(lo, hi)), want, "{lo}..{hi}");
            let closed = word_struct(166, 3, &[(0, USIZE), (1, USIZE), (2, Ty::Bool)]);
            let val = Val::Tuple(vec![Val::usize_val(lo), Val::usize_val(hi), Val::Bool(false)]);
            let want = v.get(lo as usize..=hi as usize).map(<[u8]>::to_vec);
            assert_eq!(index(closed, val), want, "{lo}..={hi}");
        }
    }
    assert_eq!(index(strukt(167, 0, 0, &[]), Val::Tuple(vec![])), Some(v.to_vec()));
}

#[test]
fn ranges_borrow_elements_of_a_vec() {
    on_each_target(index_by_ranges);
}

fn make_vecs(on: Target) {
    let from_elem = vec_op("from_elem", json!({ "elem": U8, "copies": true, "zeroes": true }));
    let from_slice = vec_op("from_slice", json!({ "elem": U8, "copies": true }));
    let made = |op, args: &[(Ty, Val)], mem: &[Allocation]| {
        let (got, mem) = call_for(on.name, mem, op, args, &vec_of(U8));
        let Returned(val @ Val::Vec { cap, len, .. }) = got else { panic!("{got:?}") };
        assert_eq!(cap, len);
        vec_elems(&mem, &val)
    };
    for n in 0..4 {
        assert_eq!(made(&from_elem, &[(U8, Val::u8(7)), count(n)], &[]), vec![7; n]);
        let src = (reference(SHARED, slice(U8)), slice_at(2, 0, n as u64));
        assert_eq!(made(&from_slice, &[src], &memory(on, &[&[1, 2, 3]])), &[1, 2, 3][..n]);
    }
    let huge = Val::usize_val(TargetLayout::current().isize_max_bytes());
    let args = [(U8, Val::u8(7)), (USIZE, huge)];
    assert_eq!(call_for(on.name, &[], &from_elem, &args, &vec_of(U8)).0, Unwound);
    let take = vec_op("mem_take", json!({ "ty": vec_of(U8) }));
    let mem = memory(on, &[&[1, 2, 3]]);
    let (got, mem) = call_for(on.name, &mem, &take, &[the_vec(MUT)], &vec_of(U8));
    let Returned(taken) = got else { panic!("{got:?}") };
    assert_eq!((vec_elems(&mem, &taken), vec_at(on, &mem, 1)), (vec![1, 2, 3], vec![]));
}

#[test]
fn new_vecs_have_buffers_of_their_size() {
    on_each_target(make_vecs);
}

/// `alloc` copies the bytes of scalars.
#[test]
fn a_clone_of_scalars_keeps_their_provenance() {
    let f32_ty = Ty::Float { width: FloatWidth::F32 };
    on_each_target(|on| {
        let mut mem = Allocation { align_log2: 2, ..alloc(1, SHARED, &[1, 2, 3, 4]) };
        mem.bytes[1] = AllocByte::Init { byte: 2, prov: Some(1) };
        for (elem, len) in [(U8, 4), (f32_ty.clone(), 1), (array(f32_ty.clone(), 1), 1)] {
            let args = [(reference(SHARED, slice(elem.clone())), slice_at(1, 0, len))];
            let op = vec_op("from_slice", json!({ "elem": elem, "copies": false }));
            let made = call_for(on.name, &[mem.clone()], &op, &args, &vec_of(elem));
            assert_eq!(buffer_of(made), mem.bytes);
        }
    });
}

/// The bytes in the buffer of the `Vec` that a call returned.
fn buffer_of((got, mem): (Got, Vec<Allocation>)) -> Vec<AllocByte> {
    let Returned(Val::Vec { ptr, .. }) = got else { panic!("{got:?}") };
    mem.into_iter().find(|a| Some(a.alloc_id) == ptr.alloc_id).unwrap().bytes
}

/// `struct S(u8, u16)`, whose second byte is padding.
fn padded() -> Ty {
    strukt(168, 4, 1, &[(0, U8), (2, U16)])
}

/// Copying bytes copies the padding, and cloning one by one does not.
#[test]
fn a_clone_keeps_the_padding_if_the_library_copies_bytes() {
    on_each_target(|on| {
        let mem = [Allocation { align_log2: 1, ..alloc(1, SHARED, &[1, 2, 3, 4]) }];
        let args = [(reference(SHARED, slice(padded())), slice_at(1, 0, 1))];
        for copies in [true, false] {
            let op = vec_op("from_slice", json!({ "elem": padded(), "copies": copies }));
            let mut want = mem[0].bytes.clone();
            if !copies {
                want[1] = AllocByte::Uninit;
            }
            assert_eq!(buffer_of(call_for(on.name, &mem, &op, &args, &vec_of(padded()))), want);
        }
    });
}

/// A `Vec` with one element of 16 KiB, which is half of what a `Vec` can hold
/// on a target with 16-bit pointers.
#[test]
fn a_push_to_a_full_vec_has_no_verdict_if_it_drops_a_buffer() {
    on_targets(&[MSP430], |on| {
        let big = |field: &Ty| strukt(169, 16384, 14, &[(0, field.clone())]);
        // Push `val` to a `Vec` that holds `held`.
        let push = |op: &Value, field: Ty, held: Val, val: Val| {
            let elem = big(&field);
            let mut held = on.holding(2, &field, &held).bytes;
            held.resize(16384, AllocByte::Uninit);
            let buffer = Allocation { align_log2: 14, bytes: held, ..alloc(2, MUT, &[]) };
            let vec_ty = vec_of(elem.clone());
            let full = Val::Vec { ptr: at(2, 0), cap: 1, len: 1 };
            let byte = Allocation { align_log2: 0, ..alloc(3, MUT, &[9]) };
            let mem = [on.holding(1, &vec_ty, &full), buffer, byte];
            let args = [(reference(MUT, vec_ty), ptr(1, 0)), (elem, Val::Tuple(vec![val]))];
            call_for(on.name, &mem, op, &args, &Ty::Unit).0
        };
        let (plain, drops) = (json!({ "kind": "vec_push" }), vec_op("push_drop", json!({})));
        let empty = Val::Vec { ptr: PtrVal { alloc_id: None, ..at(0, 1) }, cap: 0, len: 0 };
        let owner = Val::Vec { ptr: at(3, 0), cap: 1, len: 1 };
        assert_eq!(push(&plain, U8, Val::u8(7), Val::u8(5)), Unwound);
        assert_eq!(push(&plain, vec_of(U8), empty.clone(), empty.clone()), Unwound);
        assert_eq!(push(&plain, vec_of(U8), empty, owner), Unsupported);
        assert_eq!(push(&drops, U8, Val::u8(7), Val::u8(5)), Unsupported);
    });
}

/// `push_drop` is `push` as long as the `Vec` can grow.
#[test]
fn a_push_that_may_drop_its_argument_appends_it() {
    on_each_target(|on| {
        let op = vec_op("push_drop", json!({}));
        let args = [the_vec(MUT), (U8, Val::u8(7))];
        let (got, mem) = call_for(on.name, &memory(on, &[&[1, 2, 3]]), &op, &args, &Ty::Unit);
        assert_eq!((got, vec_at(on, &mem, 1)), (Returned(Val::Unit), vec![1, 2, 3, 7]));
        let wrong = [the_vec(MUT), (int(IntWidth::I8, true), Val::u8(7))];
        let mem = memory(on, &[&[1, 2, 3]]);
        assert_eq!(call_for(on.name, &mem, &op, &wrong, &Ty::Unit).0, Unsupported);

        // A `Vec` of elements without a size is full only at `usize::MAX`.
        let last = TargetLayout::current().usize_max();
        for (len, want) in [(last - 1, Returned(Val::Unit)), (last, Unsupported)] {
            let vec_ty = vec_of(Ty::Unit);
            let full = Val::Vec { ptr: PtrVal { alloc_id: None, ..at(0, 1) }, cap: 0, len };
            let mem = [on.holding(1, &vec_ty, &full)];
            let args = [(reference(MUT, vec_ty), ptr(1, 0)), (Ty::Unit, Val::Unit)];
            assert_eq!(call_for(on.name, &mem, &op, &args, &Ty::Unit).0, want);
        }
    });
}

/// Where the library fills the buffer with zero bytes for a zero element, the
/// padding is zero, too.
#[test]
fn a_zero_element_fills_the_padding_if_the_library_zeroes_the_buffer() {
    on_each_target(|on| {
        for (first, zeroes) in [(0, true), (0, false), (1, true)] {
            let fields = json!({ "elem": padded(), "copies": true, "zeroes": zeroes });
            let elem = Val::Tuple(vec![Val::u8(first), Val::u16(0)]);
            let args = [(padded(), elem), count(2)];
            let op = vec_op("from_elem", fields);
            let init = |byte| AllocByte::Init { byte, prov: None };
            let padding = if zeroes && first == 0 { init(0) } else { AllocByte::Uninit };
            let want = [init(first), padding, init(0), init(0)].repeat(2);
            assert_eq!(buffer_of(call_for(on.name, &[], &op, &args, &vec_of(padded()))), want);
        }
    });
}

fn set_op(kind: &str) -> Value {
    json!({ "kind": "btree_set", "op": { "kind": kind, "elem": U8 } })
}

fn the_set(m: Mutability) -> (Ty, Val) {
    (reference(m, set_ty()), ptr(1, 0))
}

fn use_set(on: Target) {
    let run = |mem: &[Allocation], kind, args: &[(Ty, Val)], ret: &Ty| {
        call_for(on.name, mem, &set_op(kind), args, ret)
    };
    let sorted = [2, 4, 6];
    for x in 0..=7 {
        let mut mem = memory(on, &[&sorted]);
        mem.push(alloc(3, SHARED, &[x]));
        let mut real = BTreeSet::from(sorted);
        let args = [the_set(SHARED), (reference(SHARED, U8), ptr(3, 0))];
        let contains = run(&mem, "contains", &args, &Ty::Bool).0;
        assert_eq!(contains, Returned(Val::Bool(real.contains(&x))));
        let (got, mem) = run(&mem, "insert", &[the_set(MUT), (U8, Val::u8(x))], &Ty::Bool);
        assert_eq!(got, Returned(Val::Bool(real.insert(x))));
        assert_eq!(vec_at(on, &mem, 1), real.iter().copied().collect::<Vec<u8>>());
        let len = run(&mem, "len", &[the_set(SHARED)], &USIZE).0;
        assert_eq!(len, Returned(Val::usize_val(real.len() as u64)));
    }
    let Returned(Val::Tuple(new)) = run(&[], "new", &[], &set_ty()).0 else { panic!() };
    assert!(matches!(new.as_slice(), [Val::Vec { cap: 0, len: 0, .. }]));
}

#[test]
fn a_set_keeps_its_elements_sorted_and_unique() {
    on_targets(PTR64_TARGETS, use_set);
}

/// With narrower pointers a set can hold more than its representation.
#[test]
fn a_set_needs_64_bit_pointers() {
    on_each_target(|on| {
        let mut mem = memory(on, &[&[2, 4, 6]]);
        mem.push(alloc(3, SHARED, &[3]));
        let calls = [
            ("new", vec![], set_ty()),
            ("len", vec![the_set(SHARED)], USIZE),
            ("contains", vec![the_set(SHARED), (reference(SHARED, U8), ptr(3, 0))], Ty::Bool),
            ("insert", vec![the_set(MUT), (U8, Val::u8(3))], Ty::Bool),
        ];
        for (kind, args, ret) in calls {
            let got = call_for(on.name, &mem, &set_op(kind), &args, &ret).0;
            if PTR64_TARGETS.contains(&on.name) {
                assert!(matches!(got, Returned(_)), "{kind}: {got:?}");
            } else {
                assert_eq!(got, Unsupported, "{kind}");
            }
        }
    });
}

#[test]
fn clones_get_buffers_of_their_own() {
    on_each_target(|on| {
        let mem = memory(on, &[&[1, 2, 3]]);
        let holder = word_struct(98, 3, &[(0, vec_of(U8))]);
        let args = [(reference(SHARED, holder.clone()), ptr(1, 0))];
        let clone = json!({ "kind": "clone", "ty": holder, "copies": true });
        let op = json!({ "kind": "structural", "op": clone });
        let (got, mem) = call_for(on.name, &mem, &op, &args, &holder);
        let Returned(Val::Tuple(vals)) = got else { panic!("{got:?}") };
        let [val @ Val::Vec { ptr, .. }] = vals.as_slice() else { panic!("{vals:?}") };
        assert_ne!(ptr.alloc_id, Some(2));
        assert_eq!((vec_elems(&mem, val), vec_at(on, &mem, 1)), (vec![1, 2, 3], vec![1, 2, 3]));
    });
}

#[test]
fn vecs_compare_by_elements_and_then_by_length() {
    let vecs: [&[u8]; 5] = [&[1], &[1, 2], &[1, 3], &[2], &[1, 2, 0]];
    on_each_target(|on| {
        for (a, b) in vecs.into_iter().flat_map(|a| vecs.map(|b| (a, b))) {
            let args = [1, 3].map(|id| (reference(SHARED, vec_of(U8)), ptr(id, 0)));
            let run = |op: Value, ret: &Ty| {
                let op = json!({ "kind": "structural", "op": op });
                call_for(on.name, &memory(on, &[a, b]), &op, &args, ret).0
            };
            let cmp = json!({ "kind": "cmp", "ty": vec_of(U8) });
            assert_eq!(run(cmp, &Ty::Ordering), ordering(a.cmp(b)), "{a:?} {b:?}");
            let eq = json!({ "kind": "eq", "ty": vec_of(U8), "is_ne": false });
            assert_eq!(run(eq, &Ty::Bool), Returned(Val::Bool(a == b)), "{a:?} {b:?}");
        }
    });
}

/// The witness of `VecOp::ExtendVec`, which needs two `Vec`s.
pub(super) fn extend_vec_witness(on: Target) -> (Got, Got) {
    let args = [the_vec(MUT), (reference(SHARED, vec_of(U8)), ptr(3, 0))];
    let op = vec_op("extend_vec", json!({}));
    let mem = memory(on, &[&[1], &[2]]);
    (call_for(on.name, &mem, &op, &args, &Ty::Unit).0, Returned(Val::Unit))
}
