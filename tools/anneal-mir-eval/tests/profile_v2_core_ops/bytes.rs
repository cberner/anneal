// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Byte strings of the standard library: comparisons, `Cow<[u8]>`, the
//! `Bound`s of a range, and `String`. Also the handles that a body can pass on
//! but not look into.

use anneal_mir_eval::OrderingVal::{self, Equal, Greater, Less};

use super::{
    schema_walk::{
        BOX, VEC, bound, boxed, byte_cow, invalid_included, opaque_handle, string, tag_interval,
        variant, vec_of,
    },
    targets::{PTR64_TARGETS, Target, on_each_target, on_targets, word_struct, words},
    *,
};

fn ret() -> Value {
    json!({ "kind": "ret" })
}

fn deref() -> Value {
    json!({ "kind": "deref" })
}

fn shared_ref(local: usize, projection: &[Value]) -> Value {
    let place = json!({ "local": local, "projection": projection });
    json!({ "kind": "ref", "mutability": "shared", "place": place })
}

fn bytes() -> Ty {
    reference(SHARED, slice(U8))
}

fn ordering(order: OrderingVal) -> Val {
    Val::Ordering(order)
}

/// `Cow::Borrowed` of `len` bytes, and `Cow::Owned`.
fn borrowed(len: u64) -> Val {
    variant(0, &[slice_at(1, 0, len)])
}
fn owned(vec: Val) -> Val {
    variant(1, &[vec])
}

/// A `Vec<u8>` whose buffer has no spare room.
fn exact_vec(alloc_id: u64, len: u64) -> Val {
    Val::Vec { ptr: at(alloc_id, 0), cap: len, len }
}

impl Target {
    /// Run the core operation `kind` without fields in the memory of the
    /// witnesses, where `more` has the ids 7, 8, and so on.
    fn op(
        self,
        kind: &str,
        args: &[(Ty, Val)],
        ret_ty: &Ty,
        more: &[(Ty, Val)],
    ) -> (Got, Vec<Allocation>) {
        let mut mem = self.memory();
        for (ty, val) in more {
            mem.push(self.holding(mem.len() as u64 + 1, ty, val));
        }
        call_for(self.name, &mem, &json!({ "kind": kind }), args, ret_ty)
    }

    /// Run the function `(args..) -> ret_ty` that consists of `blocks` in the
    /// memory of the witnesses and return the ids of the allocations left.
    fn function(self, tys: &[Ty], args: &[Val], blocks: &[Value]) -> (Got, Vec<u64>) {
        let (got, mem) = self.run(program(&[body(args.len(), tys, blocks)]), args, &self.memory());
        (got, mem.iter().filter(|alloc| alloc.live).map(|alloc| alloc.alloc_id).collect())
    }
}

/// The contents of the allocation `alloc_id`.
fn contents(mem: &[Allocation], alloc_id: u64) -> &[AllocByte] {
    &mem.iter().find(|alloc| alloc.alloc_id == alloc_id).unwrap().bytes
}

#[test]
fn byte_strings_are_compared_in_lexicographic_order() {
    // The bytes at 1 are `1 2 3 1 2 4`, so the strings below differ in their
    // length, in their last byte, or not at all.
    let mem = [alloc(1, SHARED, &[1, 2, 3, 1, 2, 4])];
    let empty = Val::SlicePtr { ptr: PtrVal { alloc_id: None, ..at(0, 1) }, len: 0 };
    let compare = |op: &str, lhs: &Val, rhs: &Val, ret_ty: &Ty| {
        let op = json!({ "kind": "byte_slice_cmp", "op": op, "by_ref": false });
        call_in(&mem, op, &[(bytes(), lhs.clone()), (bytes(), rhs.clone())], ret_ty).0
    };
    for (lhs, rhs, order) in [
        (slice_at(1, 0, 3), slice_at(1, 3, 3), Less),
        (slice_at(1, 3, 3), slice_at(1, 0, 3), Greater),
        (slice_at(1, 0, 2), slice_at(1, 3, 2), Equal),
        (slice_at(1, 0, 2), slice_at(1, 3, 3), Less),
        (slice_at(1, 1, 1), slice_at(1, 0, 3), Greater),
        (empty.clone(), slice_at(1, 0, 1), Less),
        (empty.clone(), slice_at(1, 6, 0), Equal),
    ] {
        assert_eq!(compare("cmp", &lhs, &rhs, &Ty::Ordering), Returned(ordering(order)));
        for (op, holds) in [
            ("lt", order == Less),
            ("le", order != Greater),
            ("gt", order == Greater),
            ("ge", order != Less),
            ("eq", order == Equal),
            ("ne", order != Equal),
        ] {
            assert_eq!(compare(op, &lhs, &rhs, &Ty::Bool), Returned(Val::Bool(holds)), "{op}");
        }
    }
    let (lhs, rhs) = (slice_at(1, 0, 3), slice_at(1, 3, 3));
    assert_eq!(compare("cmp", &lhs, &rhs, &Ty::Bool), Unsupported);
    assert_eq!(compare("lt", &lhs, &rhs, &Ty::Ordering), Unsupported);
    assert_eq!(compare("add", &lhs, &rhs, &Ty::Bool), Unsupported);
}

/// `a < b` calls `lt` with references to the locals `a` and `b`.
#[test]
fn comparison_operators_borrow_their_byte_strings() {
    let lt = |by_ref| {
        let borrow = [assign(3, shared_ref(1, &[])), assign(4, shared_ref(2, &[]))];
        let op = json!({ "kind": "byte_slice_cmp", "op": "lt", "by_ref": by_ref });
        let blocks = [block(&borrow, core_call(op, &[mv(3), mv(4)], 0, 1)), block(&[], ret())];
        let nested = reference(SHARED, bytes());
        let tys = [Ty::Bool, bytes(), bytes(), nested.clone(), nested];
        let mem = [alloc(1, SHARED, &[1, 2, 3])];
        run(body(2, &tys, &blocks), &[slice_at(1, 0, 3), slice_at(1, 1, 2)], &mem).0
    };
    assert_eq!(lt(true), Returned(Val::Bool(true)));
    assert_eq!(lt(false), Unsupported);
}

/// A function may take one `&&[u8]`, such as the key of a sorted table.
#[test]
fn a_parameter_may_refer_to_a_byte_string() {
    on_each_target(|on| {
        let nested = reference(SHARED, bytes());
        let copy = assign(2, usage(copy_place(1, &[deref()])));
        let len = core_call(json!({ "kind": "slice_len" }), &[cp(2)], 0, 1);
        let blocks = [block(&[copy], len), block(&[], ret())];
        let tys = [USIZE, nested, bytes()];
        let mut mem = on.memory();
        mem.push(on.holding(7, &bytes(), &slice_at(1, 0, 3)));
        let len_of = |arg: Val| on.run(program(&[body(1, &tys, &blocks)]), &[arg], &mem).0;
        assert_eq!(len_of(ptr(7, 0)), Returned(Val::usize_val(3)));
        // The bytes at 1 are no reference.
        assert_eq!(len_of(ptr(1, 0)), Undefined(Some(UbClass::EntryInvalidRefArg)));
    });
}

#[test]
fn an_ordering_answers_each_of_its_tests() {
    let orders = [(Less, 255), (Equal, 0), (Greater, 1)];
    for (order, _) in orders {
        for (op, holds) in [
            ("lt", order == Less),
            ("le", order != Greater),
            ("gt", order == Greater),
            ("ge", order != Less),
            ("eq", order == Equal),
            ("ne", order != Equal),
        ] {
            let op = json!({ "kind": "ordering_test", "op": op });
            let got = call(op.clone(), &[(Ty::Ordering, ordering(order))], &Ty::Bool);
            assert_eq!(got, Returned(Val::Bool(holds)), "{op} of {order:?}");
        }
    }
    let mem = [alloc(1, SHARED, &orders.map(|(_, byte)| byte))];
    for (i, j) in [(0, 0), (0, 2), (1, 1), (2, 1)] {
        for is_ne in [false, true] {
            let op = json!({ "kind": "ordering_eq", "is_ne": is_ne });
            let args = [i, j].map(|at| (reference(SHARED, Ty::Ordering), ptr(1, at)));
            let got = call_in(&mem, op, &args, &Ty::Bool).0;
            assert_eq!(got, Returned(Val::Bool((i == j) != is_ne)), "{i} and {j}");
        }
    }
}

#[test]
fn the_midpoint_of_unsigned_integers_does_not_overflow() {
    let midpoint = |ty: &Ty, a: Val, b: Val| {
        call(width_op("num_midpoint", ty), &[(ty.clone(), a), (ty.clone(), b)], ty)
    };
    for (a, b, want) in [(0, 0, 0), (0, 7, 3), (7, 0, 3), (250, 255, 252), (255, 255, 255)] {
        assert_eq!(midpoint(&U8, Val::u8(a), Val::u8(b)), Returned(Val::u8(want)));
    }
    let max = Val::u64(u64::MAX);
    assert_eq!(midpoint(&U64, max.clone(), max.clone()), Returned(max));
    let i8_ty = int(IntWidth::I8, true);
    assert_eq!(midpoint(&i8_ty, Val::i8(1), Val::i8(3)), Unsupported);
}

#[test]
fn whole_arrays_and_vectors_are_borrowed_as_slices() {
    let mem = [alloc(1, SHARED, &[1, 2, 3, 4])];
    let as_slice = |elem: &Ty, len, ret_elem: &Ty| {
        let array = (reference(SHARED, array(elem.clone(), len)), ptr(1, 0));
        let ret_ty = reference(SHARED, slice(ret_elem.clone()));
        call_in(&mem, json!({ "kind": "array_as_slice" }), &[array], &ret_ty).0
    };
    assert_eq!(as_slice(&U8, 4, &U8), Returned(slice_at(1, 0, 4)));
    assert_eq!(as_slice(&U16, 2, &U16), Returned(slice_at(1, 0, 2)));
    assert_eq!(as_slice(&U8, 0, &U8), Returned(slice_at(1, 0, 0)));
    assert_eq!(as_slice(&U8, 4, &U16), Unsupported);

    on_each_target(|on| {
        let full = |size| {
            let fields: &[(u64, Ty)] = if size == 0 { &[] } else { &[(0, U8)] };
            let val = if size == 0 { vec![] } else { vec![Val::u8(0)] };
            (strukt(300, size, 0, fields), Val::Tuple(val))
        };
        let index = |elem: Ty, range: (Ty, Val)| {
            let vec = (reference(SHARED, vec_of(elem.clone())), ptr(3, 0));
            let ret_ty = reference(SHARED, slice(elem));
            on.op("vec_index_full", &[vec, range], &ret_ty, &[]).0
        };
        assert_eq!(index(U8, full(0)), Returned(slice_at(4, 0, 3)));
        assert_eq!(index(U8, full(1)), Unsupported, "not a `RangeFull`");
        assert_eq!(index(Ty::Bool, full(0)), Undefined(Some(UbClass::EntryInvalidRefArg)));
    });
}

/// The contents of a `Cow` are behind its reference or in the buffer of its
/// `Vec`, and only copying makes a buffer.
#[test]
fn a_cow_lends_copies_or_gives_away_its_bytes() {
    on_each_target(|on| {
        let cow = byte_cow();
        let by_ref = || (reference(SHARED, byte_cow()), ptr(7, 0));
        let on_cow = |kind: &str, val: Val, ret_ty: &Ty| {
            on.op(kind, &[by_ref()], ret_ty, &[(byte_cow(), val)])
        };
        assert_eq!(on_cow("cow_as_bytes", borrowed(3), &bytes()).0, Returned(slice_at(1, 0, 3)));
        assert_eq!(on_cow("cow_as_bytes", owned(VEC), &bytes()).0, Returned(slice_at(4, 0, 3)));
        assert_eq!(on_cow("cow_as_bytes", borrowed(3), &cow).0, Unsupported);

        let (got, mem) = on_cow("cow_clone", borrowed(3), &cow);
        assert_eq!((got, mem.len()), (Returned(borrowed(3)), 7));
        let (got, mem) = on_cow("cow_clone", owned(VEC), &cow);
        assert_eq!((got, mem.len()), (Returned(owned(exact_vec(8, 3))), 8));
        assert_eq!(contents(&mem, 8), &contents(&mem, 4)[..3]);
        assert_eq!(on_cow("cow_clone", owned(VEC), &vec_of(U8)).0, Unsupported);

        let into_owned = |val: Val| on.op("cow_into_owned", &[(byte_cow(), val)], &vec_of(U8), &[]);
        let (got, mem) = into_owned(borrowed(3));
        assert_eq!((got, mem.len()), (Returned(exact_vec(7, 3)), 7));
        assert_eq!(contents(&mem, 7), &contents(&mem, 1)[..3]);
        let (got, mem) = into_owned(owned(VEC));
        assert_eq!((got, mem.len()), (Returned(VEC), 6));

        let (got, _) = on.op("cow_from_slice", &[(bytes(), slice_at(1, 0, 8))], &cow, &[]);
        assert_eq!(got, Returned(borrowed(8)));
        let (got, _) = on.op("cow_from_vec", &[(vec_of(U8), VEC)], &cow, &[]);
        assert_eq!(got, Returned(owned(VEC)));

        // Only `Owned` has something to free.
        let drop_it = json!({
            "kind": "drop", "place": { "local": 1, "projection": [] }, "target": 1,
            "unwind": "continue",
        });
        let blocks = [block(&[], drop_it), block(&[], ret())];
        let dropped = |val: Val| on.function(&[Ty::Unit, byte_cow()], &[val], &blocks);
        assert_eq!(dropped(borrowed(3)), (Returned(Val::Unit), vec![1, 2, 3, 4, 5, 6]));
        assert_eq!(dropped(owned(VEC)), (Returned(Val::Unit), vec![1, 2, 3, 5, 6]));
    });
}

/// `Bound::as_ref` points into the `Bound` that it borrows.
#[test]
fn a_borrowed_bound_points_to_the_limit() {
    on_each_target(|on| {
        let as_ref = |size, limit: &Ty, val: Val, ret_limit: &Ty| {
            let input = bound(310, size, limit.clone());
            let arg = (reference(SHARED, input.clone()), ptr(7, 0));
            let output = bound(320, 1, reference(SHARED, ret_limit.clone()));
            on.op("bound_as_ref", &[arg], &output, &[(input, val)]).0
        };
        let limit = ptr(7, words(1));
        for kind in [0, 1] {
            let want = Returned(variant(kind, std::slice::from_ref(&limit)));
            assert_eq!(as_ref(1, &USIZE, variant(kind, &[Val::usize_val(5)]), &USIZE), want);
            assert_eq!(as_ref(3, &vec_of(U8), variant(kind, &[VEC]), &vec_of(U8)), want);
            // A sole shared key Bound can return its borrowed slot.
            // A caller can also reload the original key through it.
            for (size, inner, value) in
                [(2, bytes(), slice_at(1, 0, 3)), (1, reference(SHARED, vec_of(U8)), ptr(3, 0))]
            {
                let val = variant(kind, std::slice::from_ref(&value));
                assert_eq!(as_ref(size, &inner, val.clone(), &inner), want);
                let input = bound(310, size, inner.clone());
                let outer = reference(SHARED, inner.clone());
                let result = bound(320, 1, outer.clone());
                let get = copy_place(
                    2,
                    &[json!({ "kind": "downcast", "variant_idx": kind }), field(0, &outer)],
                );
                let blocks = [
                    block(&[], core_call(json!({"kind":"bound_as_ref"}), &[mv(1)], 2, 1)),
                    block(
                        &[assign(3, usage(get)), assign(0, usage(copy_place(3, &[deref()])))],
                        ret(),
                    ),
                ];
                let types = [inner, reference(SHARED, input.clone()), result, outer];
                let mut mem = on.memory();
                mem.push(on.holding(7, &input, &val));
                let prog = program(&[body(1, &types, &blocks)]);
                assert_eq!(on.run(prog, &[ptr(7, 0)], &mem).0, Returned(value));
            }
        }
        assert_eq!(as_ref(1, &USIZE, variant(2, &[]), &USIZE), Returned(variant(2, &[])));
        assert_eq!(as_ref(1, &USIZE, variant(0, &[Val::usize_val(5)]), &bytes()), Unsupported);
        let input = bound(310, 1, USIZE);
        let arg = (reference(SHARED, input.clone()), ptr(7, 0));
        let dst = bound(320, 1, reference(SHARED, USIZE));
        let mem = [(input, variant(2, &[]))];
        for bad in [invalid_included(dst.clone()), tag_interval(dst, 0, 1)] {
            assert_eq!(
                on.op("bound_as_ref", std::slice::from_ref(&arg), &bad, &mem).0,
                Unsupported
            );
        }
    });
}

#[test]
fn bound_map_bytes_checks_both_tag_intervals() {
    on_each_target(|on| {
        let src = bound(337, 1, reference(SHARED, vec_of(U8)));
        let dst = bound(341, 2, bytes());
        let call = |ty, out: &Ty| on.op("bound_map_bytes", &[(ty, variant(2, &[]))], out, &[]).0;
        assert_eq!(call(src.clone(), &dst), Returned(variant(2, &[])));
        assert_eq!(call(tag_interval(src.clone(), 2, 0), &dst), Unsupported);
        assert_eq!(call(src, &tag_interval(dst, 0, 1)), Unsupported);
    });
}

#[test]
fn range_bounds_borrow_the_declared_fields_and_preserve_key_identity() {
    on_targets(PTR64_TARGETS, |on| {
        let key = reference(SHARED, U64);
        let dst = bound(310, 1, key.clone());
        let full = reference(SHARED, strukt(313, 0, 0, &[]));
        let dangling = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize });
        let all = [(full, dangling)];
        let malformed = invalid_included(dst.clone());
        assert_eq!(on.op("range_full_bound", &all, &dst, &[]).0, Returned(variant(2, &[])));
        assert_eq!(on.op("range_full_bound", &all, &malformed, &[]).0, Unsupported);
        let full_bound = |out| on.op("range_full_bound", &all, &out, &[]).0;
        assert_eq!(full_bound(tag_interval(dst.clone(), 3, 2)), Returned(variant(2, &[])));
        // Exclude Unbounded, Included or just the middle discriminant.
        for (lo, hi) in [(0, 1), (1, 2), (2, 0)] {
            assert_eq!(full_bound(tag_interval(dst.clone(), lo, hi)), Unsupported);
        }

        let mut niche = dst.clone();
        let Ty::AdtEnum(e) = &mut niche else { unreachable!() };
        e.layout.encoding =
            anneal_mir_eval::AdtTagEncoding::Niche { untagged: 1, first: 0, last: 2, start: 0 };
        assert_eq!(full_bound(niche), Unsupported);

        // Offset the receiver in its allocation and reverse its fields.
        let range = word_struct(330, 2, &[(1, U64), (0, U64)]);
        let ty = word_struct(331, 3, &[(0, USIZE), (1, range.clone())]);
        let value = Val::Tuple(vec![Val::usize_val(5), Val::Tuple(vec![Val::u64(8), Val::u64(9)])]);
        let mem = [on.holding(7, &ty, &value)];
        let arg = (reference(SHARED, range), ptr(7, words(1)));
        for end in [false, true] {
            let op = json!({"kind":"range_key_bound","end":end});
            let get = |out: &Ty| call_for(on.name, &mem, &op, std::slice::from_ref(&arg), out).0;
            let slot = ptr(7, words(if end { 1 } else { 2 }));
            assert_eq!(get(&dst), Returned(variant(usize::from(end), std::slice::from_ref(&slot))));
            assert_eq!(get(&malformed), Unsupported);
            assert_eq!(get(&bound(310, 1, reference(MUT, U64))), Unsupported);
            assert_eq!(get(&bound(310, 1, reference(SHARED, bytes()))), Unsupported);
            let loan = [(key.clone(), slot.clone())];
            let borrow =
                |out: &Ty| call_for(on.name, &mem, &json!({"kind":"borrow_key"}), &loan, out).0;
            assert_eq!(borrow(&key), Returned(slot));
            assert_eq!(borrow(&reference(MUT, U64)), Unsupported);
        }
    });
}

/// A `String` that is not UTF-8 is no valid input, whether it is passed or
/// borrowed.
#[test]
fn a_string_holds_utf8() {
    on_each_target(|on| {
        let text = |bytes: [u8; 2]| {
            let mut mem = on.memory();
            mem[3].bytes[..2]
                .copy_from_slice(&bytes.map(|byte| AllocByte::Init { byte, prov: None }));
            mem
        };
        let two = |vec: Val| Val::Tuple(vec![vec]);
        let vec = Val::Vec { ptr: at(4, 0), cap: 4, len: 2 };
        let str_ref = reference(SHARED, Ty::Str);
        for (bytes, is_text) in [(*b"ab", true), (*b"\xc3\xa9", true), (*b"a\xc3", false)] {
            let mut mem = text(bytes);
            mem[2] = on.holding(3, &string(), &two(vec.clone()));
            let as_str = json!({ "kind": "string_as_str" });
            let arg = (reference(SHARED, string()), ptr(3, 0));
            let got = call_for(on.name, &mem, &as_str, &[arg], &str_ref).0;
            let valid = if is_text {
                Returned(slice_at(4, 0, 2))
            } else {
                Undefined(Some(UbClass::EntryInvalidRefArg))
            };
            assert_eq!(got, valid, "{bytes:?}");

            let same = [block(&[assign(0, usage(mv(1)))], ret())];
            let moved = body(1, &[string(), string()], &same);
            let got = on.run(program(&[moved]), &[two(vec.clone())], &text(bytes)).0;
            assert_eq!(matches!(got, Returned(_)), is_text, "{bytes:?}: {got:?}");
        }
        // The copy has no spare room.
        let hello = (str_ref, slice_at(4, 0, 3));
        let (got, mem) = on.op("str_to_string", std::slice::from_ref(&hello), &string(), &[]);
        assert_eq!(got, Returned(two(exact_vec(7, 3))));
        assert_eq!(contents(&mem, 7), &contents(&mem, 4)[..3]);
        assert_eq!(on.op("str_to_string", &[hello], &vec_of(U8), &[]).0, Unsupported);
    });
}

/// `Box<dyn Error + Send + Sync>` with the given name.
fn boxed_error(name: u64) -> Val {
    Val::DynPtr { ptr: at(0, name), vtable: 1 }
}

/// A body can move a boxed error, and two of them are never the same one.
#[test]
fn a_boxed_error_has_one_owner() {
    on_each_target(|on| {
        let error = Ty::OpaqueBoxedError;
        let first = |a: Val, b: Val| {
            let retag = json!({ "kind": "use_retag", "operand": mv(1) });
            let blocks = [block(&[assign(0, retag)], ret())];
            on.function(&[error.clone(), error.clone(), error.clone()], &[a, b], &blocks).0
        };
        assert_eq!(first(boxed_error(1), boxed_error(2)), Returned(boxed_error(1)));
        let twice = first(boxed_error(1), boxed_error(1));
        assert_eq!(twice, Undefined(Some(UbClass::EntryInvalidRefArg)));
        // A name is not the address of anything.
        let real = Val::DynPtr { ptr: at(1, 0), vtable: 1 };
        assert!(!matches!(first(real, boxed_error(2)), Returned(_)));
        // Memory cannot hold one, so there is nothing to borrow.
        let by_ref = [Ty::Unit, reference(SHARED, error.clone())];
        assert_eq!(on.function(&by_ref, &[ptr(1, 0)], &[block(&[], ret())]).0, Unsupported);
    });
}

/// `&*location` is the same location.
#[test]
fn a_panic_location_can_be_reborrowed() {
    on_each_target(|on| {
        let location = Ty::OpaquePanicLocation;
        let tys = [location.clone(), location];
        let reborrow = |mutability: &str| {
            let place = json!({ "local": 1, "projection": [deref()] });
            let value = json!({ "kind": "ref", "mutability": mutability, "place": place });
            on.function(&tys, &[ptr(0, 8)], &[block(&[assign(0, value)], ret())]).0
        };
        assert_eq!(reborrow("shared"), Returned(ptr(0, 8)));
        assert_eq!(reborrow("mut"), Unsupported);
    });
}

/// The bytes of an opaque struct belong to no pointer and are all written.
#[test]
fn an_opaque_struct_is_a_string_of_written_bytes() {
    on_each_target(|on| {
        let handle = opaque_handle();
        let same = |bytes: Vec<AllocByte>| {
            let retag = json!({ "kind": "use_retag", "operand": mv(1) });
            let blocks = [block(&[assign(0, retag)], ret())];
            on.function(&[handle.clone(), handle.clone()], &[Val::Bytes(bytes)], &blocks).0
        };
        let byte = |byte| AllocByte::Init { byte, prov: None };
        let written = vec![byte(1), byte(2), byte(3), byte(4)];
        assert_eq!(same(written.clone()), Returned(Val::Bytes(written.clone())));
        assert_eq!(same(written[..3].to_vec()), Unsupported);
        for other in [AllocByte::Uninit, AllocByte::Init { byte: 4, prov: Some(1) }] {
            let mut bytes = written.clone();
            bytes[3] = other;
            assert_eq!(same(bytes), Unsupported);
        }
    });
}

/// `VEC` and `BOX` own their buffers next to a borrowed `Cow`.
#[test]
fn a_borrowed_cow_does_not_own_its_bytes() {
    on_each_target(|on| {
        let tys = [Ty::Unit, byte_cow(), byte_cow(), vec_of(U8), boxed(U8)];
        let entered = |args: &[Val]| on.function(&tys[..=args.len()], args, &[block(&[], ret())]).0;
        assert_eq!(entered(&[borrowed(8), borrowed(8), VEC, BOX]), Returned(Val::Unit));
        // Two owners of one buffer.
        let twice = entered(&[owned(VEC), borrowed(8), VEC]);
        assert_eq!(twice, Undefined(Some(UbClass::EntryInvalidRefArg)));
    });
}
