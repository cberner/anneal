// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Drops, moves out of enums, enum tags in memory, casts that reinterpret or
//! build pointers, and the limits that a target sets to sizes and addresses.

use anneal_mir_eval::{TargetLayout, layout_of_ty, value::is_supported_v2_local_ty};

use super::{
    references_and_admission::downcast,
    schema_walk::{BOX, VEC, boxed, list, maybe_uninit, result, variant, vec_of},
    targets::{Target, on_each_target, word_struct, words},
    *,
};

fn ret() -> Value {
    json!({ "kind": "ret" })
}

fn deref() -> Value {
    json!({ "kind": "deref" })
}

fn move_place(local: usize, projection: &[Value]) -> Value {
    json!({ "kind": "move_place", "place": { "local": local, "projection": projection } })
}

fn drop_of(local: usize, projection: &[Value], target: usize) -> Value {
    json!({
        "kind": "drop", "place": { "local": local, "projection": projection },
        "target": target, "unwind": "continue",
    })
}

/// Ids of the allocations that are left.
fn ids(mem: &[Allocation]) -> Vec<u64> {
    mem.iter().filter(|alloc| alloc.live).map(|alloc| alloc.alloc_id).collect()
}

impl Target {
    /// Run `f(args..)` with the given further locals and blocks in the memory
    /// of the witnesses.
    fn run_blocks(self, tys: &[Ty], args: &[Val], blocks: &[Value]) -> (Got, Vec<u64>) {
        let (got, mem) = self.run(program(&[body(args.len(), tys, blocks)]), args, &self.memory());
        (got, ids(&mem))
    }
}

#[test]
fn dropping_an_owner_frees_its_buffer() {
    on_each_target(|on| {
        let blocks = [block(&[], drop_of(1, &[], 1)), block(&[], ret())];
        let dropped = |ty: Ty, val: Val| on.run_blocks(&[Ty::Unit, ty], &[val], &blocks);
        let done = Returned(Val::Unit);
        assert_eq!(dropped(vec_of(U8), VEC), (done.clone(), vec![1, 2, 3, 5, 6]));
        assert_eq!(dropped(boxed(U8), BOX), (done.clone(), vec![1, 2, 3, 4, 5]));
        let both = tuple(&[vec_of(U8), boxed(U8)]);
        assert_eq!(dropped(both, pair(VEC, BOX)), (done.clone(), vec![1, 2, 3, 5]));
        assert_eq!(dropped(option(vec_of(U8)), none()), (done.clone(), vec![1, 2, 3, 4, 5, 6]));
        assert_eq!(dropped(U8, Val::u8(1)), (done, vec![1, 2, 3, 4, 5, 6]));
    });
}

/// A buffer that is dropped twice is freed twice.
#[test]
fn a_dropped_value_cannot_be_dropped_again() {
    on_each_target(|on| {
        let twice =
            [block(&[], drop_of(1, &[], 1)), block(&[], drop_of(1, &[], 2)), block(&[], ret())];
        assert_eq!(on.run_blocks(&[Ty::Unit, vec_of(U8)], &[VEC], &twice).0, Unsupported);
        // Two owners of one buffer are no valid input.
        let tys = [Ty::Unit, vec_of(U8), vec_of(U8)];
        let invalid = Undefined(Some(UbClass::EntryInvalidRefArg));
        assert_eq!(on.run_blocks(&tys, &[VEC, VEC], &[block(&[], ret())]).0, invalid);
    });
}

/// Only the byte-vector niche admits borrowed queries on these owners.
#[test]
fn only_the_byte_vector_answers_a_borrowed_option_query() {
    on_each_target(|on| {
        for (alloc_id, owner) in [(3, vec_of(U8)), (5, boxed(U8))] {
            for kind in ["option_is_some", "option_is_none"] {
                let op = json!({ "kind": kind, "inner": owner });
                let arg = (reference(SHARED, option(owner.clone())), ptr(alloc_id, 0));
                let got = call_for(on.name, &on.memory(), &op, &[arg], &Ty::Bool).0;
                let expected = if alloc_id == 3 {
                    Returned(Val::Bool(kind == "option_is_some"))
                } else {
                    Unsupported
                };
                assert_eq!(got, expected, "{kind} of {owner:?}");
            }
        }
    });
}

/// `*r = v` first drops the old value, which leaves the place uninitialized.
#[test]
fn dropping_through_a_reference_frees_what_it_points_to() {
    on_each_target(|on| {
        let holder = word_struct(210, 4, &[(0, vec_of(U8)), (3, U8)]);
        let blocks =
            |projection: &[Value]| [block(&[], drop_of(1, projection, 1)), block(&[], ret())];
        let through = |m, projection: &[Value]| {
            let tys = [Ty::Unit, reference(m, vec_of(U8))];
            on.run_blocks(&tys, &[ptr(3, 0)], &blocks(projection))
        };
        assert_eq!(through(MUT, &[deref()]), (Returned(Val::Unit), vec![1, 2, 3, 5, 6]));
        assert_eq!(through(SHARED, &[deref()]).0, Unsupported);
        // The caller may not see a moved-out field, but only drops look here.
        let mut mem = on.memory();
        let tail = vec![AllocByte::Init { byte: 9, prov: None }; words(1) as usize];
        mem[2].bytes.extend(tail.clone());
        let field = blocks(&[deref(), field(0, &vec_of(U8))]);
        let program = program(&[body(1, &[Ty::Unit, reference(MUT, holder)], &field)]);
        let (got, mem) = on.run(program, &[ptr(3, 0)], &mem);
        assert_eq!((got, ids(&mem)), (Returned(Val::Unit), vec![1, 2, 3, 5, 6]));
        let (dropped, rest) = mem[2].bytes.split_at(words(3) as usize);
        assert!(dropped.iter().all(|byte| *byte == AllocByte::Uninit));
        assert_eq!(rest, tail);
    });
}

/// Drop glue follows a list to its end.
#[test]
fn dropping_a_recursive_value_frees_every_node() {
    on_each_target(|on| {
        let node = |tail| pair(tail, Val::u8(7));
        let mut last = on.holding(7, &list(), &node(none()));
        last.align_log2 = TargetLayout::current().pointer_align_log2;
        let mut mem = on.memory();
        mem.push(last);
        let first = node(some(Val::BoxPtr { ptr: at(7, 0), len: None }));
        let blocks = [block(&[], drop_of(1, &[], 1)), block(&[], ret())];
        let (got, mem) = on.run(program(&[body(1, &[Ty::Unit, list()], &blocks)]), &[first], &mem);
        assert_eq!((got, ids(&mem)), (Returned(Val::Unit), vec![1, 2, 3, 4, 5, 6]));
    });
}

/// `match opt { Some(v) => .. }` moves `v` out. The drop glue of `opt` then
/// reads its discriminant, but nothing may read the payload.
#[test]
fn an_enum_keeps_its_discriminant_when_its_payload_moves() {
    on_each_target(discriminant_after_move);
}

fn discriminant_after_move(on: Target) {
    let some_payload = |ty: &Ty| [json!({ "kind": "downcast", "variant_idx": 1 }), field(0, ty)];
    let vec_ty = vec_of(U8);
    let opt = option(vec_ty.clone());
    let isize_ty = int(IntWidth::Isize, true);
    let take = assign(2, usage(move_place(1, &some_payload(&vec_ty))));
    let discriminant =
        assign(0, json!({ "kind": "discriminant", "place": { "local": 1, "projection": [] } }));
    let tys = [isize_ty, opt.clone(), vec_ty.clone()];
    let blocks = [block(&[take.clone(), discriminant], ret())];
    assert_eq!(on.run_blocks(&tys, &[some(VEC)], &blocks).0, Returned(Val::isize_val(1)));

    let tys = [vec_ty.clone(), opt, vec_ty.clone()];
    let again = assign(0, usage(move_place(1, &some_payload(&vec_ty))));
    let twice = [block(&[take, again], ret())];
    let moved = Undefined(Some(UbClass::MoveDeinitLocalRead));
    assert_eq!(on.run_blocks(&tys, &[some(VEC)], &twice).0, moved);
}

/// `match e { E::B(v, n) => .. }` moves the fields of a variant one by one.
#[test]
fn a_field_moves_out_of_a_variant_and_leaves_the_others() {
    on_each_target(|on| {
        let vec_ty = vec_of(U8);
        let both = word_struct(211, 5, &[(1, vec_ty.clone()), (4, USIZE)]);
        let align_log2 = TargetLayout::current().pointer_align_log2;
        let shape = tagged(212, words(5), align_log2, &[word_struct(213, 5, &[]), both]);
        let of_both = |i, ty: &Ty| usage(move_place(1, &[downcast(1), field(i, ty)]));
        let args = [Val::AdtVal { variant: 1, payload: Box::new(pair(VEC, Val::usize_val(9))) }];
        let tys = [tuple(&[vec_ty.clone(), USIZE]), shape, vec_ty.clone(), USIZE];
        let take = [assign(2, of_both(0, &vec_ty)), assign(3, of_both(1, &USIZE))];
        let both = assign(0, json!({ "kind": "aggregate_tuple", "fields": [mv(2), mv(3)] }));
        let blocks = [block(&[&take[..], &[both]].concat(), ret())];
        let got = on.run_blocks(&tys, &args, &blocks).0;
        assert_eq!(got, Returned(pair(VEC, Val::usize_val(9))));
        // The value holds another variant.
        let other = [Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(Vec::new())) }];
        assert_eq!(on.run_blocks(&tys, &other, &blocks).0, Unsupported);
    });
}

/// A field moved from a payload leaves the sibling available to move in
/// either order. An inactive variant is unsupported. Rust projects a
/// place without reading its tag, so a mismatch alone cannot establish UB.
#[test]
fn moving_one_owned_field_keeps_the_other_in_the_active_variant() {
    on_each_target(|on| {
        let vec_ty = vec_of(U8);
        let box_ty = boxed(U8);
        let fields = [(1, vec_ty.clone()), (4, box_ty.clone())];
        let variants = [word_struct(232, 5, &[]), word_struct(233, 5, &fields)];
        let en = tagged(231, words(5), TargetLayout::current().pointer_align_log2, &variants);
        let take = |i: usize| {
            let path = [json!({"kind": "downcast", "variant_idx": 1}), field(i, &fields[i].1)];
            assign(i + 2, usage(move_place(1, &path)))
        };
        let tys = [Ty::Unit, en, vec_ty, box_ty];
        for first in [0, 1] {
            let blocks = [
                block(&[take(first), take(1 - first)], drop_of(2, &[], 1)),
                block(&[], drop_of(3, &[], 2)),
                block(&[], ret()),
            ];
            let (got, ids) = on.run_blocks(&tys, &[variant(1, &[VEC, BOX])], &blocks);
            assert_eq!((got, ids), (Returned(Val::Unit), vec![1, 2, 3, 5]));
            let wrong = on.run_blocks(&tys, &[variant(0, &[])], &blocks);
            assert_eq!(wrong.0, Unsupported);
        }
    });
}

/// The replacement builder borrows an Option<Range<usize>> before
/// consuming its payload, so the last downcast reads a stack slot.
#[test]
fn borrowed_range_option_moves_out_of_its_stack_slot() {
    on_each_target(|on| {
        let span = range(USIZE);
        let variants = [word_struct(235, 3, &[]), word_struct(236, 3, &[(1, span.clone())])];
        let en = tagged(234, words(3), TargetLayout::current().pointer_align_log2, &variants);
        let loan = assign(
            2,
            json!({
                "kind": "ref", "mutability": "shared", "place": { "local": 1, "projection": [] }
            }),
        );
        let path = [json!({ "kind": "downcast", "variant_idx": 1 }), field(0, &span)];
        let take = assign(0, usage(move_place(1, &path)));
        let blocks = [block(&[loan, take], ret())];
        let tys = [span, en.clone(), reference(SHARED, en)];
        let valid = on.run_blocks(&tys, &[variant(1, &[Val::range(3, 8)])], &blocks);
        assert_eq!(valid.0, Returned(Val::range(3, 8)));
        let wrong = on.run_blocks(&tys, &[variant(0, &[])], &blocks);
        assert_eq!(wrong.0, Unsupported);
    });
}

/// The heap buffers that a call makes and returns are the caller's, and those
/// that it leaks are left.
#[test]
fn a_returned_vec_brings_its_buffer() {
    on_each_target(|on| {
        let with_capacity = json!({ "kind": "vec_with_capacity", "elem": U8 });
        let blocks =
            [block(&[], core_call(with_capacity, &[constant(&USIZE, 4)], 0, 1)), block(&[], ret())];
        let want = Val::Vec { ptr: at(7, 0), cap: 4, len: 0 };
        let (got, mem) = on.run_blocks(&[vec_of(U8)], &[], &blocks);
        assert_eq!((got, mem), (Returned(want), vec![1, 2, 3, 4, 5, 6, 7]));
    });
}

/// A `Vec` holds at most `isize::MAX` bytes, and at most `usize::MAX` elements
/// without a size.
#[test]
fn the_capacity_of_a_vec_overflows_at_the_width_of_the_target() {
    on_each_target(|on| {
        let target = TargetLayout::current();
        let with_capacity = |elem: &Ty, cap: u64| {
            let op = json!({ "kind": "vec_with_capacity", "elem": elem });
            call_for(on.name, &[], &op, &[(USIZE, Val::usize_val(cap))], &vec_of(elem.clone())).0
        };
        assert_eq!(with_capacity(&U16, target.isize_max_bytes() / 2), Unwound);
        assert!(matches!(with_capacity(&U16, 8), Returned(_)));
        assert!(matches!(with_capacity(&Ty::Unit, target.usize_max()), Returned(_)));

        // Add elements to a `Vec` without a buffer that has `len` elements.
        let add = |op: &str, elem: &Ty, len: u64, more: (Ty, Val)| {
            let vec = Val::Vec { ptr: PtrVal { alloc_id: None, ..at(0, 2) }, cap: 0, len };
            let vec_ty = vec_of(elem.clone());
            let mem = [on.holding(1, &vec_ty, &vec)];
            let args = [(reference(MUT, vec_ty), ptr(1, 0)), more];
            call_for(on.name, &mem, &json!({ "kind": op }), &args, &Ty::Unit).0
        };
        let reserve =
            |elem, len, more| add("vec_reserve", &elem, len, (USIZE, Val::usize_val(more)));
        assert_eq!(reserve(U16, 0, 8), Returned(Val::Unit));
        assert_eq!(reserve(U16, 0, target.isize_max_bytes() / 2), Unwound);

        let last = target.usize_max();
        let units = (reference(SHARED, slice(Ty::Unit)), slice_at(1, 0, 1));
        for (len, want) in [(last - 1, Returned(Val::Unit)), (last, Unwound)] {
            assert_eq!(reserve(Ty::Unit, len, 1), want);
            assert_eq!(add("vec_push", &Ty::Unit, len, (Ty::Unit, Val::Unit)), want);
            assert_eq!(add("vec_extend_from_slice", &Ty::Unit, len, units.clone()), want);
        }
    });
}

/// `rustc` refuses types of `obj_size_bound` bytes and more.
#[test]
fn a_type_too_large_for_the_target_is_refused() {
    let union_of = |size: u64| {
        let layout = json!({ "id": 240, "size": size, "align_log2": 0, "field_offsets": [0] });
        ty(json!({ "kind": "union", "layout": layout, "fields": [array(U8, size)] }))
    };
    on_each_target(|_| {
        let bound = TargetLayout::current().obj_size_bound();
        let size_of = |size| layout_of_ty(&union_of(size), true).map(|lay| lay.size);
        assert_eq!((size_of(bound - 1), size_of(bound)), (Some(bound - 1), None));
    });
    // Only a 16-bit target cannot hold the largest vector that `rustc` has.
    let vector = |lanes: usize| {
        let elem = SimdElemTy::Int(IntTy { width: IntWidth::I8, signed: false });
        Ty::Simd { elem, lanes, align_log2: 4 }
    };
    on_each_target(|on| {
        assert_eq!(is_supported_v2_local_ty(&vector(1 << 15)), on.name != MSP430);
        assert!(is_supported_v2_local_ty(&vector((1 << 15) - 16)));
    });
    let limit = 1 << 15;
    let zeroed = |target, len| {
        let ty = array(U8, len);
        call_for(target, &[], &json!({ "kind": "mem_zeroed", "ty": ty }), &[], &ty).0
    };
    assert!(matches!(zeroed(ARMV7, limit), Returned(_)));
    assert!(matches!(zeroed(MSP430, limit - 1), Returned(_)));
    assert_eq!(zeroed(MSP430, limit), Unsupported);
    let advance = |target, len| {
        let ty = array(U8, len);
        let op = json!({ "kind": "ptr_wrapping_add", "mutability": "shared", "pointee": ty });
        let args = [(raw(SHARED, ty.clone()), ptr(1, 0)), (USIZE, Val::usize_val(1))];
        call_for(target, &[], &op, &args, &raw(SHARED, ty)).0
    };
    assert_eq!(advance(ARMV7, limit), Returned(ptr(1, limit)));
    assert_eq!(advance(MSP430, limit - 1), Returned(ptr(1, limit - 1)));
    assert_eq!(advance(MSP430, limit), Unsupported);
}

/// `wrapping_sub` and its relatives wrap at the end of the address space.
#[test]
fn wrapping_pointer_arithmetic_has_the_width_of_the_target() {
    on_each_target(|on| {
        let last = TargetLayout::current().usize_max();
        let isize_ty = int(IntWidth::Isize, true);
        let step = |op: &str, from, count: (Ty, Val)| {
            let op = json!({ "kind": op, "mutability": "shared", "pointee": U16 });
            let args = [(raw(SHARED, U16), ptr(1, from)), count];
            call_for(on.name, &on.memory(), &op, &args, &raw(SHARED, U16)).0
        };
        let one = || (USIZE, Val::usize_val(1));
        assert_eq!(step("ptr_wrapping_sub", 0, one()), Returned(ptr(1, last - 1)));
        let back = (isize_ty, Val::isize_val(-1));
        assert_eq!(step("ptr_wrapping_offset", 0, back.clone()), Returned(ptr(1, last - 1)));
        assert_eq!(step("ptr_wrapping_add", last - 1, one()), Returned(ptr(1, 0)));
        assert_eq!(step("ptr_wrapping_byte_sub", 0, one()), Returned(ptr(1, last)));
        assert!(matches!(step("ptr_offset", 0, back), Undefined(_)));
    });
}

/// The metadata of a trait object is the index of a vtable. The pointers of the
/// target must hold it, and the address of the object.
#[test]
fn a_trait_object_beyond_the_address_space_is_refused() {
    on_each_target(|on| {
        let take = |ty: Ty, val| {
            let entry = body(1, &[Ty::Unit, ty], &[block(&[], ret())]);
            on.run(program(&[entry]), &[val], &on.memory()).0
        };
        let metadata = |vtable| take(Ty::DynMetadata { trait_id: 9 }, Val::DynMeta(vtable));
        let object = |offset, vtable| {
            let val = Val::DynPtr { ptr: at(1, offset), vtable };
            take(reference(SHARED, Ty::DynTrait { trait_id: 9 }), val)
        };
        // The program has no vtable at all.
        let last = TargetLayout::current().usize_max();
        assert!(matches!(metadata(last), Undefined(_)));
        assert!(matches!(object(0, last), Undefined(_)));
        if let Some(beyond) = last.checked_add(1) {
            assert_eq!(metadata(beyond), Unsupported);
            assert_eq!(object(0, beyond), Unsupported);
            assert_eq!(object(beyond, 0), Unsupported);
        }
    });
}

/// A slice constant, and the slice made from an array, must have a length and
/// an address that the pointers of the target can hold.
#[test]
fn a_slice_beyond_the_address_space_is_refused() {
    on_each_target(|on| {
        let assigned = |array: Ty, slice: Ty, value: Value| {
            let tys = [Ty::Unit, raw(SHARED, array), slice];
            let entry = body(1, &tys, &[block(&[assign(2, value)], ret())]);
            on.run(program(&[entry]), &[ptr(1, 0)], &on.memory()).0
        };
        let constant = |offset, len| {
            let ty = raw(SHARED, slice(U8));
            let memory = json!({
                "kind": "rodata_ref", "bytes": [], "align_log2": 0, "offset_bytes": offset,
                "slice_len": len,
            });
            let value = usage(json!({ "kind": "constant", "ty": ty, "lit": memory }));
            assigned(array(U8, 1), ty, value)
        };
        // A longer array of `u8` is too large, but `()` has no size.
        let from_array = |len| {
            let ty = raw(SHARED, slice(Ty::Unit));
            let cast = json!({ "kind": "cast", "cast_kind": "unsize", "operand": cp(1), "ty": ty });
            assigned(array(Ty::Unit, len), ty, cast)
        };
        let last = TargetLayout::current().usize_max();
        assert_eq!(constant(last, last), Returned(Val::Unit));
        assert_eq!(from_array(last), Returned(Val::Unit));
        if let Some(beyond) = last.checked_add(1) {
            assert_eq!(constant(beyond, 0), Unsupported);
            assert_eq!(constant(0, beyond), Unsupported);
            assert_eq!(from_array(beyond), Unsupported);
        }
    });
}

/// `x = x` copies the memory of `x` to itself, which is undefined, unless `x`
/// is a pair of scalars that have the same alignment on the target.
#[test]
fn a_pair_of_equally_aligned_scalars_may_be_assigned_to_itself() {
    on_each_target(|on| {
        let word = TargetLayout::current().pointer_align_log2;
        let int32 = TargetLayout::current().i32_align_log2;
        let function = PtrVal { alloc_id: Some(0), offset_bytes: 1, width: IntWidth::Isize };
        for (ty, val, align_log2) in [
            (U8, Val::u8(1), 0),
            (U32, Val::u32(2), int32),
            (Ty::Char, Val::Char('c'), int32),
            (USIZE, Val::usize_val(3), word),
            (Ty::FnPtr { id: 1 }, Val::Ptr(function), word),
        ] {
            let both = tuple(&[ty.clone(), reference(SHARED, U8)]);
            let statements = [assign(1, usage(cp(1))), assign(0, usage(cp(1)))];
            let entry = body(1, &[both.clone(), both], &[block(&statements, ret())]);
            let val = pair(val, ptr(1, 0));
            let got = on.run(program(&[entry]), std::slice::from_ref(&val), &on.memory()).0;
            let want = if align_log2 == word {
                Returned(val)
            } else {
                Undefined(Some(UbClass::ConservativeOverlappingAssignCopy))
            };
            assert_eq!(got, want, "{ty:?}");
        }
    });
}

/// `SetDiscriminant` writes a tag, and checks a variant that has none.
#[test]
fn setting_a_discriminant_selects_the_variant() {
    on_each_target(set_discriminants);
}

fn set_discriminants(on: Target) {
    let shape = result(220, U8, Ty::Bool);
    let set = |variant: usize| {
        json!({
            "kind": "set_discriminant", "variant_idx": variant,
            "place": { "local": 1, "projection": [deref()] },
        })
    };
    let then = |shape: &Ty, variant, mem: &[Allocation], ret_ty: &Ty, value: Value| {
        let tys = [ret_ty.clone(), reference(MUT, shape.clone())];
        let blocks = [block(&[set(variant), assign(0, value)], ret())];
        on.run(program(&[body(1, &tys, &blocks)]), &[ptr(1, 0)], mem).0
    };
    let as_variant = |shape: &Ty, variant, first: &[u8]| {
        let read = usage(copy_place(1, &[deref()]));
        then(shape, variant, &[alloc(1, MUT, first)], shape, read)
    };
    assert_eq!(as_variant(&shape, 0, &[1, 1]), Returned(variant(0, &[Val::u8(1)])));
    assert_eq!(as_variant(&shape, 1, &[0, 1]), Returned(variant(1, &[Val::Bool(true)])));
    assert!(matches!(as_variant(&shape, 1, &[0, 7]), Undefined(_)), "7 is no `bool`");
    // `Option<bool>` has the niche 2, and `Some` no tag of its own.
    let opt = option(Ty::Bool);
    assert_eq!(as_variant(&opt, 0, &[1]), Returned(none()));
    assert_eq!(as_variant(&opt, 1, &[1]), Returned(some(Val::Bool(true))));
    assert_eq!(as_variant(&opt, 1, &[2]), Undefined(None));
    // The niche of a box is null, and that of a `Vec` a capacity that is one
    // word of ones.
    let place = json!({ "local": 1, "projection": [deref()] });
    let discriminant = json!({ "kind": "discriminant", "place": place });
    let isize_ty = int(IntWidth::Isize, true);
    for (elem, val) in [(boxed(U8), BOX), (vec_of(U8), VEC)] {
        let (opt, mut mem) = (option(elem), on.memory());
        let tag =
            |variant, mem: &[Allocation]| then(&opt, variant, mem, &isize_ty, discriminant.clone());
        mem[0] = on.holding(1, &opt, &some(val.clone()));
        assert_eq!(tag(0, &mem), Returned(Val::isize_val(0)), "{opt:?}");
        assert_eq!(tag(1, &mem), Returned(Val::isize_val(1)), "{opt:?}");
        mem[0] = on.holding(1, &opt, &none());
        assert_eq!(tag(1, &mem), Undefined(None), "{opt:?}");
        // A local that was borrowed is in memory, where only its tag is read.
        let local = json!({ "local": 1, "projection": [] });
        let borrow = json!({ "kind": "ref", "mutability": "shared", "place": local });
        let read = json!({ "kind": "discriminant", "place": local });
        let blocks = [block(&[assign(2, borrow), assign(0, read)], ret())];
        let tys = [isize_ty.clone(), opt.clone(), reference(SHARED, opt.clone())];
        for (val, want) in [(none(), 0), (some(val), 1)] {
            assert_eq!(on.run_blocks(&tys, &[val], &blocks).0, Returned(Val::isize_val(want)));
        }
    }
}

impl Target {
    fn cast(self, kind: &str, ret_ty: &Ty, arg: (Ty, Val)) -> Got {
        let value = json!({ "kind": "cast", "cast_kind": kind, "operand": mv(1), "ty": ret_ty });
        let blocks = [block(&[assign(0, value)], ret())];
        self.run_blocks(&[ret_ty.clone(), arg.0], &[arg.1], &blocks).0
    }
}

#[test]
fn transmutes_reinterpret_bytes_of_one_size() {
    on_each_target(transmutes);
}

fn transmutes(on: Target) {
    let transmute = |ret_ty: &Ty, arg| on.cast("transmute", ret_ty, arg);
    let half = (U16, Val::u16(0x0201));
    assert_eq!(transmute(&array(U8, 2), half.clone()), Returned(u8s(&on.stored_u16(0x0201))));
    assert_eq!(transmute(&U32, half), Unsupported, "sizes differ");
    assert!(matches!(transmute(&Ty::Bool, (U8, Val::u8(2))), Undefined(_)));
    assert_eq!(transmute(&Ty::Bool, (U8, Val::u8(1))), Returned(Val::Bool(true)));
    // `&[u8]` as `&str` and back, and `&[u8; 4]` as `&u32`.
    let (text, bytes) = (reference(SHARED, Ty::Str), reference(SHARED, slice(U8)));
    let run = slice_at(1, 0, 3);
    assert_eq!(transmute(&text, (bytes.clone(), run.clone())), Returned(run.clone()));
    assert_eq!(transmute(&bytes, (text, run.clone())), Returned(run));
    let quad = reference(SHARED, array(U8, 4));
    assert_eq!(transmute(&reference(SHARED, U32), (quad.clone(), ptr(1, 4))), Returned(ptr(1, 4)));
    let misaligned = transmute(&reference(SHARED, U32), (quad, ptr(1, 1)));
    assert!(matches!(misaligned, Undefined(_)), "{misaligned:?}");
    // The address of a function is not a number.
    let function = PtrVal { alloc_id: Some(0), offset_bytes: 1, width: IntWidth::Isize };
    let pointer = |id| Ty::FnPtr { id };
    assert_eq!(transmute(&USIZE, (pointer(1), Val::Ptr(function))), Unsupported);
    let same = transmute(&pointer(1), (pointer(1), Val::Ptr(function)));
    assert_eq!(same, Returned(Val::Ptr(function)));
    // Nor does it get another signature.
    assert_eq!(transmute(&pointer(2), (pointer(1), Val::Ptr(function))), Unsupported);
    // Nor is a number the address of a function, not even behind a reference.
    assert_eq!(transmute(&pointer(1), (USIZE, Val::usize_val(1))), Unsupported);
    let words = (reference(SHARED, USIZE), ptr(1, 0));
    assert_eq!(transmute(&reference(SHARED, pointer(1)), words), Unsupported);
    let same = transmute(&pointer(1), (pointer(1), Val::usize_val(1)));
    assert_eq!(same, Returned(Val::usize_val(1)));
}

/// Safe code may assume that a `str` is UTF-8. A run can start with one that
/// is not, and may pass it on.
#[test]
fn a_transmute_makes_no_str_that_is_not_utf8() {
    on_each_target(|on| {
        let (text, bytes) = (reference(SHARED, Ty::Str), reference(SHARED, slice(U8)));
        // "é", and the first byte of another one.
        let memory = [alloc(1, MUT, &[0xc3, 0xa9, 0xc3])];
        let transmute = |from: &Ty, len| {
            let cast = json!({
                "kind": "cast", "cast_kind": "transmute", "operand": mv(1), "ty": text,
            });
            let blocks = [block(&[assign(0, cast)], ret())];
            let program = program(&[body(1, &[text.clone(), from.clone()], &blocks)]);
            on.run(program, &[slice_at(1, 0, len)], &memory).0
        };
        assert_eq!(transmute(&bytes, 2), Returned(slice_at(1, 0, 2)));
        assert_eq!(transmute(&bytes, 3), Unsupported);
        assert_eq!(transmute(&text, 3), Returned(slice_at(1, 0, 3)));
    });
}

/// A raw pointer reads any bytes but zeros as a function pointer. A function
/// that uses raw pointers may not return one.
#[test]
fn a_function_pointer_from_a_raw_pointer_is_not_returned() {
    on_each_target(|on| {
        let read = |ret_ty: &Ty| {
            let place = json!({ "local": 1, "projection": [] });
            let address = json!({ "kind": "address_of", "mutability": "shared", "place": place });
            let pointer = raw(SHARED, ret_ty.clone());
            let cast = json!({
                "kind": "cast", "cast_kind": "ptr_to_ptr", "operand": mv(2), "ty": pointer,
            });
            let load = usage(copy_place(3, &[deref()]));
            let statements = [assign(2, address), assign(3, cast), assign(0, load)];
            let tys = [ret_ty.clone(), USIZE, raw(SHARED, USIZE), pointer];
            on.run_blocks(&tys, &[Val::usize_val(1)], &[block(&statements, ret())]).0
        };
        let function = Ty::FnPtr { id: 1 };
        assert_eq!(read(&USIZE), Returned(Val::usize_val(1)));
        assert_eq!(read(&function), Unsupported);
        assert_eq!(read(&array(function, 1)), Unsupported);
    });
}

#[test]
fn a_box_lends_its_contents() {
    on_each_target(|on| {
        let lend = |m| on.cast("box_as_ref", &reference(m, U8), (boxed(U8), BOX));
        assert_eq!(lend(SHARED), Returned(ptr(6, 0)));
        assert_eq!(lend(MUT), Unsupported);
    });
}

/// Bytes that no field covers stay uninitialized, and one field may be read as
/// another.
#[test]
fn unions_share_their_bytes_between_fields() {
    on_each_target(union_fields);
}

fn union_fields(on: Target) {
    let layout = json!({ "id": 230, "size": 2, "align_log2": 1, "field_offsets": [0, 0] });
    let shape = ty(json!({ "kind": "union", "layout": layout, "fields": [U8, U16] }));
    let build = |idx: usize, val: Value| {
        assign(
            1,
            json!({ "kind": "aggregate_union", "union_ty": shape, "field_idx": idx, "val": val }),
        )
    };
    let read = |idx: usize, ty: &Ty, stmts: &[Value]| {
        let mut stmts = stmts.to_vec();
        stmts.push(assign(0, usage(copy_place(1, &[field(idx, ty)]))));
        on.run_blocks(&[ty.clone(), shape.clone()], &[], &[block(&stmts, ret())]).0
    };
    let word = build(1, constant(&U16, 0x1234));
    let [first, second] = on.stored_u16(0x1234);
    assert_eq!(read(0, &U8, std::slice::from_ref(&word)), Returned(Val::u8(first)));
    let byte = build(0, constant(&U8, 7));
    let uninit = Undefined(Some(UbClass::UninitMemoryRead));
    assert_eq!(read(1, &U16, std::slice::from_ref(&byte)), uninit);
    let store = |idx: usize, ty: &Ty, bits| {
        let place = json!({ "local": 1, "projection": [field(idx, ty)] });
        json!({ "kind": "assign_place", "place": place, "value": usage(constant(ty, bits)) })
    };
    let mixed = on.read_u16([7, second]);
    assert_eq!(read(1, &U16, &[word, store(0, &U8, 7)]), Returned(Val::u16(mixed)));
    assert_eq!(read(0, &U8, &[byte, store(1, &U16, 0x1234)]), Returned(Val::u8(first)));
    // The first write to a union initializes it.
    assert_eq!(read(0, &U8, &[store(0, &U8, 7)]), Returned(Val::u8(7)));
    let uninit = Val::Bytes(vec![AllocByte::Uninit]);
    let invalid = Undefined(Some(UbClass::InvalidMemoryValue));
    assert_eq!(on.cast("transmute", &U8, (maybe_uninit(), uninit)), invalid);
}

/// A write to a field of a union, or to a part of one, changes the bytes of the
/// place that it names and no others. The rest need not have a value.
#[test]
fn writes_to_a_part_of_a_union_keep_the_rest() {
    on_each_target(union_parts);
}

fn union_parts(on: Target) {
    // The second byte of `half` is padding, which `bytes` covers.
    let half = strukt(231, 4, 1, &[(0, U8), (2, U16)]);
    let layout = json!({ "id": 232, "size": 4, "align_log2": 1, "field_offsets": [0, 0] });
    let fields = [half.clone(), array(U8, 4)];
    let shape = ty(json!({ "kind": "union", "layout": layout, "fields": fields }));
    let init = |byte| AllocByte::Init { byte, prov: None };
    let write = |projection: &[Value], value: Value, old: [AllocByte; 4]| {
        let place = json!({ "local": 1, "projection": projection });
        let store = json!({ "kind": "assign_place", "place": place, "value": usage(value) });
        let tys = [shape.clone(), shape.clone(), U16, half.clone()];
        let args = [Val::Bytes(old.to_vec()), Val::u16(0x1234), pair(Val::u8(7), Val::u16(0x1234))];
        on.run_blocks(&tys, &args, &[block(&[store, assign(0, usage(cp(1)))], ret())]).0
    };
    let [first, second] = on.stored_u16(0x1234).map(init);
    let union = |bytes: [AllocByte; 4]| Returned(Val::Bytes(bytes.to_vec()));
    let old = [1, 2, 3, 4].map(init);
    let uninit = AllocByte::Uninit;
    let word = [field(0, &half), field(1, &U16)];
    assert_eq!(write(&word, cp(2), old), union([old[0], old[1], first, second]));
    assert_eq!(write(&word, cp(2), [uninit; 4]), union([uninit, uninit, first, second]));
    let whole = write(&[field(0, &half)], cp(3), old);
    assert_eq!(whole, union([init(7), uninit, first, second]));
}

#[test]
fn raw_pointers_are_built_from_an_address_and_metadata() {
    on_each_target(raw_pointer_parts);
}

fn raw_pointer_parts(on: Target) {
    let bytes = raw(SHARED, slice(U8));
    let build = |pointee: &Ty, meta: Ty, val: Val| {
        let value = json!({
            "kind": "aggregate_raw_ptr", "pointee_ty": pointee, "mutability": "shared",
            "data_ptr": mv(1), "meta": mv(2),
        });
        let tys = [raw(SHARED, pointee.clone()), raw(SHARED, U16), meta];
        on.run_blocks(&tys, &[ptr(1, 2), val], &[block(&[assign(0, value)], ret())]).0
    };
    assert_eq!(build(&slice(U8), USIZE, Val::usize_val(3)), Returned(slice_at(1, 2, 3)));
    assert_eq!(build(&U8, Ty::Unit, Val::Unit), Returned(ptr(1, 2)));
    assert_eq!(build(&U8, USIZE, Val::usize_val(3)), Unsupported);
    // Its metadata can be read back.
    let metadata = json!({ "kind": "unary", "op": "ptr_metadata", "operand": mv(1) });
    let blocks = [block(&[assign(0, metadata)], ret())];
    let got = on.run_blocks(&[USIZE, bytes], &[slice_at(1, 2, 3)], &blocks).0;
    assert_eq!(got, Returned(Val::usize_val(3)));
}

/// Floats are compared, and only compared: a NaN differs from every float.
#[test]
fn floats_are_ordered_like_ieee_754() {
    let f32_ty = ty(json!({ "kind": "float", "width": "f32" }));
    let compare = |op: &str, a: f32, b: f32| {
        let value = json!({ "kind": "binary", "op": op, "left": mv(1), "right": mv(2) });
        let args = [a, b].map(|x| Val::u32(x.to_bits()));
        let tys = [Ty::Bool, f32_ty.clone(), f32_ty.clone()];
        run(body(2, &tys, &[block(&[assign(0, value)], ret())]), &args, &[]).0
    };
    for (a, b) in [(0.0, -0.0), (1.0, 2.0), (-1.0, -2.0), (-1.0, 1.0), (f32::NAN, 1.0)] {
        for (op, want) in [
            ("eq", a == b),
            ("ne", a != b),
            ("lt", a < b),
            ("le", a <= b),
            ("gt", a > b),
            ("ge", a >= b),
        ] {
            assert_eq!(compare(op, a, b), Returned(Val::Bool(want)), "{a} {op} {b}");
        }
    }
    assert_eq!(compare("add", 1.0, 2.0), Unsupported);
    let negate = json!({ "kind": "unary", "op": "neg", "operand": mv(1) });
    let blocks = [block(&[assign(0, negate)], ret())];
    let args = [Val::u32(1.5f32.to_bits())];
    let got = run(body(1, &[f32_ty.clone(), f32_ty], &blocks), &args, &[]).0;
    assert_eq!(got, Returned(Val::u32((-1.5f32).to_bits())));
}
