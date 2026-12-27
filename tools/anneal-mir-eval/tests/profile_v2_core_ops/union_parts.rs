// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Places inside a field of a union in a local. Reading one reads only its
//! bytes, so the field as a whole need not have a valid value.

use super::{targets::on_each_target, *};

fn ret() -> Value {
    json!({ "kind": "ret" })
}

fn deref() -> Value {
    json!({ "kind": "deref" })
}

fn downcast(variant: usize) -> Value {
    json!({ "kind": "downcast", "variant_idx": variant })
}

/// `enum { A(bool, u8), B, C(u8, !) }` with its tag at byte 0 and its payload
/// at bytes 1 and 2.
fn shape() -> Ty {
    let payload = |id, fields: &[(u64, Ty)]| strukt(id, 3, 0, fields);
    let variants = [
        payload(1, &[(1, Ty::Bool), (2, U8)]),
        payload(2, &[]),
        payload(3, &[(1, U8), (3, Ty::Never)]),
    ];
    tagged(4, 3, 0, &variants)
}

/// `#[repr(C, packed)] struct { flag: bool, word: u16, byte: u8 }`.
fn packed() -> Ty {
    strukt(6, 4, 0, &[(0, Ty::Bool), (1, U16), (3, U8)])
}

/// `#[repr(C)] struct { head: u8, shape: Shape }`.
fn later() -> Ty {
    strukt(7, 4, 0, &[(0, U8), (1, shape())])
}

/// `union { raw: [u8; 4], shape: Shape, packed: Packed, later: Later }`.
fn of_shape() -> Ty {
    let layout = json!({ "id": 5, "size": 4, "align_log2": 0, "field_offsets": [0, 0, 0, 0] });
    let fields = [array(U8, 4), shape(), packed(), later()];
    ty(json!({ "kind": "union", "layout": layout, "fields": fields }))
}

/// Bytes with these values, or without a value.
fn bytes(vals: &[Option<u8>]) -> Val {
    let byte = |val: &Option<u8>| {
        val.map_or(AllocByte::Uninit, |byte| AllocByte::Init { byte, prov: None })
    };
    Val::Bytes(vals.iter().map(byte).collect())
}

fn element(at: u64) -> Value {
    json!({ "kind": "constant_index", "offset": at, "min_length": 4, "from_end": false })
}

#[test]
fn a_place_in_a_union_is_read_alone() {
    on_each_target(|on| {
        // Run one statement on a local of type `ty` that holds `val`.
        let run = |ret_ty: &Ty, value: Value, ty: &Ty, val: Val| {
            let blocks = [block(&[assign(0, value)], ret())];
            on.run(program(&[body(1, &[ret_ty.clone(), ty.clone()], &blocks)]), &[val], &[]).0
        };
        let union_ty = of_shape();
        let read = |place: &[Value], ty: &Ty, vals: &[Option<u8>]| {
            run(ty, usage(copy_place(1, place)), &union_ty, bytes(vals))
        };
        let uninit = Undefined(Some(UbClass::UninitMemoryRead));
        let invalid = Undefined(Some(UbClass::InvalidMemoryValue));

        let raw = field(0, &array(U8, 4));
        let started = [Some(7), None, None, None];
        assert_eq!(read(&[raw.clone(), element(0)], &U8, &started), Returned(Val::u8(7)));
        assert_eq!(read(&[raw.clone(), element(1)], &U8, &started), uninit);
        let whole = |vals: &[Option<u8>]| read(std::slice::from_ref(&raw), &array(U8, 4), vals);
        assert_eq!(whole(&started), uninit);
        let all = whole(&[Some(1), Some(2), Some(3), Some(4)]);
        assert_eq!(all, Returned(u8s(&[1, 2, 3, 4])));
        // The same in an array of unions.
        let both = Val::Array(vec![bytes(&started), bytes(&[None, Some(8), None, None])]);
        let last =
            json!({ "kind": "constant_index", "offset": 1, "min_length": 2, "from_end": false });
        let nested = usage(copy_place(1, &[last, raw.clone(), element(1)]));
        assert_eq!(run(&U8, nested, &array(union_ty.clone(), 2), both), Returned(Val::u8(8)));

        // The tag decides which variant the enum holds. Rust reads no tag here,
        // so one that names no variant is unsupported.
        let of =
            |variant, index, ty: &Ty| [field(1, &shape()), downcast(variant), field(index, ty)];
        for flag in [None, Some(7)] {
            assert_eq!(
                read(&of(0, 1, &U8), &U8, &[Some(0), flag, Some(5), None]),
                Returned(Val::u8(5))
            );
        }
        assert_eq!(read(&of(0, 0, &Ty::Bool), &Ty::Bool, &[Some(0), None, Some(5), None]), uninit);
        assert_eq!(
            read(&of(0, 0, &Ty::Bool), &Ty::Bool, &[Some(0), Some(7), Some(5), None]),
            invalid
        );
        let held = |tag| read(&of(0, 1, &U8), &U8, &[tag, None, Some(5), None]);
        assert!(matches!(held(Some(1)), Undefined(_)), "another variant");
        assert_eq!(held(Some(3)), Unsupported, "no variant");
        assert_eq!(held(None), Unsupported, "no tag");
        let uninhabited = read(&of(2, 0, &U8), &U8, &[Some(2), Some(5), None, None]);
        assert_eq!(uninhabited, Unsupported);

        // So does it for the discriminant.
        let isize_ty = int(IntWidth::Isize, true);
        let discriminant = |tag| {
            let place = json!({ "local": 1, "projection": [field(1, &shape())] });
            let value = json!({ "kind": "discriminant", "place": place });
            run(&isize_ty, value, &union_ty, bytes(&[tag, None, None, None]))
        };
        assert_eq!(discriminant(Some(1)), Returned(Val::isize_val(1)));
        assert_eq!(discriminant(Some(3)), uninit);
        assert_eq!(discriminant(None), uninit);
        assert_eq!(discriminant(Some(2)), uninit);

        // The tag is the one of the enum, wherever the enum is in the union.
        let in_later = [field(3, &later()), field(1, &shape())];
        let held = |tags: [u8; 2]| {
            let vals = [Some(tags[0]), Some(tags[1]), None, Some(5)];
            let place = [&in_later[..], &[downcast(0), field(1, &U8)]].concat();
            let discriminant = json!({
                "kind": "discriminant", "place": { "local": 1, "projection": in_later }
            });
            (read(&place, &U8, &vals), run(&isize_ty, discriminant, &union_ty, bytes(&vals)))
        };
        assert_eq!(held([1, 0]), (Returned(Val::u8(5)), Returned(Val::isize_val(0))));
        let (other, discriminant) = held([0, 1]);
        assert!(matches!(other, Undefined(_)), "{other:?}");
        assert_eq!(discriminant, Returned(Val::isize_val(1)));

        // The evaluator refuses a field that is not aligned, as everywhere.
        let of_packed = |index, ty: &Ty| {
            read(&[field(2, &packed()), field(index, ty)], ty, &[None, Some(1), Some(2), Some(3)])
        };
        assert_eq!(of_packed(2, &U8), Returned(Val::u8(3)));
        assert_eq!(of_packed(1, &U16), Unsupported);
    });
}

/// The types say where a place goes into a union, whatever leads there.
#[test]
fn a_union_is_found_behind_every_projection() {
    on_each_target(|on| {
        // Only byte 0 of the inner union has a value.
        let inner = of_shape();
        let started = || bytes(&[Some(7), None, None, None]);
        let raw = field(0, &array(U8, 4));
        // Read byte `at` of the union that `lead` leads to in a local of type
        // `ty`. Local 2 is the index 1.
        let read = |ty: &Ty, val: Val, lead: &[Value], at: u64| {
            let value = usage(copy_place(1, &[lead, &[raw.clone(), element(at)]].concat()));
            let tys = [U8, ty.clone(), USIZE];
            let program = program(&[body(2, &tys, &[block(&[assign(0, value)], ret())])]);
            on.run(program, &[val, usizes(&[1]).remove(0)], &[]).0
        };

        let two = Val::Array(vec![bytes(&[None; 4]), started()]);
        let index = json!({ "kind": "index", "local": 2 });
        let last =
            json!({ "kind": "constant_index", "offset": 0, "min_length": 1, "from_end": false });
        let tail = json!({ "kind": "subslice", "from": 1, "to": 2, "from_end": false });
        // `union { raw: [u8; 5], holder: #[repr(C)] struct { head: u8, inner } }`
        let holder = strukt(8, 5, 0, &[(0, U8), (1, inner.clone())]);
        let layout = json!({ "id": 9, "size": 5, "align_log2": 0, "field_offsets": [0, 0] });
        let outer = [array(U8, 5), holder.clone()];
        let outer = ty(json!({ "kind": "union", "layout": layout, "fields": outer }));
        // `enum { A, B(inner) }` with its tag at byte 0
        let variants = [strukt(10, 5, 0, &[]), strukt(11, 5, 0, &[(1, inner.clone())])];
        let either = tagged(12, 5, 0, &variants);
        let held = Val::AdtVal { variant: 1, payload: Box::new(Val::Tuple(vec![started()])) };
        let cases = [
            (array(inner.clone(), 2), two.clone(), vec![index]),
            (array(inner.clone(), 2), two, vec![tail, last]),
            (tuple(&[U8, inner.clone()]), pair(Val::u8(1), started()), vec![field(1, &inner)]),
            (either, held, vec![downcast(1), field(0, &inner)]),
            (
                outer,
                bytes(&[None, Some(7), None, None, None]),
                vec![field(1, &holder), field(1, &inner)],
            ),
        ];
        for (ty, val, lead) in cases {
            assert_eq!(read(&ty, val.clone(), &lead, 0), Returned(Val::u8(7)), "{lead:?}");
            let uninit = Undefined(Some(UbClass::UninitMemoryRead));
            assert_eq!(read(&ty, val, &lead, 1), uninit, "{lead:?}");
        }

        // A field with the wrong type is unsupported, whether the type that the
        // projection names is a union or the type of the field is one.
        let pair_ty = tuple(&[U8, inner.clone()]);
        for lead in [[field(0, &inner)], [field(1, &array(inner, 1))]] {
            let val = pair(Val::u8(1), started());
            assert_eq!(read(&pair_ty, val, &lead, 0), Unsupported, "{lead:?}");
        }
    });
}

/// A mention of a place reads nothing but the tag of an enum that the place
/// goes through, which Rust does not read there.
#[test]
fn a_mention_of_a_place_in_a_union_needs_no_value() {
    on_each_target(|on| {
        let union_ty = of_shape();
        let mention = |place: &[Value], ty: &Ty, val: Val| {
            let place = json!({ "local": 1, "projection": place });
            let stmts = [
                json!({ "kind": "place_mention_place", "place": place }),
                assign(0, usage(constant(&U8, 7))),
            ];
            on.run(program(&[body(1, &[U8, ty.clone()], &[block(&stmts, ret())])]), &[val], &[]).0
        };
        let whole = [field(1, &shape())];
        let flag = [field(1, &shape()), downcast(0), field(0, &Ty::Bool)];
        for vals in [[None; 4], [Some(0), Some(7), None, None]] {
            assert_eq!(mention(&whole, &union_ty, bytes(&vals)), Returned(Val::u8(7)));
        }
        assert_eq!(
            mention(&flag, &union_ty, bytes(&[Some(0), Some(7), None, None])),
            Returned(Val::u8(7))
        );
        assert_eq!(mention(&flag, &union_ty, bytes(&[None; 4])), Unsupported);
        assert!(matches!(mention(&[deref()], &union_ty, bytes(&[None; 4])), Unsupported));
    });
}

/// In memory, a field of an enum needs only a valid tag, too.
#[test]
fn a_field_of_an_enum_in_memory_needs_only_the_tag() {
    let read = |bytes: &[u8]| {
        let place = copy_place(1, &[deref(), downcast(0), field(1, &U8)]);
        let blocks = [block(&[assign(0, usage(place))], ret())];
        let tys = [U8, raw(SHARED, shape())];
        run(body(1, &tys, &blocks), &[ptr(1, 0)], &[alloc(1, SHARED, bytes)]).0
    };
    // No `bool` is 7.
    assert_eq!(read(&[0, 7, 5]), Returned(Val::u8(5)));
    assert!(matches!(read(&[1, 7, 5]), Undefined(_)));
    // Rust reads no tag here. So the read is defined for a tag that names no
    // variant, and could be for an enum of which a part cannot be read.
    assert_eq!(read(&[3, 7, 5]), Unsupported);
    assert_eq!(read(&[0, 7]), Unsupported);
}
