// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `<[T]>::sort_unstable_by_key` by an integer field
//! (`Trusted.MirSemantics.execSliceSortByKey`).

use anneal_mir_eval::{StructLayout, UnionTy};

use super::{
    targets::{Target, on_each_target, words},
    *,
};

const I8: Ty = int(IntWidth::I8, true);

/// Sort the `len` elements of type `elem` that `bytes` holds.
pub(super) fn sort_on(
    target: &str,
    elem: Ty,
    path: &[usize],
    len: u64,
    bytes: &[u8],
) -> (Got, Vec<Allocation>) {
    let op = json!({ "kind": "slice_sort_by_key", "path": path });
    let args = [(reference(MUT, slice(elem)), slice_at(1, 0, len))];
    call_for(target, &[alloc(1, MUT, bytes)], &op, &args, &Ty::Unit)
}

fn sort(elem: Ty, path: &[usize], len: u64, bytes: &[u8]) -> (Got, Vec<Allocation>) {
    sort_on(X86_64, elem, path, len, bytes)
}

#[track_caller]
fn check_sorted(elem: Ty, path: &[usize], len: u64, bytes: &[u8], want: &[u8]) {
    assert_eq!(sort(elem, path, len, bytes), (Returned(Val::Unit), vec![alloc(1, MUT, want)]));
}

#[test]
fn elements_are_ordered_by_the_key() {
    check_sorted(U8, &[], 4, &[3, 1, 3, 2], &[1, 2, 3, 3]);
    check_sorted(I8, &[], 3, &[1, 255, 0], &[255, 0, 1]);
    // The last element is not part of the slice.
    check_sorted(U8, &[], 2, &[9, 8, 7], &[8, 9, 7]);
    check_sorted(U8, &[], 0, &[1], &[1]);
    // `struct { a: (u8, i8), b: u8 }`, by `a.1`.
    let entry = strukt(7, 3, 0, &[(1, strukt(8, 2, 0, &[(0, U8), (1, I8)])), (0, U8)]);
    check_sorted(entry, &[0, 1], 2, &[1, 2, 3, 4, 5, 254], &[4, 5, 254, 1, 2, 3]);
}

/// The bytes of a key are in the order of the target, and an `isize` has the
/// width of its pointers.
#[test]
fn keys_are_read_as_the_target_stores_them() {
    on_each_target(|on: Target| {
        let stored = |keys: &[u16]| keys.iter().flat_map(|k| on.stored_u16(*k)).collect::<Vec<_>>();
        let (got, mem) = sort_on(on.name, U16, &[], 3, &stored(&[256, 255, 1]));
        assert_eq!((got, mem), (Returned(Val::Unit), vec![alloc(1, MUT, &stored(&[1, 255, 256]))]));

        // The bytes of -1 are the same in either order.
        let size = words(1) as usize;
        let signed = int(IntWidth::Isize, true);
        let (minus_one, zero) = (vec![255; size], vec![0; size]);
        let (before, after) = ([&zero[..], &minus_one].concat(), [&minus_one[..], &zero].concat());
        let (got, mem) = sort_on(on.name, signed, &[], 2, &before);
        assert_eq!((got, mem), (Returned(Val::Unit), vec![alloc(1, MUT, &after)]));
    });
}

/// The library may move an element by a typed copy, which does not keep the
/// bytes of its padding, or byte by byte. It moves nothing in a slice of one
/// element.
#[test]
fn bytes_that_are_not_part_of_an_element_have_no_result() {
    let entry = || strukt(9, 4, 1, &[(0, U8), (2, U16)]);
    let op = json!({ "kind": "slice_sort_by_key", "path": [0] });
    let sort_padded = |bytes: &[u8], padding: Option<AllocByte>| {
        let mut given = alloc(1, MUT, bytes);
        if let Some(padding) = padding {
            given.bytes.iter_mut().skip(1).step_by(4).for_each(|byte| *byte = padding);
        }
        let args = [(reference(MUT, slice(entry())), slice_at(1, 0, bytes.len() as u64 / 4))];
        call_for(X86_64, &[given], &op, &args, &Ty::Unit)
    };
    let (two, sorted) = ([2, 0, 3, 4, 1, 0, 5, 6], [1, 0, 5, 6, 2, 0, 3, 4]);
    assert_eq!(sort_padded(&two, None).0, Unsupported);
    let (got, mem) = sort_padded(&two, Some(AllocByte::Uninit));
    assert_eq!(got, Returned(Val::Unit));
    let mut want = alloc(1, MUT, &sorted);
    want.bytes.iter_mut().skip(1).step_by(4).for_each(|byte| *byte = AllocByte::Uninit);
    assert_eq!(mem, [want]);
    let one = [1, 2, 3, 4];
    assert_eq!(sort_padded(&one, None), (Returned(Val::Unit), vec![alloc(1, MUT, &one)]));
}

/// The library does not look at every element as a value of its type, so one
/// without a valid value is no undefined behavior. A reference to the slice
/// does not promise that there is one in an `UnsafeCell`.
#[test]
fn an_element_without_a_value_has_no_result() {
    let cell = Ty::UnsafeCell { inner: Box::new(Ty::Bool) };
    let entry = || strukt(12, 2, 0, &[(0, U8), (1, cell.clone())]);
    assert_eq!(sort(entry(), &[0], 2, &[1, 7, 2, 0]).0, Unsupported);
    check_sorted(entry(), &[0], 2, &[2, 1, 1, 0], &[1, 0, 2, 1]);
}

/// A byte of a union is padding if no field has data in it.
#[test]
fn a_union_may_have_padding() {
    let entry = |size, align_log2, fields: &[Ty]| {
        let field_offsets = vec![0; fields.len()];
        let layout = StructLayout { id: 14, size, align_log2, field_offsets };
        let union = Ty::Union(UnionTy { layout, fields: fields.to_vec() });
        let array = Ty::Array { elem: Box::new(union), len: 1 };
        let size = size as u64;
        strukt(13, 2 * size, align_log2, &[(0, U8), (size, array)])
    };
    check_sorted(entry(1, 0, &[U8, Ty::Bool]), &[0], 2, &[2, 0, 1, 7], &[1, 7, 2, 0]);
    let padded = || entry(2, 1, &[U8, strukt(15, 2, 1, &[(0, U8)])]);
    let op = json!({ "kind": "slice_sort_by_key", "path": [0] });
    let init = |byte| AllocByte::Init { byte, prov: None };
    let sort_with = |last: AllocByte| {
        let pair = |a, b| [init(a), AllocByte::Uninit, init(b), last];
        let mut given = alloc(1, MUT, &[0; 8]);
        given.bytes = [pair(2, 3), pair(1, 5)].concat();
        let args = [(reference(MUT, slice(padded())), slice_at(1, 0, 2))];
        let (got, mem) = call_for(X86_64, &[given.clone()], &op, &args, &Ty::Unit);
        given.bytes = [pair(1, 5), pair(2, 3)].concat();
        (got, mem == [given])
    };
    assert_eq!(sort_with(init(0)).0, Unsupported);
    assert_eq!(sort_with(AllocByte::Uninit), (Returned(Val::Unit), true));
}

#[test]
fn an_unspecified_order_is_refused() {
    let entry = || strukt(10, 2, 0, &[(0, U8), (1, U8)]);
    assert_eq!(sort(entry(), &[0], 2, &[1, 2, 1, 3]).0, Unsupported);
    // Equal elements have only one order.
    check_sorted(entry(), &[0], 3, &[1, 2, 0, 9, 1, 2], &[0, 9, 1, 2, 1, 2]);
}

#[test]
fn a_path_without_an_integer_is_refused() {
    let entry = || strukt(11, 2, 0, &[(0, Ty::Bool), (1, U8)]);
    for path in [&[][..], &[0], &[1, 0], &[2]] {
        assert_eq!(sort(entry(), path, 2, &[1, 2, 1, 2]).0, Unsupported);
    }
}
