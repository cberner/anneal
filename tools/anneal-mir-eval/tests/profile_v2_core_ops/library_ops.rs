// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unchecked indexing, `swap`, `reverse`, `binary_search`, and operations that
//! handle a value part by part.

use anneal_mir_eval::TargetLayout;

use super::{
    schema_walk::vec_of,
    targets::{Target, on_each_target, word_struct, words},
    *,
};

/// Six bytes for the slices of the tests.
fn six() -> [Allocation; 1] {
    [alloc(1, MUT, &[1, 2, 3, 4, 5, 6])]
}

#[test]
fn get_unchecked_by_index_is_undefined_out_of_bounds() {
    on_each_target(|on| {
        let get = |arg_mut, ret_mut, elem: &Ty, len, idx| {
            let args = [
                (reference(arg_mut, slice(elem.clone())), slice_at(1, 0, len)),
                (USIZE, Val::usize_val(idx)),
            ];
            let op = json!({ "kind": "slice_get_unchecked_index" });
            call_for(on.name, &six(), &op, &args, &reference(ret_mut, elem.clone())).0
        };
        let oob = Undefined(Some(UbClass::SliceGetUncheckedOutOfBounds));
        for m in [SHARED, MUT] {
            assert_eq!(get(m, m, &U8, 6, 5), Returned(ptr(1, 5)));
            assert_eq!(get(m, m, &U8, 5, 5), oob, "in the allocation, past the slice");
            assert_eq!(get(m, m, &array(U8, 2), 3, 2), Returned(ptr(1, 4)));
            assert_eq!(get(m, m, &array(U8, 2), 3, 3), oob);
            assert_eq!(get(m, m, &U8, 0, 0), oob);
        }
        assert_eq!(get(MUT, SHARED, &U8, 6, 1), Returned(ptr(1, 1)));
    });
}

#[test]
fn split_at_takes_owned_elements() {
    on_each_target(|on| {
        let split = |elem: &Ty, len, mid| {
            let half = reference(MUT, slice(elem.clone()));
            let args = [(half.clone(), slice_at(1, 0, len)), (USIZE, Val::usize_val(mid))];
            let op = json!({ "kind": "slice_split_at", "mutability": "mut", "elem": elem });
            call_for(on.name, &six(), &op, &args, &tuple(&[half.clone(), half])).0
        };
        for elem in [strukt(95, 2, 0, &[(0, U8), (1, U8)]), array(U8, 2)] {
            let halves = pair(slice_at(1, 0, 1), slice_at(1, 2, 2));
            assert_eq!(split(&elem, 3, 1), Returned(halves));
            assert_eq!(split(&elem, 3, 4), Unwound);
        }
    });
}

/// Only a bounds check may have a raw pointer to a slice of `Vec`s, and nothing
/// one to a slice of ranges.
#[test]
fn raw_pointers_to_slices_of_vecs_only_serve_bounds_checks() {
    let cell = |inner: Ty| Ty::UnsafeCell { inner: Box::new(inner) };
    on_each_target(|on| {
        let with_local = |ty: Ty| {
            let blocks = [block(&[], json!({ "kind": "ret" }))];
            on.run(program(&[body(0, &[Ty::Unit, ty], &blocks)]), &[], &[]).0
        };
        let wrap =
            |ptr: Ty| [ptr.clone(), tuple(&[U8, ptr.clone()]), option(ptr.clone()), cell(ptr)];
        for ty in wrap(raw(SHARED, slice(U8))) {
            assert_eq!(with_local(ty.clone()), Returned(Val::Unit), "{ty:?}");
        }
        // The length of a `&mut [elem]`, read through a pointer.
        let len_through = |mutability, elem: &Ty| {
            let place = json!({ "local": 1, "projection": [{ "kind": "deref" }] });
            let stmts = [
                assign(2, json!({ "kind": "fake_address_of", "place": place })),
                assign(0, json!({ "kind": "unary", "op": "ptr_metadata", "operand": mv(2) })),
            ];
            let arg = reference(MUT, slice(elem.clone()));
            let tys = [USIZE, arg, raw(mutability, slice(elem.clone()))];
            let body = body(1, &tys, &[block(&stmts, json!({ "kind": "ret" }))]);
            on.run(program(&[body]), &[slice_at(1, 0, 0)], &six()).0
        };
        let (vec, range) = (vec_of(U8), Ty::Range { elem: Box::new(USIZE) });
        for elem in [&vec, &range] {
            for ty in wrap(raw(SHARED, slice(elem.clone()))) {
                assert_eq!(with_local(ty.clone()), Unsupported, "{ty:?}");
            }
        }
        assert_eq!(len_through(SHARED, &vec), Returned(Val::usize_val(0)));
        for (mutability, elem) in [(MUT, &vec), (SHARED, &range)] {
            assert_eq!(len_through(mutability, elem), Unsupported, "{elem:?}");
        }
    });
}

/// The bytes of the only allocation in `mem`, with `None` for padding.
fn only_bytes(mem: &[Allocation]) -> Vec<Option<u8>> {
    let [Allocation { bytes, .. }] = mem else { panic!("{mem:?}") };
    let byte = |b: &AllocByte| match b {
        AllocByte::Init { byte, prov: None } => Some(*byte),
        _ => None,
    };
    bytes.iter().map(byte).collect()
}

fn init(bytes: [u8; 6]) -> Vec<Option<u8>> {
    bytes.map(Some).to_vec()
}

#[test]
fn swap_exchanges_elements_or_panics() {
    on_each_target(|on| {
        let swap = |elem: &Ty, len, a, b| {
            let args = [
                (reference(MUT, slice(elem.clone())), slice_at(1, 0, len)),
                (USIZE, Val::usize_val(a)),
                (USIZE, Val::usize_val(b)),
            ];
            let op = json!({ "kind": "slice", "op": { "kind": "swap", "elem": elem } });
            let (got, mem) = call_for(on.name, &six(), &op, &args, &Ty::Unit);
            (got, only_bytes(&mem))
        };
        let done = Returned(Val::Unit);
        assert_eq!(swap(&U8, 6, 0, 5), (done.clone(), init([6, 2, 3, 4, 5, 1])));
        assert_eq!(swap(&U8, 6, 2, 2), (done.clone(), init([1, 2, 3, 4, 5, 6])));
        assert_eq!(swap(&array(U8, 2), 3, 0, 1), (done, init([3, 4, 1, 2, 5, 6])));
        for (a, b) in [(5, 0), (0, 5), (TargetLayout::current().usize_max(), 0)] {
            let unchanged = init([1, 2, 3, 4, 5, 6]);
            assert_eq!(swap(&U8, 5, a, b), (Unwound, unchanged), "swap({a}, {b})");
        }
    });
}

#[test]
fn reverse_makes_typed_copies() {
    on_each_target(|on| {
        let reverse = |elem: &Ty, len| {
            let args = [(reference(MUT, slice(elem.clone())), slice_at(1, 0, len))];
            let op = json!({ "kind": "slice", "op": { "kind": "reverse", "elem": elem } });
            let (got, mem) = call_for(on.name, &six(), &op, &args, &Ty::Unit);
            assert_eq!(got, Returned(Val::Unit));
            only_bytes(&mem)
        };
        assert_eq!(reverse(&U8, 6), init([6, 5, 4, 3, 2, 1]));
        assert_eq!(reverse(&U8, 5), init([5, 4, 3, 2, 1, 6]));
        assert_eq!(reverse(&U8, 1), init([1, 2, 3, 4, 5, 6]));
        assert_eq!(reverse(&U8, 0), init([1, 2, 3, 4, 5, 6]));
        assert_eq!(reverse(&array(U8, 2), 3), init([5, 6, 3, 4, 1, 2]));
        // The second byte of an element is padding. The middle one keeps it.
        let padded = strukt(95, 2, 0, &[(0, U8)]);
        assert_eq!(reverse(&padded, 3), [Some(5), None, Some(3), Some(4), Some(1), None]);
    });
}

/// `Result<usize, usize>`.
pub(super) fn search_result() -> Ty {
    let payload = |id| word_struct(id, 2, &[(1, USIZE)]);
    let align_log2 = TargetLayout::current().pointer_align_log2;
    tagged(96, words(2), align_log2, &[payload(97), payload(98)])
}

/// `u16`s as the target stores them.
fn u16_bytes(on: Target, elems: &[u16]) -> Vec<u8> {
    elems.iter().flat_map(|elem| on.stored_u16(*elem)).collect()
}

fn binary_search(on: Target, elems: &[u16], x: u16) -> Got {
    let mem = [alloc(1, SHARED, &u16_bytes(on, elems)), alloc(2, SHARED, &u16_bytes(on, &[x]))];
    let args = [
        (reference(SHARED, slice(U16)), slice_at(1, 0, elems.len() as u64)),
        (reference(SHARED, U16), ptr(2, 0)),
    ];
    let op = json!({ "kind": "binary_search", "width": "i16", "signed": false });
    let op = json!({ "kind": "slice", "op": op });
    call_for(on.name, &mem, &op, &args, &search_result()).0
}

#[test]
fn binary_search_finds_the_index_that_core_finds() {
    let answer = |r: Result<usize, usize>| {
        let (variant, idx) = match r {
            Ok(idx) => (0, idx),
            Err(idx) => (1, idx),
        };
        let payload = Box::new(Val::Tuple(vec![Val::usize_val(idx as u64)]));
        Returned(Val::AdtVal { variant, payload })
    };
    // Without repeated elements, only one answer is right. The order of these
    // changes if their bytes are swapped.
    let sorted: Vec<u16> = (0..9).map(|i| 100 * i + 50).collect();
    on_each_target(|on| {
        for len in 0..=sorted.len() {
            for x in (0..=900).step_by(10) {
                let elems = &sorted[..len];
                let want = answer(elems.binary_search(&x));
                assert_eq!(binary_search(on, elems, x), want, "{elems:?} {x}");
            }
        }
        // `core` leaves these answers open. They are those of the pinned loop.
        assert_eq!(binary_search(on, &[7, 7, 7, 7], 7), answer(Ok(3)));
        assert_eq!(binary_search(on, &[1, 7, 7, 9], 7), answer(Ok(2)));
        assert_eq!(binary_search(on, &[9, 1, 5], 9), answer(Err(3)));
        assert_eq!(binary_search(on, &[9, 1, 5], 1), answer(Ok(1)));
    });
}

#[test]
fn clone_copies_plain_data() {
    let mem = [alloc(1, SHARED, &[7, 8])];
    let ty = array(U8, 2);
    let args = [(reference(SHARED, ty.clone()), ptr(1, 0))];
    let op = json!({ "kind": "structural", "op": { "kind": "clone", "ty": ty, "copies": true } });
    on_each_target(|on| {
        assert_eq!(call_for(on.name, &mem, &op, &args, &ty).0, Returned(u8s(&[7, 8])));
    });
}
