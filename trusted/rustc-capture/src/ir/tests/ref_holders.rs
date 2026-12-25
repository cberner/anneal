// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Types of references to places that hold references (`super::ref_holders`).

use std::collections::BTreeSet;

use super::*;

fn reference(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn shared(pointee: Ty) -> Ty {
    reference(Mutability::Shared, pointee)
}

fn mutable(pointee: Ty) -> Ty {
    reference(Mutability::Mut, pointee)
}

fn option(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}

fn slice(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}

/// `struct Cursor<'a> { data: Option<&'a [u32]>, at: usize }`.
fn cursor() -> Ty {
    let fields = vec![option(shared(slice(u32_ty()))), usize_ty()];
    Ty::Struct(StructTy::try_new_ptr_or_ref(70, 24, 3, vec![0, 16], fields).unwrap())
}

/// The private state of a slice iterator, with the fields of a crate's own
/// `struct View<'a>(&'a [u32])`.
fn iterator_state() -> Ty {
    let Ty::Struct(state) = raw_struct(71, 16, vec![0], vec![shared(slice(u32_ty()))]) else {
        unreachable!()
    };
    Ty::Struct(StructTy {
        synthetic: Some("anneal:iterator:core::slice::iter::Iter".into()),
        ..state
    })
}

/// `Bound<&[u8]>`, whose variants hold the slice after an eight-byte tag.
fn key_bound() -> Ty {
    let variant = |id, fields: Vec<Ty>| {
        let offsets = if fields.is_empty() { vec![] } else { vec![8] };
        Ty::Struct(StructTy::try_new_bound_variant(id, 24, 3, offsets, fields).unwrap())
    };
    let key = || vec![shared(slice(u8_ty()))];
    let variants = vec![variant(76, key()), variant(77, key()), variant(78, vec![])];
    let discr = IntTy { width: IntWidth::Isize, signed: true };
    let tag = IntTy { width: IntWidth::I64, signed: false };
    let direct = AdtTagEncoding::Direct;
    let bound = AdtEnumTy::try_new(
        75,
        false,
        24,
        3,
        discr,
        vec![0, 1, 2],
        0,
        tag,
        (0, 2),
        direct,
        variants,
    );
    Ty::AdtEnum(Box::new(bound.unwrap()))
}

#[test]
fn ref_holder_predicates_mirror_the_model() {
    let raw = |pointee| Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(pointee) };
    let boxed = Ty::Box { pointee: Box::new(u8_ty()) };
    let mixed = |field| raw_struct(72, 24, vec![0, 8], vec![shared(u8_ty()), field]);
    for holder in [
        shared(u8_ty()),
        mutable(shared(slice(u8_ty()))),
        option(mutable(u8_ty())),
        option(shared(Ty::Str)),
        cursor(),
        mixed(shared(cursor())),
        mixed(u8_ty()),
        // An iterator adapter holds an iterator next to a closure.
        mixed(iterator_state()),
        raw_struct(74, 24, vec![0], vec![key_bound()]),
    ] {
        assert!(holder.is_ref_holder_v2(), "{holder:?}");
        assert!(shared(holder.clone()).is_supported_v2_local(), "{holder:?}");
        assert!(mutable(holder.clone()).is_supported_v2_local(), "{holder:?}");
        assert!(shared(holder.clone()).has_ref_to_holder_v2(), "{holder:?}");
    }
    // Without a reference there is nothing to follow, and the model follows no
    // reference next to a raw pointer or a heap handle, behind a raw pointer,
    // or in an array or tuple. The contracts of an iterator check the slice in
    // it.
    for other in [
        u8_ty(),
        boxed.clone(),
        raw(shared(u8_ty())),
        mixed(raw(u8_ty())),
        mixed(boxed),
        shared(raw(u8_ty())),
        shared(slice(shared(u8_ty()))),
        shared(Ty::DynTrait { trait_id: 0 }),
        option(shared(shared(u8_ty()))),
        Ty::Array { elem: Box::new(shared(u8_ty())), len: 2 },
        Ty::Tuple { fields: vec![shared(u8_ty()), u8_ty()] },
        iterator_state(),
    ] {
        assert!(!other.is_ref_holder_v2(), "{other:?}");
    }
    assert!(shared(iterator_state()).is_supported_v2_local());
    // Every mode has rules of its own for a reference to a `Bound` of a key.
    for bound in [key_bound(), shared(key_bound())] {
        assert!(!bound.is_ref_holder_v2() && !shared(bound.clone()).needs_ref_holder_v2());
    }
    assert!(shared(key_bound()).is_supported_v2_local());
    assert!(!mutable(key_bound()).is_supported_v2_local());
    assert!(!shared(shared(key_bound())).is_supported_v2_local());
    // A return type is judged by its shape, also if no local may have it.
    for inner in [iterator_state(), mixed(raw(u8_ty())), slice(shared(u8_ty()))] {
        assert!(mutable(inner.clone()).has_ref_to_holder_v2(), "{inner:?}");
    }
    assert!(!mutable(raw(u8_ty())).has_ref_to_holder_v2());
}

#[test]
fn each_mode_admits_only_the_references_it_follows() {
    let check = Body::check_signature_local;
    let (v2, tb, concurrent) =
        (AliasingMode::NoAliasingV2, AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2);
    let local = |ty: &Ty, mode| {
        validate_local_tys_for_mode(&[Ty::Unit, ty.clone()], &BTreeSet::new(), mode)
    };
    for nested in [shared(shared(u8_ty())), shared(cursor()), mutable(option(shared(u8_ty())))] {
        // The sequential checks follow what a parameter reaches, but not what a
        // returned reference does.
        assert!(check(1, 1, &nested, v2).is_ok(), "{nested:?}");
        assert!(check(0, 1, &nested, v2).unwrap_err().contains("return type"), "{nested:?}");
        assert!(check(0, 1, &option(nested.clone()), v2).is_err(), "{nested:?}");
        // Neither do the assumptions about an external function.
        for sig in [vec![Ty::Unit, nested.clone()], vec![nested.clone()]] {
            let stub = Body::try_new_external_stub_with_mode(
                sig.len() - 1,
                false,
                sig,
                "rust-path-v1::ext::f".into(),
                v2,
            );
            assert!(stub.unwrap_err().contains("in this signature"), "{nested:?}");
        }
        assert!(local(&nested, v2).is_ok(), "{nested:?}");
    }
    assert!(check(0, 1, &cursor(), v2).is_ok());

    // An `Option<&T>` has a layout only where it can be in memory.
    let holder = shared(cursor());
    for mode in [v2, tb, concurrent] {
        let _scope = mode.enter();
        assert_eq!(option(shared(u8_ty())).v2_layout().is_some(), mode == v2);
        assert_eq!(holder.is_supported_v2_local(), mode == v2);
    }
    assert_eq!(AliasingMode::current(), v2);

    // To the other models the state of a slice iterator is a struct.
    let state = |elem: Ty| {
        let Ty::Struct(state) = iterator_state() else { unreachable!() };
        Ty::Struct(StructTy { fields: vec![shared(slice(elem))], ..state })
    };
    let pair = Ty::Struct(StructTy::try_new(73, 2, 0, vec![0, 1], vec![u8_ty(), u8_ty()]).unwrap());
    assert!(!state(pair.clone()).needs_ref_holder_v2());
    assert!(mutable(state(pair)).needs_ref_holder_v2());
    assert!(!mutable(state(u8_ty())).needs_ref_holder_v2());

    // The other models follow a `&&T` with a flat `T` inside a body only.
    let flat = shared(shared(u8_ty()));
    assert!(local(&flat, tb).is_ok() && local(&flat, concurrent).is_ok());
    assert!(check(1, 1, &flat, concurrent).is_err());
    // The only parameter of a concurrent function may be a key of bytes.
    let key = shared(shared(slice(u8_ty())));
    assert!(check(1, 1, &key, concurrent).is_ok());
    assert!(check(1, 2, &key, concurrent).is_err());
    for holder in [cursor(), shared(cursor()), mutable(option(shared(u8_ty())))] {
        assert!(holder.needs_ref_holder_v2(), "{holder:?}");
        assert!(!holder.is_supported_tb_local(), "{holder:?}");
        assert!(local(&holder, tb).is_err(), "{holder:?}");
        assert!(local(&holder, concurrent).is_err(), "{holder:?}");
    }
}

/// A dead local keeps a type whose references only the sequential model follows
/// in that model alone. A local that is used keeps it in each, so that the
/// other models refuse the body.
#[test]
fn a_dead_local_has_a_type_that_its_mode_admits() {
    let (v2, tb, concurrent) =
        (AliasingMode::NoAliasingV2, AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2);
    let holder = shared(option(shared(u8_ty())));
    let ty = |idx, used, mode: AliasingMode, ty: &Ty| {
        let _scope = mode.enter();
        dead_local_ty(idx, 1, used, Ok(ty.clone())).unwrap()
    };
    assert_eq!(ty(2, false, v2, &holder), holder);
    for mode in [tb, concurrent] {
        assert_eq!(ty(2, false, mode, &holder), Ty::Unit);
        assert_eq!(ty(2, true, mode, &holder), holder);
        assert_eq!(ty(1, false, mode, &holder), holder);
        let flat = shared(shared(u8_ty()));
        assert_eq!(ty(2, false, mode, &flat), flat);
    }
}

/// Only the sequential model has the size of a value whose stored references it
/// alone follows (`Trusted.MirSemantics.sizeOnlySequentialV2`).
#[test]
fn each_mode_has_the_sizes_of_the_values_that_it_follows() {
    let cell = |inner| Ty::UnsafeCell { inner: Box::new(inner) };
    let body = |op, dst: Ty, mode| {
        let call = Terminator::CoreCall {
            op,
            args: vec![],
            dst: Place { local: 0, projection: vec![] },
            target: Some(1),
            unwind: UnwindAction::Continue,
        };
        let block = |terminator| Block { statements: vec![], terminator, cleanup: false };
        Body::try_new_with_mode(
            0,
            false,
            vec![dst],
            vec![block(call), block(Terminator::Ret)],
            "rust-path-v1::size".into(),
            BTreeSet::new(),
            AbiKind::Rust,
            mode,
        )
    };
    for (ty, everywhere) in [
        (shared(u8_ty()), true),
        (option(shared(u8_ty())), false),
        (cell(option(shared(u8_ty()))), false),
        (cursor(), false),
        (shared(cursor()), false),
    ] {
        for mode in
            [AliasingMode::NoAliasingV2, AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2]
        {
            let size = body(CoreCallOp::MemSizeOf { ty: ty.clone() }, usize_ty(), mode);
            let admitted = everywhere || mode == AliasingMode::NoAliasingV2;
            assert_eq!(size.is_ok(), admitted, "{mode:?} {ty:?}: {size:?}");
        }
    }
    let zeroed = |mode| {
        let ty = option(shared(u8_ty()));
        body(CoreCallOp::MemZeroed { ty: ty.clone() }, ty, mode)
    };
    zeroed(AliasingMode::NoAliasingV2).unwrap();
    zeroed(AliasingMode::ConcurrentV2).unwrap_err();
}
