// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A raw pointer in a concurrent program keeps the reach of the pointer that it
//! is made from (`Trusted.MirSemantics.rawPtrsKeepExtentV2`).

use std::collections::BTreeSet;

use super::*;

fn raw(pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(pointee) }
}

fn slice(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}

/// Validates `fn(src, usize) -> dst`, which makes its result with
/// `statements` and `terminator`.
fn body(
    mode: AliasingMode,
    src: Ty,
    dst: Ty,
    statements: Vec<Statement>,
    terminator: Terminator,
) -> Result<Body, String> {
    let end = Block { statements: vec![], terminator: Terminator::Ret, cleanup: false };
    Body::try_new_with_mode(
        2,
        false,
        vec![dst, src, usize_ty()],
        vec![Block { statements, terminator, cleanup: false }, end],
        "rust-path-v1::concurrent_pointers".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        mode,
    )
}

fn assign(mode: AliasingMode, src: Ty, dst: Ty, value: Rvalue) -> Result<Body, String> {
    let statements = vec![Statement::Assign { local: 0, value }];
    body(mode, src, dst, statements, Terminator::Goto { block: 1 })
}

fn call(
    mode: AliasingMode,
    src: Ty,
    dst: Ty,
    op: CoreCallOp,
    args: Vec<Operand>,
) -> Result<Body, String> {
    let (dst_place, unwind) = (place(0, vec![]), UnwindAction::Continue);
    let terminator = Terminator::CoreCall { op, args, dst: dst_place, target: Some(1), unwind };
    body(mode, src, dst, vec![], terminator)
}

/// `<*mut T>::cast` as a call, and `mem::transmute` as an assignment.
fn convert(mode: AliasingMode, src: &Ty, dst: &Ty) -> [Result<Body, String>; 2] {
    let operand = Operand::Copy { local: 1 };
    let cast = CoreCallOp::PtrCast { mutability: Mutability::Mut };
    let transmute =
        Rvalue::Cast { cast_kind: CastKind::Transmute, operand: operand.clone(), ty: dst.clone() };
    [
        call(mode, src.clone(), dst.clone(), cast, vec![operand]),
        assign(mode, src.clone(), dst.clone(), transmute),
    ]
}

#[test]
fn a_concurrent_pointer_cast_keeps_its_extent() {
    let (sequential, concurrent) = (AliasingMode::NoAliasingV2, AliasingMode::ConcurrentV2);
    let (word, pair) = (raw(u32_ty()), raw(Ty::Array { elem: Box::new(u32_ty()), len: 2 }));
    for result in convert(sequential, &word, &pair) {
        result.expect("a sequential program may cast to a wider pointee");
    }
    for result in convert(concurrent, &word, &pair) {
        let err = result.unwrap_err();
        assert!(err.contains("cannot widen pointee size"), "{err}");
    }
    let signed = raw(Ty::Int(IntTy { width: IntWidth::I32, signed: true }));
    let bytes = raw(slice(u8_ty()));
    for (src, dst) in [(&pair, &word), (&word, &signed), (&word, &word), (&bytes, &bytes)] {
        for result in convert(concurrent, src, dst) {
            result.unwrap_or_else(|err| panic!("{src:?} to {dst:?}: {err}"));
        }
    }
}

/// `tuple.0 = p as *mut [u32; 2]` is a cast, too.
#[test]
fn a_concurrent_pointer_cast_to_a_field_keeps_its_extent() {
    let (word, pair) = (raw(u32_ty()), raw(Ty::Array { elem: Box::new(u32_ty()), len: 2 }));
    let cast = |cast_kind, dst: &Ty| {
        let field = PlaceElem::Field { index: 0, ty: dst.clone() };
        let value =
            Rvalue::Cast { cast_kind, operand: Operand::Copy { local: 1 }, ty: dst.clone() };
        body(
            AliasingMode::ConcurrentV2,
            word.clone(),
            Ty::Tuple { fields: vec![dst.clone(), usize_ty()] },
            vec![Statement::AssignPlace { place: place(0, vec![field]), value }],
            Terminator::Goto { block: 1 },
        )
    };
    for kind in [CastKind::PtrToPtr, CastKind::Transmute] {
        cast(kind, &word).expect("the pointee stays the same");
        let err = cast(kind, &pair).unwrap_err();
        assert!(err.contains("cannot widen pointee size"), "{err}");
    }
}

/// The length of a slice is not known here, so nothing says how far a pointer
/// to its first element reaches.
#[test]
fn a_concurrent_pointer_cast_needs_sized_pointees() {
    let cast = |mode| {
        let op = CoreCallOp::PtrCast { mutability: Mutability::Mut };
        let args = vec![Operand::Copy { local: 1 }];
        call(mode, raw(slice(u8_ty())), raw(u8_ty()), op, args)
    };
    cast(AliasingMode::NoAliasingV2).expect("a sequential program may drop the length");
    let err = cast(AliasingMode::ConcurrentV2).unwrap_err();
    assert!(err.contains("PtrCast requires sized pointees"), "{err}");
}

#[test]
fn a_concurrent_program_makes_no_raw_slice_from_parts() {
    let from_parts = |mode| {
        let op = CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Mut, elem: u8_ty() };
        let args = vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }];
        call(mode, raw(u8_ty()), raw(slice(u8_ty())), op, args)
    };
    let aggregate = |mode| {
        let value = Rvalue::AggregateRawPtr {
            pointee_ty: slice(u8_ty()),
            mutability: Mutability::Mut,
            data_ptr: Operand::Copy { local: 1 },
            meta: Operand::Copy { local: 2 },
        };
        assign(mode, raw(u8_ty()), raw(slice(u8_ty())), value)
    };
    from_parts(AliasingMode::NoAliasingV2).expect("a sequential program may make a raw slice");
    aggregate(AliasingMode::NoAliasingV2).expect("a sequential program may make a raw slice");
    let err = from_parts(AliasingMode::ConcurrentV2).unwrap_err();
    assert!(err.contains("prohibit CoreCallOp::PtrSliceFromRawParts"), "{err}");
    let err = aggregate(AliasingMode::ConcurrentV2).unwrap_err();
    assert!(err.contains("prohibit AggregateRawPtr"), "{err}");
}

/// The slice may be empty, with other memory behind it.
#[test]
fn a_concurrent_program_takes_no_pointer_from_a_slice() {
    for (mutability, op, name) in [
        (Mutability::Shared, CoreCallOp::SliceAsPtr { elem: u8_ty() }, "SliceAsPtr"),
        (Mutability::Mut, CoreCallOp::SliceAsMutPtr { elem: u8_ty() }, "SliceAsMutPtr"),
    ] {
        let src = Ty::Ref { mutability, pointee: Box::new(slice(u8_ty())) };
        let dst = Ty::RawPtr { mutability, pointee: Box::new(u8_ty()) };
        let args = vec![Operand::Move { local: 1 }];
        let err = call(AliasingMode::ConcurrentV2, src, dst, op, args).unwrap_err();
        assert_eq!(err, format!("concurrent raw pointers prohibit CoreCallOp::{name}"));
    }
}
