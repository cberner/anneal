// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A raw pointer in a concurrent program keeps the reach of the pointer that it
//! is made from (`Trusted.MirSemantics.rawPtrsKeepExtentV2`), and no operation
//! shows an address as data (`Trusted.MirSemantics.bodyHidesAddressesV2`).

use std::collections::BTreeSet;

use super::super::addresses;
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

#[test]
fn a_concurrent_program_casts_no_pointer_to_an_integer() {
    let address = |mode| {
        let value = Rvalue::Cast {
            cast_kind: CastKind::PtrToInt,
            operand: Operand::Copy { local: 1 },
            ty: usize_ty(),
        };
        assign(mode, raw(u8_ty()), usize_ty(), value)
    };
    address(AliasingMode::NoAliasingV2).expect("a sequential program may take an address");
    let err = address(AliasingMode::ConcurrentV2).unwrap_err();
    assert!(err.contains("prohibit PtrToInt casts"), "{err}");
}

/// A pointer to a pointer, with which a body could store the bytes of an
/// address.
fn stored(pointee: Ty) -> Ty {
    raw(Ty::Atomic { inner: Box::new(raw(pointee)) })
}

#[test]
fn a_concurrent_pointer_cast_shows_no_address() {
    let mode = AliasingMode::ConcurrentV2;
    let cast = |src: &Ty, dst: &Ty| {
        let operand = Operand::Copy { local: 1 };
        let value = Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand, ty: dst.clone() };
        let [call, transmute] = convert(mode, src, dst);
        [
            ("PtrToPtr", assign(mode, src.clone(), dst.clone(), value)),
            ("PtrCast", call),
            ("Transmute", transmute),
        ]
    };
    let word = raw(usize_ty());
    for (src, dst) in [
        (&word, &stored(u8_ty())),
        (&stored(u8_ty()), &word),
        (&stored(u8_ty()), &stored(u32_ty())),
    ] {
        for (kind, result) in cast(src, dst) {
            let err = result.unwrap_err();
            assert!(err.contains(&format!("concurrent {kind} cannot change the pointee")), "{err}");
        }
    }
    let signed = raw(Ty::Int(IntTy { width: IntWidth::Isize, signed: true }));
    for (src, dst) in [(&word, &signed), (&stored(u8_ty()), &stored(u8_ty()))] {
        for (kind, result) in cast(src, dst) {
            result.unwrap_or_else(|err| panic!("{kind} from {src:?} to {dst:?}: {err}"));
        }
    }
}

/// An enum of two words with two variants, whose tag is in the first word.
fn enum_ty(variants: [Ty; 2]) -> Ty {
    let discr = IntTy { width: IntWidth::Isize, signed: true };
    let tag = IntTy { width: IntWidth::I64, signed: false };
    let ty = AdtEnumTy::try_new(
        20,
        true,
        16,
        3,
        discr,
        vec![0, 1],
        0,
        tag,
        (0, 1),
        AdtTagEncoding::Direct,
        variants.into(),
    );
    Ty::AdtEnum(Box::new(ty.unwrap()))
}

/// A variant of [`enum_ty`] with one field.
fn variant(field: Ty) -> Ty {
    raw_struct(21, 16, vec![8], vec![field])
}

/// A union of one word, built directly, because `UnionTy::try_new` would refuse
/// a function pointer.
fn union_ty(fields: Vec<Ty>) -> Ty {
    let field_offsets = vec![0; fields.len()];
    let layout = StructLayout { id: 22, size: 8, align_log2: 3, field_offsets };
    Ty::Union(UnionTy { layout, fields, synthetic: None, instance_def: None })
}

/// A new type needs an entry in one of the two lists.
#[test]
fn types_that_hold_an_address() {
    let (byte, call) = (u8_ty, || Box::new(Ty::FnPtr { id: 1 }));
    let shared = |pointee| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) };
    for ty in [
        shared(byte()),
        raw(byte()),
        *call(),
        Ty::Vec { elem: Box::new(byte()) },
        Ty::Box { pointee: Box::new(byte()) },
        Ty::RecSelf { id: 7 },
        Ty::DynTrait { trait_id: 1 },
        Ty::DynMetadata { trait_id: 1 },
        Ty::FmtFormatter,
        Ty::OpaqueBoxedError,
        Ty::OpaquePanicLocation,
        Ty::opaque_handle(1, 8, 3).unwrap(),
        // A closure that borrows a byte.
        raw_struct(1, 8, vec![0], vec![shared(byte())]),
        raw_struct(2, 16, vec![0, 8], vec![usize_ty(), *call()]),
        rec_node(vec![0, 8]),
        enum_ty([variant(usize_ty()), variant(*call())]),
        Ty::Tuple { fields: vec![usize_ty(), *call()] },
        union_ty(vec![usize_ty(), *call()]),
        Ty::Slice { elem: call() },
        Ty::Array { elem: call(), len: 0 },
        Ty::RangeTo { elem: call() },
        Ty::RangeFrom { elem: call() },
        Ty::Range { elem: call() },
        Ty::Option { elem: call() },
        Ty::UnsafeCell { inner: call() },
        Ty::Atomic { inner: Box::new(raw(byte())) },
    ] {
        assert!(!addresses::holds_no_address(&ty), "{ty:?}");
    }
    let word = || Box::new(usize_ty());
    for ty in [
        Ty::Bool,
        Ty::Char,
        Ty::Ordering,
        // Also `PhantomData`, whatever its parameter is.
        Ty::Unit,
        Ty::Never,
        usize_ty(),
        Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false }),
        Ty::Str,
        Ty::NonZero(IntTy { width: IntWidth::I8, signed: false }),
        Ty::Float { width: FloatWidth::F64 },
        Ty::Simd { elem: SimdElemTy::Float { width: FloatWidth::F64 }, lanes: 2, align_log2: 4 },
        Ty::FnDef { id: 1 },
        // A closure that captures nothing.
        raw_struct(3, 0, vec![], vec![]),
        pair_ty(),
        enum_ty([variant(usize_ty()), variant(byte())]),
        Ty::Tuple { fields: vec![usize_ty(), byte()] },
        union_ty(vec![usize_ty(), byte()]),
        Ty::Slice { elem: word() },
        Ty::Array { elem: word(), len: 2 },
        Ty::RangeTo { elem: word() },
        Ty::RangeFrom { elem: word() },
        Ty::Range { elem: word() },
        Ty::Option { elem: word() },
        Ty::UnsafeCell { inner: word() },
        Ty::Atomic { inner: word() },
    ] {
        assert!(addresses::holds_no_address(&ty), "{ty:?}");
    }
}

/// `enum Slot { Word(UnsafeCell<usize>), Call(fn()) }` could show its function
/// pointer through the cell.
#[test]
fn a_concurrent_enum_with_a_cell_holds_no_address() {
    let check = |mode, first: Ty, second: Ty| {
        let ty = raw(enum_ty([variant(first), variant(second)]));
        body(mode, ty, Ty::Unit, vec![], Terminator::Goto { block: 1 })
    };
    let (word, call) = (usize_ty(), Ty::FnPtr { id: 1 });
    let cell = Ty::UnsafeCell { inner: Box::new(usize_ty()) };
    let err = check(AliasingMode::ConcurrentV2, cell.clone(), call.clone()).unwrap_err();
    assert!(err.contains("has an enum with both a cell and an address"), "{err}");
    for (first, second) in [(cell, word.clone()), (word, call)] {
        check(AliasingMode::ConcurrentV2, first, second).unwrap();
    }
}

/// A raw pointer to the integer in one variant could show the function pointer
/// that the body writes into the other one. rustc makes no such borrow.
#[test]
fn a_concurrent_program_borrows_no_field_of_a_variant_as_raw() {
    let enum_of = || enum_ty([variant(usize_ty()), variant(Ty::FnPtr { id: 1 })]);
    let borrow = |mode, src: Ty, dst: Ty, projection| {
        let value = Rvalue::AddressOf { mutability: Mutability::Mut, place: place(1, projection) };
        assign(mode, src, raw(dst), value)
    };
    let mode = AliasingMode::ConcurrentV2;
    let field = |index, ty| PlaceElem::Field { index, ty };
    let payload = [PlaceElem::Downcast { variant_idx: 0 }, field(0, usize_ty())];
    let nested = [field(0, enum_of()), payload[0].clone(), payload[1].clone()];
    for (src, place) in [(enum_of(), payload.to_vec()), (variant(enum_of()), nested.to_vec())] {
        let err = borrow(mode, src, usize_ty(), place).unwrap_err();
        assert!(err.contains("prohibit AddressOf of a field in a variant"), "{err}");
    }
    borrow(mode, enum_of(), enum_of(), vec![]).unwrap();
    borrow(mode, variant(usize_ty()), usize_ty(), vec![field(0, usize_ty())]).unwrap();
}
