// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests of [`super::super::ref_sources`].
//! No source is quoted here. The module under test quotes what it models.

use std::collections::BTreeSet;

use super::{
    super::{BTreeSetOp, SliceOp, StructuralOp, VecOp, ref_sources::RefSource},
    *,
};

/// A reference or a buffer needs a source if some body of the program runs a
/// library body. `slice::from_raw_parts` is none, because it makes a reference
/// from a raw pointer, here from a constant one, and neither is a `transmute`
/// or a call through a function pointer.
#[test]
fn a_reference_without_a_source_goes_to_no_library_body() {
    let slice = Ty::Slice { elem: Box::new(u8_ty()) };
    let data = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    let shared = |pointee| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) };
    let bytes = shared(slice);
    let block = |terminator| Block { statements: vec![], terminator, cleanup: false };
    let byte = ConstLit::RodataRef {
        bytes: vec![RodataByte::Init { byte: 1 }],
        align_log2: 0,
        offset_bytes: 0,
        slice_len: None,
    };
    let constant = |ty, lit| Operand::Constant { ty, lit };
    let call = |op, args| Terminator::CoreCall {
        op,
        args,
        dst: Place { local: 0, projection: vec![] },
        target: Some(1),
        unwind: UnwindAction::Unreachable,
    };
    let body = |name: &str, result, call| {
        let blocks = vec![block(call), block(Terminator::Ret)];
        Body::try_new(0, false, vec![result], blocks, name.into()).unwrap()
    };
    let make = CoreCallOp::SliceFromRawParts { elem: u8_ty() };
    let len = constant(usize_ty(), ConstLit::Scalar { bits: 1 });
    let make = call(make, vec![constant(data, byte), len]);
    let size = call(CoreCallOp::MemSizeOf { ty: u8_ty() }, vec![]);
    let make = body("make", bytes, make);
    let size = body("size", usize_ty(), size);
    let transmute = |from: Ty, to: Ty| {
        let value = Rvalue::Cast {
            cast_kind: CastKind::Transmute,
            operand: Operand::Copy { local: 1 },
            ty: to.clone(),
        };
        let statements = vec![Statement::Assign { local: 0, value }];
        let blocks = vec![Block { statements, terminator: Terminator::Ret, cleanup: false }];
        Body::try_new(1, false, vec![to, from], blocks, "make".into()).unwrap()
    };
    let longer = transmute(shared(u8_ty()), shared(u8_ty()));
    let call_pointer = |arg: Ty, result: Ty| {
        let call = Terminator::CallIndirect {
            abi: AbiKind::Rust,
            func: Operand::Copy { local: 1 },
            args: vec![Operand::Move { local: 2 }],
            dst: 0,
            target: Some(1),
            unwind: UnwindAction::Unreachable,
        };
        let blocks = vec![block(call), block(Terminator::Ret)];
        let tys = vec![result, Ty::FnPtr { id: 7 }, arg];
        Body::try_new(2, false, tys, blocks, "make".into()).unwrap()
    };
    let slot = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(shared(u8_ty())) };
    let returned = call_pointer(shared(u8_ty()), shared(u8_ty()));
    let stored = call_pointer(slot, u8_ty());
    let looked_at = call_pointer(shared(shared(u8_ty())), u8_ty());
    let read = call_pointer(shared(u8_ty()), Ty::Vec { elem: Box::new(u8_ty()) });
    let number = transmute(u8_ty(), Ty::Int(IntTy { width: IntWidth::I8, signed: true }));
    let check = |make: &Body, runs: [bool; 2], from: usize| {
        let mut bodies = vec![make.clone(), size.clone()];
        for (body, runs) in bodies.iter_mut().zip(runs) {
            body.runs_library_body = runs;
        }
        let scope = Scope::Crate { excluded_traits: BTreeSet::new() };
        Program::try_new(scope, bodies.split_off(from)).map(drop)
    };
    for (make, source) in [
        (&make, "core call SliceFromRawParts"),
        (&longer, "of a `transmute`"),
        (&returned, "of a call through a function pointer"),
        (&stored, "the argument"),
    ] {
        assert_eq!(check(make, [false, false], 0), Ok(()));
        assert_eq!(check(make, [false, true], 1), Ok(()));
        for runs in [[true, false], [false, true]] {
            let err = check(make, runs, 0).unwrap_err();
            assert!(err.contains(source), "{err}");
            assert!(err.contains("in `make` holds a reference or a buffer"), "{err}");
        }
    }
    for make in [&number, &read, &looked_at] {
        assert_eq!(check(make, [true, true], 0), Ok(()));
    }
}

/// Where the references and buffers come from in the result of every operation
/// of a family. One without an answer returns no reference and no buffer.
#[test]
fn each_operation_of_a_family_names_its_source() {
    let (mutability, copies, zeroes) = (Mutability::Mut, true, true);
    let ty = Ty::Vec { elem: Box::new(u8_ty()) };
    for (op, source) in [
        (VecOp::IsEmpty, None),
        (VecOp::Clear, None),
        (VecOp::Truncate, None),
        (VecOp::Pop, Some(RefSource::Moved)),
        (VecOp::Insert, None),
        (VecOp::PushDrop, None),
        (VecOp::Remove, Some(RefSource::Moved)),
        (VecOp::SwapRemove, Some(RefSource::Moved)),
        (VecOp::ExtendVec, None),
        (VecOp::IndexRange { mutability }, Some(RefSource::Reborrowed)),
        (VecOp::FromElem { elem: ty.clone(), copies, zeroes }, Some(RefSource::New)),
        (VecOp::FromSlice { elem: ty.clone(), copies }, Some(RefSource::New)),
        (VecOp::MemTake { ty: ty.clone() }, Some(RefSource::Moved)),
    ] {
        assert_eq!(CoreCallOp::Vec { op: op.clone() }.ref_source(), source, "{op:?}");
    }
    for op in [
        SliceOp::Swap { elem: ty.clone() },
        SliceOp::Reverse { elem: ty.clone() },
        SliceOp::BinarySearch(IntTy { width: IntWidth::I8, signed: false }),
    ] {
        assert_eq!(CoreCallOp::Slice { op: op.clone() }.ref_source(), None, "{op:?}");
    }
    for (op, source) in [
        (BTreeSetOp::New { elem: u8_ty() }, Some(RefSource::New)),
        (BTreeSetOp::Len { elem: u8_ty() }, None),
        (BTreeSetOp::Contains { elem: u8_ty() }, None),
        (BTreeSetOp::Insert { elem: u8_ty() }, None),
    ] {
        assert_eq!(CoreCallOp::BtreeSet { op: op.clone() }.ref_source(), source, "{op:?}");
    }
    for (op, source) in [
        (StructuralOp::Clone { ty: ty.clone(), copies }, Some(RefSource::New)),
        (StructuralOp::Eq { ty: ty.clone(), is_ne: false }, None),
        (StructuralOp::Cmp { ty }, None),
    ] {
        assert_eq!(CoreCallOp::Structural { op: op.clone() }.ref_source(), source, "{op:?}");
    }
}

/// Where the references come from in the results of some operations of each
/// kind, and that those which copy an owner or make a reference from a raw
/// pointer are not listed.
#[test]
fn each_source_of_references_is_known() {
    let (shared, elem) = (Mutability::Shared, u8_ty());
    let boxed = Ty::Box { pointee: Box::new(u8_ty()) };
    for (op, source) in [
        (CoreCallOp::OptionTake { inner: boxed.clone() }, Some(RefSource::Moved)),
        (CoreCallOp::SliceSplitAt { mutability: shared, elem }, Some(RefSource::Reborrowed)),
        (CoreCallOp::RangeFullBound, Some(RefSource::EmptyVariant)),
        (CoreCallOp::RangeKeyBound { end: true }, Some(RefSource::Reborrowed)),
        (CoreCallOp::BorrowKey, Some(RefSource::Reborrowed)),
        (CoreCallOp::CowClone, Some(RefSource::Copied)),
        (CoreCallOp::BoxNew { pointee: u8_ty() }, Some(RefSource::New)),
        (CoreCallOp::MemZeroed { ty: u8_ty() }, Some(RefSource::Zero)),
        (CoreCallOp::PtrRead { mutability: shared, ty: boxed.clone() }, None),
        (CoreCallOp::PtrReadUnaligned { mutability: shared, ty: boxed.clone() }, None),
        (CoreCallOp::MaybeUninitAssumeInitRead { ty: boxed }, None),
        (CoreCallOp::ArcCloneBytes, None),
        (CoreCallOp::SliceFromRawParts { elem: u8_ty() }, None),
        (CoreCallOp::SliceFromRawPartsMut { elem: u8_ty() }, None),
        (CoreCallOp::SliceLen, None),
    ] {
        assert_eq!(op.ref_source(), source, "{op:?}");
    }
}
