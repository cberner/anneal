// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Addresses in concurrent programs. The model knows only one address of each
//! allocation and of each function, so no operation of a concurrent body may
//! show one as data (`Trusted.MirSemantics.bodyHidesAddressesV2`).

use super::{CastKind, CoreCallOp, Operand, PlaceElem, Rvalue, Statement, Terminator, Ty};

/// Whether no byte of a value of type `ty` belongs to an address
/// (`Trusted.MirSemantics.tyHoldsNoAddressV2`). Each type has its name here, so
/// a new one needs a decision.
pub(super) fn holds_no_address(ty: &Ty) -> bool {
    match ty {
        Ty::Bool
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Never
        | Ty::Int(_)
        | Ty::Enum(_)
        | Ty::OverflowPair(_)
        | Ty::Str
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::Simd { .. }
        | Ty::FnDef { .. } => true,
        Ty::Slice { elem }
        | Ty::Array { elem, .. }
        | Ty::RangeTo { elem }
        | Ty::RangeFrom { elem }
        | Ty::Range { elem }
        | Ty::Option { elem }
        | Ty::RecAdt { defn: elem, .. }
        | Ty::UnsafeCell { inner: elem }
        | Ty::Atomic { inner: elem } => holds_no_address(elem),
        Ty::Tuple { fields } => fields.iter().all(holds_no_address),
        Ty::Struct(sty) => sty.fields().iter().all(holds_no_address),
        Ty::Union(uty) => uty.fields().iter().all(holds_no_address),
        Ty::AdtEnum(aty) => aty.variants().iter().all(holds_no_address),
        Ty::Ref { .. }
        | Ty::RawPtr { .. }
        | Ty::FnPtr { .. }
        | Ty::Vec { .. }
        | Ty::Box { .. }
        | Ty::RecSelf { .. }
        | Ty::DynTrait { .. }
        | Ty::DynMetadata { .. }
        | Ty::FmtFormatter
        | Ty::OpaqueBoxedError
        | Ty::OpaquePanicLocation
        | Ty::OpaqueHandle(_) => false,
    }
}

/// Checks `Trusted.MirSemantics.tyEnumsHideAddressV2` for the locals of a body:
/// no enum in their types, also behind a pointer, holds both an address and a
/// cell or an atomic. Its variants share their bytes, so a pointer to an
/// integer in one variant could show a function pointer in another one.
pub(super) fn check_local_types(local_tys: &[Ty]) -> Result<(), String> {
    for (local, ty) in local_tys.iter().enumerate() {
        let mut hidden = true;
        ty.for_each_nested(&mut |part| {
            hidden &= !matches!(part, Ty::AdtEnum(_))
                || holds_no_address(part)
                || !part.contains_unsafe_cell_or_atomic();
        });
        if !hidden {
            return Err(format!(
                "concurrent local _{local} has an enum with both a cell and an address, whose \
                 bytes could show the address as an integer"
            ));
        }
    }
    Ok(())
}

/// Checks `Trusted.MirSemantics.rawPtrCastHidesAddressV2`: a raw pointer of
/// type `src` becomes one of type `dst`, and the pointee stays the same type,
/// or neither pointee holds an address.
fn check_cast(what: &str, src: Option<Ty>, dst: Option<Ty>) -> Result<(), String> {
    let (Some(Ty::RawPtr { pointee: src, .. }), Some(Ty::RawPtr { pointee: dst, .. })) = (src, dst)
    else {
        return Err(format!("concurrent {what} requires raw pointers"));
    };
    if src == dst || holds_no_address(&src) && holds_no_address(&dst) {
        return Ok(());
    }
    Err(format!(
        "concurrent {what} cannot change the pointee from or to a type that holds an address, \
         because the address could be read as an integer"
    ))
}

/// Checks `Trusted.MirSemantics.rvalueHidesAddressV2` for the value that `stmt`
/// assigns. `operand_ty` gives the type of an operand.
pub(super) fn check_statement(
    stmt: &Statement,
    operand_ty: &impl Fn(&Operand) -> Option<Ty>,
) -> Result<(), String> {
    let value = match stmt {
        Statement::Assign { value, .. } | Statement::AssignPlace { value, .. } => value,
        // These assign no value.
        Statement::StorageLive { .. }
        | Statement::StorageDead { .. }
        | Statement::PlaceMention { .. }
        | Statement::PlaceMentionPlace { .. }
        | Statement::IntrinsicAssume { .. }
        | Statement::IntrinsicCopyNonoverlapping { .. }
        | Statement::SetDiscriminant { .. }
        | Statement::Nop => return Ok(()),
    };
    match value {
        Rvalue::Cast { cast_kind: CastKind::PtrToInt, .. } => {
            Err("concurrent raw pointers prohibit PtrToInt casts, because the model knows only \
                 one address of each allocation"
                .into())
        }
        Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand, ty } => {
            check_cast("PtrToPtr", operand_ty(operand), Some(ty.clone()))
        }
        Rvalue::Cast { cast_kind: CastKind::Transmute, operand, ty: ty @ Ty::RawPtr { .. } } => {
            check_cast("Transmute", operand_ty(operand), Some(ty.clone()))
        }
        // Another variant can put an address into the same bytes later.
        Rvalue::AddressOf { place, .. }
            if place.projection.iter().any(|elem| matches!(elem, PlaceElem::Downcast { .. })) =>
        {
            Err("concurrent raw pointers prohibit AddressOf of a field in a variant, because it \
                 could show an address in another variant as an integer"
                .into())
        }
        // The other kinds show no address. Each has its name here, so a new one
        // needs a decision.
        Rvalue::Cast {
            cast_kind:
                CastKind::IntToInt
                | CastKind::IntToPtr
                | CastKind::Unsize
                | CastKind::BoxAsRawPtr
                | CastKind::BoxAsRef
                | CastKind::Transmute
                | CastKind::UnsafeFnPointer,
            ..
        }
        | Rvalue::Use { .. }
        | Rvalue::UseRetag { .. }
        | Rvalue::Binary { .. }
        | Rvalue::Unary { .. }
        | Rvalue::Discriminant { .. }
        | Rvalue::Ref { .. }
        | Rvalue::AddressOf { .. }
        | Rvalue::FakeAddressOf { .. }
        | Rvalue::AggregateTuple { .. }
        | Rvalue::AggregateArray { .. }
        | Rvalue::AggregateStruct { .. }
        | Rvalue::AggregateUnion { .. }
        | Rvalue::AggregateRawPtr { .. }
        | Rvalue::Repeat { .. }
        | Rvalue::AggregateRangeTo { .. }
        | Rvalue::AggregateRangeFrom { .. }
        | Rvalue::AggregateRange { .. }
        | Rvalue::AggregateOption { .. }
        | Rvalue::AggregateOrdering { .. }
        | Rvalue::AggregateAdtEnum { .. }
        | Rvalue::ReifyFnPtr { .. } => Ok(()),
    }
}

/// Checks a call of `<*mut T>::cast` in the same way.
pub(super) fn check_terminator(
    terminator: &Terminator,
    operand_ty: &impl Fn(&Operand) -> Option<Ty>,
) -> Result<(), String> {
    match terminator {
        Terminator::CoreCall { op: CoreCallOp::PtrCast { .. }, args, dst, .. } => {
            let dst = operand_ty(&Operand::CopyPlace { place: dst.clone() });
            check_cast("PtrCast", args.first().and_then(operand_ty), dst)
        }
        // No other core call needs a rule (`bodyHidesAddressesV2`).
        Terminator::CoreCall { .. }
        | Terminator::Goto { .. }
        | Terminator::SwitchInt { .. }
        | Terminator::Assert { .. }
        | Terminator::Call { .. }
        | Terminator::SysrootCall { .. }
        | Terminator::CallNe { .. }
        | Terminator::CallVia { .. }
        | Terminator::VtableCall { .. }
        | Terminator::CallIndirect { .. }
        | Terminator::OsSync { .. }
        | Terminator::Drop { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => Ok(()),
    }
}
