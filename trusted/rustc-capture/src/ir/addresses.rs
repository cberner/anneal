// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The model knows only one address of each allocation and of each function, so
//! no claim may depend on one. A body may cast a pointer to an integer only to
//! cast the integer back to a pointer
//! (`Trusted.MirSemantics.bodyConfinesAddressesV2`). No operation of a
//! concurrent body may show an address as data at all
//! (`Trusted.MirSemantics.bodyHidesAddressesV2`).

use super::body::{
    operand_mentions_local_v2, place_mentions_local_v2, rvalue_mentions_local_v2,
    terminator_mentions_local_v2,
};
use super::{
    Body, CastKind, ConstLit, CoreCallOp, IntTy, IntWidth, Operand, Place, PlaceElem, Rvalue,
    Statement, Terminator, Ty,
};

/// The address that the model gives the first allocation
/// (`Trusted.MirSemantics.allocBaseAddr`). No allocation has a smaller one.
const FIRST_ADDRESS: u128 = 1 << 32;

/// The place and the value of an assignment. The place is a local with a
/// projection, which is empty for the whole local.
fn assignment(stmt: &Statement) -> Option<(u32, &[PlaceElem], &Rvalue)> {
    match stmt {
        Statement::Assign { local, value } => Some((*local, &[], value)),
        Statement::AssignPlace { place, value } => Some((place.local, &place.projection, value)),
        Statement::StorageLive { .. }
        | Statement::StorageDead { .. }
        | Statement::PlaceMention { .. }
        | Statement::PlaceMentionPlace { .. }
        | Statement::IntrinsicAssume { .. }
        | Statement::IntrinsicCopyNonoverlapping { .. }
        | Statement::SetDiscriminant { .. }
        | Statement::Nop => None,
    }
}

/// Whether `body` casts a pointer to an integer
/// (`Trusted.MirSemantics.bodyMakesAddressV2`).
fn makes_address(body: &Body) -> bool {
    body.blocks.iter().flat_map(|block| &block.statements).any(|stmt| {
        matches!(
            assignment(stmt),
            Some((_, _, Rvalue::Cast { cast_kind: CastKind::PtrToInt, .. }))
        )
    })
}

/// The locals of `body` that get an address
/// (`Trusted.MirSemantics.addressLocalsV2`).
fn address_locals(body: &Body) -> Vec<u32> {
    let mut known = Vec::new();
    for (local, _, value) in
        body.blocks.iter().flat_map(|block| &block.statements).filter_map(assignment)
    {
        let gets = match value {
            Rvalue::Cast { cast_kind: CastKind::PtrToInt, .. } => true,
            Rvalue::Use { operand, .. } => {
                known.iter().any(|&l| operand_mentions_local_v2(operand, l))
            }
            _ => false,
        };
        if gets && !known.contains(&local) {
            known.push(local);
        }
    }
    known
}

/// Whether `op` is the value of one of the locals `addrs`
/// (`Trusted.MirSemantics.isAddressOperandV2`).
fn is_address(addrs: &[u32], op: &Operand) -> bool {
    match op {
        Operand::Copy { local } | Operand::Move { local } => addrs.contains(local),
        Operand::CopyPlace { place } | Operand::MovePlace { place } => {
            place.projection.is_empty() && addrs.contains(&place.local)
        }
        Operand::Constant { .. } => false,
    }
}

/// Whether `stmt` only passes on what is in the locals `addrs`
/// (`Trusted.MirSemantics.stmtConfinesAddressesV2`).
fn confines_addresses(addrs: &[u32], stmt: &Statement) -> bool {
    let operand = |op: &Operand| !addrs.iter().any(|&l| operand_mentions_local_v2(op, l));
    let place = |place: &Place| !addrs.iter().any(|&l| place_mentions_local_v2(place, l));
    match stmt {
        Statement::StorageLive { .. } | Statement::StorageDead { .. } | Statement::Nop => true,
        Statement::Assign { .. } | Statement::AssignPlace { .. } => {
            let Some((local, projection, value)) = assignment(stmt) else { return false };
            let to_address = projection.is_empty() && addrs.contains(&local);
            let to_other = match stmt {
                Statement::AssignPlace { place: dst, .. } => place(dst),
                _ => !addrs.contains(&local),
            };
            match value {
                Rvalue::Cast { cast_kind: CastKind::PtrToInt, operand: op, ty } => {
                    to_address
                        && matches!(
                            ty,
                            Ty::Int(IntTy { width: IntWidth::Isize | IntWidth::I64, .. })
                        )
                        && operand(op)
                }
                Rvalue::Use { operand: op, .. } if is_address(addrs, op) => to_address,
                Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand: op, .. }
                    if is_address(addrs, op) =>
                {
                    to_other
                }
                _ => to_other && !addrs.iter().any(|&l| rvalue_mentions_local_v2(value, l)),
            }
        }
        Statement::PlaceMention { local } => !addrs.contains(local),
        Statement::PlaceMentionPlace { place: at }
        | Statement::SetDiscriminant { place: at, .. } => place(at),
        Statement::IntrinsicAssume { cond } => operand(cond),
        Statement::IntrinsicCopyNonoverlapping { src, dst, count, .. } => {
            operand(src) && operand(dst) && operand(count)
        }
    }
}

/// Whether `body` casts an integer to a pointer that can be the address of an
/// allocation in the model, and is none of the locals `addrs`
/// (`Trusted.MirSemantics.bodyGuessesAddressV2`).
fn guesses_address(addrs: &[u32], body: &Body) -> bool {
    body.blocks.iter().flat_map(|block| &block.statements).any(|stmt| {
        let Some((_, _, Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand, .. })) =
            assignment(stmt)
        else {
            return false;
        };
        match operand {
            Operand::Constant { lit: ConstLit::Scalar { bits }, .. } => *bits >= FIRST_ADDRESS,
            _ => !is_address(addrs, operand),
        }
    })
}

/// Checks `Trusted.MirSemantics.bodyConfinesAddressesV2` for each body of a
/// program.
pub(super) fn check_confined(bodies: &[Body]) -> Result<(), String> {
    let maker = bodies.iter().find(|body| makes_address(body));
    for body in bodies {
        let addrs = address_locals(body);
        let confined = addrs.iter().all(|&local| local as usize > body.arg_count)
            && body.blocks.iter().all(|block| {
                block.statements.iter().all(|stmt| confines_addresses(&addrs, stmt))
                    && !addrs.iter().any(|&l| terminator_mentions_local_v2(&block.terminator, l))
            });
        if !addrs.is_empty() && !confined {
            return Err(format!(
                "`{}` casts a pointer to an integer and uses the integer for more than a cast \
                 back to a pointer in the same body, but the model knows only one address of each \
                 allocation",
                body.identity
            ));
        }
        if let Some(maker) = maker
            && guesses_address(&addrs, body)
        {
            return Err(format!(
                "`{}` casts an integer to a pointer that could be the address of an allocation by \
                 chance, because `{}` casts a pointer to an integer, and the model knows only one \
                 address of each allocation",
                body.identity, maker.identity
            ));
        }
    }
    Ok(())
}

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
