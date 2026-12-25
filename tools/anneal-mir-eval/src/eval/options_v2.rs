// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Queries of `Option` and `Result`, the `?` operator, and `Default` values in
//! Profile v2, matching `Trusted.MirSemantics.CoreContracts`.
//!
//! An `Option` is a `Ty::Option` when the model gives it a layout of its own,
//! and otherwise a `Ty::AdtEnum` with the variants `None` and `Some`.

use alloc::{boxed::Box, vec, vec::Vec};

use super::{
    CoreCallValue, MoveTracker,
    cells_v2::{load_pointee, replace_pointee},
    values_v2::{OpResult, returned, signature_mismatch},
};
use crate::{
    ir::{CoreCallOp, Mutability, Ty},
    memory::{
        MemoryState, TargetEndian, layout_of_ty, ref_or_refs_valid, refs_fault, values_disjoint,
    },
    value::{
        FaultDetail, Val, is_option_payload_supported_v2, is_ref_holder_ty_v2, is_sized_no_ref_v2,
        variant_fields,
    },
};

/// Whether `ty` is a payload enum with the variants of `Option<inner>`.
pub(super) fn is_option_enum(ty: &Ty, inner: &Ty) -> bool {
    matches!(variant_fields(ty).as_deref(), Some([[], [some]]) if some.structural_eq(inner))
}

/// Whether `ty` is a payload enum with the variants of `Result<ok, err>`.
pub(super) fn is_result_enum(ty: &Ty, ok: &Ty, err: &Ty) -> bool {
    matches!(variant_fields(ty).as_deref(), Some([[o], [e]])
        if o.structural_eq(ok) && e.structural_eq(err))
}

/// Whether `ty` is `Option<inner>` in either form.
pub(super) fn is_option(ty: &Ty, inner: &Ty) -> bool {
    match ty {
        Ty::Option { elem } => elem.structural_eq(inner),
        _ => is_option_enum(ty, inner),
    }
}

/// Whether `ty` is `ControlFlow<B, continues>` for a `B` that satisfies
/// `is_residual`.
fn is_control_flow(ty: &Ty, continues: &Ty, is_residual: impl Fn(&Ty) -> bool) -> bool {
    matches!(variant_fields(ty).as_deref(), Some([[c], [b]])
        if c.structural_eq(continues) && is_residual(b))
}

fn enum_val(variant: usize, fields: Vec<Val>) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fields)) }
}

/// Variant index and fields of an `Option` value in either form, or of a
/// `Result` value.
fn variant_of(val: &Val) -> Result<(usize, &[Val]), FaultDetail> {
    match val {
        Val::OptionVal(None) => Ok((0, &[])),
        Val::OptionVal(Some(v)) => Ok((1, core::slice::from_ref(v.as_ref()))),
        Val::AdtVal { variant, payload } => match payload.as_ref() {
            Val::Tuple(fields) => Ok((*variant, fields)),
            _ => Err(FaultDetail::undefined("enum value without its fields")),
        },
        _ => Err(FaultDetail::undefined("value is not an enum")),
    }
}

/// Fail unless the payload that leaves an enum is valid
/// (`tryPayloadValidV2`).
pub(super) fn check_payload(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    ref_or_refs_valid(mem, endian, ty, val)?;
    if values_disjoint(mem, endian, core::slice::from_ref(ty), core::slice::from_ref(val)) {
        Ok(())
    } else {
        let overlap = FaultDetail::undefined("overlapping mutable references in an enum payload");
        Err(refs_fault(core::slice::from_ref(ty), overlap))
    }
}

/// Evaluate one of the operations of this module.
pub(super) fn exec_option_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match op {
        CoreCallOp::OptionIsSome { inner } | CoreCallOp::OptionIsNone { inner } => {
            let [(Ty::Ref { mutability, pointee }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            // `loadOptionRefV2` reads no `Option` that owns something.
            let has_rule = match pointee.as_ref() {
                Ty::Option { .. } => {
                    is_sized_no_ref_v2(inner) && is_option_payload_supported_v2(inner)
                        || is_ref_holder_ty_v2(pointee)
                }
                _ => true,
            };
            if !has_rule || !is_option(pointee, inner) || *dst_ty != Ty::Bool {
                return Err(signature_mismatch());
            }
            let val = load_pointee(mem, endian, *mutability, pointee, ptr)?;
            let is_some = variant_of(&val)?.0 == 1;
            returned(Val::Bool(is_some == matches!(op, CoreCallOp::OptionIsSome { .. })))
        }
        CoreCallOp::ResultIsOk { ok_ty, err_ty } | CoreCallOp::ResultIsErr { ok_ty, err_ty } => {
            let [(Ty::Ref { mutability, pointee }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            if !is_result_enum(pointee, ok_ty, err_ty) || *dst_ty != Ty::Bool {
                return Err(signature_mismatch());
            }
            let val = load_pointee(mem, endian, *mutability, pointee, ptr)?;
            let is_ok = variant_of(&val)?.0 == 0;
            returned(Val::Bool(is_ok == matches!(op, CoreCallOp::ResultIsOk { .. })))
        }
        CoreCallOp::OptionTake { inner } => {
            let [(Ty::Ref { mutability: Mutability::Mut, pointee }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            if !is_option(pointee, inner) || !dst_ty.structural_eq(pointee) {
                return Err(signature_mismatch());
            }
            let none = match pointee.as_ref() {
                Ty::Option { .. } => Val::OptionVal(None),
                // Lean gives an `Option` with its own layout no other form.
                _ if has_own_layout(inner) => return Err(signature_mismatch()),
                _ => enum_val(0, Vec::new()),
            };
            replace_pointee(mem, moved, endian, pointee, ptr, &none).map(CoreCallValue::Returned)
        }
        CoreCallOp::TryBranchOption { inner } => {
            let [(arg_ty, val)] = args else { return Err(signature_mismatch()) };
            let residual = |ty: &Ty| is_option_enum(ty, &Ty::Never);
            if !is_option(arg_ty, inner) || !is_control_flow(dst_ty, inner, residual) {
                return Err(signature_mismatch());
            }
            match variant_of(val)? {
                (1, [payload]) => {
                    check_payload(mem, endian, inner, payload)?;
                    returned(enum_val(0, vec![payload.clone()]))
                }
                (0, []) => returned(enum_val(1, vec![enum_val(0, Vec::new())])),
                _ => Err(FaultDetail::undefined("invalid Option value in `?`")),
            }
        }
        CoreCallOp::TryBranchResult { ok, err } => {
            let [(arg_ty, val)] = args else { return Err(signature_mismatch()) };
            let residual = |ty: &Ty| is_result_enum(ty, &Ty::Never, err);
            if !is_result_enum(arg_ty, ok, err) || !is_control_flow(dst_ty, ok, residual) {
                return Err(signature_mismatch());
            }
            match variant_of(val)? {
                (0, [payload]) => {
                    check_payload(mem, endian, ok, payload)?;
                    returned(enum_val(0, vec![payload.clone()]))
                }
                (1, [payload]) => {
                    check_payload(mem, endian, err, payload)?;
                    returned(enum_val(1, vec![enum_val(1, vec![payload.clone()])]))
                }
                _ => Err(FaultDetail::undefined("invalid Result value in `?`")),
            }
        }
        CoreCallOp::FromResidualResult { ok, err } => {
            let [(arg_ty, val)] = args else { return Err(signature_mismatch()) };
            if !is_result_enum(arg_ty, &Ty::Never, err) || !is_result_enum(dst_ty, ok, err) {
                return Err(signature_mismatch());
            }
            let (1, [payload]) = variant_of(val)? else { return Err(signature_mismatch()) };
            check_payload(mem, endian, err, payload)?;
            returned(enum_val(1, vec![payload.clone()]))
        }
        CoreCallOp::FromResidualOption { inner } => {
            let [(arg_ty, val)] = args else { return Err(signature_mismatch()) };
            if !is_option_enum(arg_ty, &Ty::Never)
                || !is_option(dst_ty, inner)
                || variant_of(val)? != (0, &[])
            {
                return Err(signature_mismatch());
            }
            returned(match dst_ty {
                Ty::Option { .. } => Val::OptionVal(None),
                _ => enum_val(0, Vec::new()),
            })
        }
        CoreCallOp::DefaultVal { ty } => {
            if !args.is_empty() || !dst_ty.structural_eq(ty) {
                return Err(signature_mismatch());
            }
            match ty {
                Ty::Int(ity) => returned(super::values_v2::scalar(*ity, 0)),
                Ty::Bool => returned(Val::Bool(false)),
                _ => Err(signature_mismatch()),
            }
        }
        _ => Err(signature_mismatch()),
    }
}

/// Whether the model gives `Option<inner>` a layout of its own.
pub(super) fn has_own_layout(inner: &Ty) -> bool {
    layout_of_ty(&Ty::Option { elem: Box::new(inner.clone()) }, true).is_some()
}
