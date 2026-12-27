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
    ir::{AdtTagEncoding, CoreCallOp, IntTy, IntWidth, Mutability, Ty},
    memory::{
        MemoryState, TargetEndian, layout_of_ty, ref_or_refs_valid, refs_fault, values_disjoint,
    },
    value::{
        FaultDetail, PtrVal, Val, check_val, is_option_payload_supported_v2, is_ref_holder_ty_v2,
        is_sized_no_ref_v2, stored_refs_as_raw, variant_fields,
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

/// `item` as a value of type `ty`, which is `Option<elem>` in either form
/// (`optionItemV2`).
pub(super) fn option_item(ty: &Ty, elem: &Ty, item: Option<Val>) -> Result<Val, FaultDetail> {
    if matches!(ty, Ty::Option { elem: inner } if inner.structural_eq(elem)) {
        return Ok(Val::OptionVal(item.map(Box::new)));
    }
    if option_is_native(elem) || !is_option_enum(ty, elem) {
        return Err(signature_mismatch());
    }
    Ok(enum_val(usize::from(item.is_some()), item.into_iter().collect()))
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

/// Pointer-free header data for `Option::map_or` (`tbOptionData`).
fn map_or_data(ty: &Ty) -> bool {
    match ty {
        Ty::Int(_) | Ty::NonZero(_) | Ty::Bool => true,
        Ty::Range { elem } => elem.is_usize(),
        Ty::Struct(s) => {
            !s.fields.is_empty()
                && s.layout.size > 0
                && s.fields.iter().all(map_or_data)
                && layout_of_ty(ty, true).is_some()
        }
        _ => false,
    }
}

pub(super) enum MapOr {
    Default(Val),
    Call(Vec<(Ty, Val)>),
}

/// The environment is consumed even on false. A shared lease and an
/// index range have no destructor, as required by selectBoolThenV2.
pub(super) fn select_bool_then(
    ret: &Ty,
    params: &[Ty],
    dst: &Ty,
    args: &[(Ty, Val)],
) -> Result<MapOr, FaultDetail> {
    let [(Ty::Bool, Val::Bool(take)), (env, v)] = args else {
        return Err(signature_mismatch());
    };
    if !matches!(params, [param] if param.structural_eq(env))
        || !crate::value::is_guard_env(env)
        || !crate::value::is_owned_data_ty_v2(ret)
        || !is_option_enum(dst, ret)
    {
        return Err(signature_mismatch());
    }
    if !check_val(v, env, true) {
        return Err(FaultDetail::undefined("invalid bool::then environment"));
    }
    Ok(if *take {
        MapOr::Call(vec![(env.clone(), v.clone())])
    } else {
        MapOr::Default(enum_val(0, vec![]))
    })
}

/// Select the result or callback arguments after all three operands have
/// been evaluated (`selectOptionMapOrV2`). A struct payload always uses the
/// layout-carrying form of `Option`.
pub(super) fn select_option_map_or(
    ret: &Ty,
    params: &[Ty],
    dst: &Ty,
    args: &[(Ty, Val)],
) -> Result<MapOr, FaultDetail> {
    let [param, input @ Ty::Struct(_)] = params else { return Err(signature_mismatch()) };
    let [(ty @ Ty::AdtEnum(adt), opt), (fallback, default), (env, Val::Tuple(fields))] = args
    else {
        return Err(signature_mismatch());
    };
    if !fields.is_empty()
        || !matches!(ret, Ty::Int(IntTy { width: IntWidth::I64, signed: false }))
        || ret != dst
        || ret != fallback
        || !map_or_data(input)
        || !is_option_enum(ty, input)
        || option_is_native(input)
        || layout_of_ty(ty, true).is_none()
        || adt.layout.discriminants != [0, 1]
        || !matches!(adt.layout.encoding, AdtTagEncoding::Direct | AdtTagEncoding::Niche { .. })
    {
        return Err(signature_mismatch());
    }
    if !args.iter().all(|(ty, v)| check_val(v, ty, true)) {
        return Err(FaultDetail::undefined("invalid Option::map_or operand"));
    }
    prepare_callback(env, param, input, opt, default)
}

fn index_option(ty: &Ty, inner: &Ty) -> bool {
    match (ty, inner) {
        (Ty::Option { .. }, t) => t.is_usize() && is_option(ty, t),
        (Ty::AdtEnum(_), Ty::Struct(s)) => {
            is_option_enum(ty, inner) && s.fields.len() == 2 && s.fields.iter().all(Ty::is_usize)
        }
        _ => false,
    }
}

/// Both index forms use the same closure calling convention as map_or.
pub(super) fn select_index_map(
    ret: &Ty,
    params: &[Ty],
    dst: &Ty,
    args: &[(Ty, Val)],
) -> Result<MapOr, FaultDetail> {
    let [param, input] = params else { return Err(signature_mismatch()) };
    let [(ty, opt), (env, Val::Tuple(fields))] = args else { return Err(signature_mismatch()) };
    if !fields.is_empty() || !ret.is_usize() || !index_option(dst, ret) || !index_option(ty, input)
    {
        return Err(signature_mismatch());
    }
    if !args.iter().all(|(ty, v)| check_val(v, ty, true)) {
        return Err(FaultDetail::undefined("invalid Option::map operand"));
    }
    prepare_callback(env, param, input, opt, &Val::OptionVal(None))
}

fn prepare_callback(
    env: &Ty,
    param: &Ty,
    input: &Ty,
    opt: &Val,
    default: &Val,
) -> Result<MapOr, FaultDetail> {
    // An empty closure is passed by value or by a reference to a ZST
    // with alignment one (`emptyCallbackReceiverTb`).
    if !matches!(env, Ty::Struct(s) if s.fields.is_empty() && s.layout.size == 0 && s.layout.align_log2 == 0)
    {
        return Err(signature_mismatch());
    }
    let receiver = match param {
        Ty::Ref { pointee, .. } if pointee.structural_eq(env) => {
            Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize })
        }
        _ if param.structural_eq(env) => Val::Tuple(Vec::new()),
        _ => return Err(signature_mismatch()),
    };
    match variant_of(opt)? {
        (0, []) => Ok(MapOr::Default(default.clone())),
        (1, [x]) => Ok(MapOr::Call(vec![(param.clone(), receiver), (input.clone(), x.clone())])),
        _ => Err(FaultDetail::undefined("invalid Option value in Option::map_or")),
    }
}

/// Fail unless the payload that leaves an enum is valid (`tryPayloadValidV2`),
/// with the kind of fault that `payloadFaultV2` gives.
pub(super) fn check_payload(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    let vals = core::slice::from_ref(val);
    let disjoint = |ty: &Ty| values_disjoint(mem, endian, core::slice::from_ref(ty), vals);
    ref_or_refs_valid(mem, endian, ty, val)?;
    if disjoint(ty) {
        return Ok(());
    }
    let err = FaultDetail::undefined("overlapping mutable references in an enum payload");
    // Without the stored references there is no overlap, and no step has used
    // the one that overlaps.
    Err(if disjoint(&stored_refs_as_raw(ty, false)) {
        FaultDetail::unsupported(err.reason)
    } else {
        refs_fault(core::slice::from_ref(ty), err)
    })
}

/// An access guard owns one of three service handles or the bytes
/// themselves. Match the whole record, including the owned drop action
/// (isLeaseGuardV2).
fn is_lease_guard(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [owner, Ty::Int(IntTy::USIZE), Ty::Int(IntTy::USIZE), Ty::AdtEnum(_), Ty::Unit] =
        s.fields.as_slice()
    else {
        return false;
    };
    matches!(variant_fields(owner).as_deref(),
        Some([[Ty::OpaqueHandle(_)], [Ty::OpaqueHandle(_)], [bytes], [Ty::OpaqueHandle(_)]])
            if crate::value::is_byte_vec(bytes))
        && crate::value::is_owned_data_ty_v2(ty)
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
        CoreCallOp::OptionExpect { inner } => {
            let [arg, msg] = args else { return Err(signature_mismatch()) };
            if !(crate::value::is_data_ty_v2(inner)
                || crate::value::is_shared_bytes(inner)
                || is_lease_guard(inner))
            {
                return Err(signature_mismatch());
            }
            super::validate_panic_abort_args(mem, core::slice::from_ref(msg), endian)?;
            super::values_v2::exec_option_unwrap(
                mem,
                endian,
                inner,
                core::slice::from_ref(arg),
                dst_ty,
            )
        }
        CoreCallOp::OptionFallback { use_default } => {
            let [(ty, opt), rest @ ..] = args else { return Err(signature_mismatch()) };
            if !index_option(ty, dst_ty) {
                return Err(signature_mismatch());
            }
            let default = match (use_default, rest) {
                (false, [(t, v)]) if t.structural_eq(dst_ty) => v.clone(),
                (true, []) if dst_ty.is_usize() => Val::usize_val(0),
                (true, []) => Val::Tuple(vec![Val::usize_val(0); 2]),
                _ => return Err(signature_mismatch()),
            };
            if !check_val(opt, ty, true) || !check_val(&default, dst_ty, true) {
                return Err(FaultDetail::undefined("invalid index fallback operand"));
            }
            match variant_of(opt)? {
                (0, []) => returned(default),
                (1, [x]) => returned(x.clone()),
                _ => Err(signature_mismatch()),
            }
        }
        CoreCallOp::OptionBorrow { mutability: Mutability::Shared, inner } if matches!(inner, Ty::Range { elem } if elem.is_usize()) =>
        {
            let [(Ty::Ref { mutability: Mutability::Shared, pointee }, p @ Val::Ptr(base))] = args
            else {
                return Err(signature_mismatch());
            };
            let view = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(inner.clone()) };
            let Ty::AdtEnum(adt) = &**pointee else { return Err(signature_mismatch()) };
            if !is_option_enum(pointee, inner) || !is_option(dst_ty, &view) {
                return Err(signature_mismatch());
            }
            let value = load_pointee(mem, endian, Mutability::Shared, pointee, p)?;
            if variant_of(&value)?.0 == 0 {
                return returned(Val::OptionVal(None));
            }
            let Ty::Struct(field) = &adt.variants[1] else { return Err(signature_mismatch()) };
            let [off] = field.layout.field_offsets.as_slice() else {
                return Err(signature_mismatch());
            };
            let q = crate::memory::ptr_add_in_mem(mem, 1, *base, *off as u64)?;
            let result = Val::OptionVal(Some(Box::new(Val::Ptr(q))));
            check_payload(mem, endian, dst_ty, &result)?;
            returned(result)
        }
        CoreCallOp::OptionOrRange => {
            let [(a, x @ Val::OptionVal(first)), (b, y @ Val::OptionVal(_))] = args else {
                return Err(signature_mismatch());
            };
            let view = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Range { elem: Box::new(Ty::Int(IntTy::USIZE)) }),
            };
            if !a.structural_eq(b) || !a.structural_eq(dst_ty) || !is_option(dst_ty, &view) {
                return Err(signature_mismatch());
            }
            check_payload(mem, endian, a, x)?;
            check_payload(mem, endian, b, y)?;
            returned(if first.is_some() { x } else { y }.clone())
        }
        CoreCallOp::OptionEqWordRef => {
            let read = |(ty, p): &(Ty, Val)| {
                let Ty::Ref { mutability: Mutability::Shared, pointee } = ty else {
                    return Err(signature_mismatch());
                };
                if !matches!(&**pointee, Ty::Option { elem } if matches!(&**elem,
                    Ty::Ref { mutability: Mutability::Shared, pointee } if pointee.is_usize()))
                {
                    return Err(signature_mismatch());
                }
                load_pointee(mem, endian, Mutability::Shared, pointee, p)
            };
            let [x, y] = args else { return Err(signature_mismatch()) };
            if *dst_ty != Ty::Bool {
                return Err(signature_mismatch());
            }
            let value =
                |p: &Val| load_pointee(mem, endian, Mutability::Shared, &Ty::Int(IntTy::USIZE), p);
            let equal = match (read(x)?, read(y)?) {
                (Val::OptionVal(Some(a)), Val::OptionVal(Some(b))) => value(&a)? == value(&b)?,
                (Val::OptionVal(a), Val::OptionVal(b)) => a.is_none() && b.is_none(),
                _ => return Err(signature_mismatch()),
            };
            returned(Val::Bool(equal))
        }
        CoreCallOp::OptionIsSome { inner } | CoreCallOp::OptionIsNone { inner } => {
            let [(Ty::Ref { mutability, pointee }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            // A byte vector borrows its niche for the discriminant.
            let has_rule = match pointee.as_ref() {
                Ty::Option { .. } => {
                    is_sized_no_ref_v2(inner) && is_option_payload_supported_v2(inner)
                        || is_ref_holder_ty_v2(pointee)
                        || crate::value::is_byte_vec(inner)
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
                _ if option_is_native(inner) => return Err(signature_mismatch()),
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
                Ty::Unit => returned(Val::Unit),
                _ => Err(signature_mismatch()),
            }
        }
        _ => Err(signature_mismatch()),
    }
}

/// Whether `Option<inner>` is always `Ty::Option` in a capture, and no payload
/// enum (`optionTyIsNativeV2`).
pub(super) fn option_is_native(inner: &Ty) -> bool {
    !matches!(inner, Ty::Ref { .. })
        && layout_of_ty(&Ty::Option { elem: Box::new(inner.clone()) }, true).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        memory::Allocation,
        value::{AllocByte, FaultKind},
    };

    fn reference(mutability: Mutability, pointee: Ty) -> Ty {
        Ty::Ref { mutability, pointee: Box::new(pointee) }
    }

    /// The rows of `refute_payload_fault`, a theorem of the Lean guards: slot 3
    /// holds a reference to slot 1. In a pair of an `&&u8` to slot 3 and a
    /// `&mut u8` to slot 1, only the stored reference overlaps, so there is no
    /// verdict. Any other overlap, and a pair that is not valid, is undefined
    /// behavior.
    #[test]
    fn only_an_overlap_with_a_stored_reference_has_no_verdict() {
        let (shared, unique) = (Mutability::Shared, Mutability::Mut);
        let flat = reference(shared, Ty::Int(IntTy::U8));
        let nested = reference(shared, flat.clone());
        let pair = |first: &Ty| Ty::Tuple {
            fields: vec![first.clone(), reference(unique, Ty::Int(IntTy::U8))],
        };
        let slot = |alloc_id, len, prov| Allocation {
            alloc_id,
            align_log2: 3,
            mutability: unique,
            bytes: vec![AllocByte::Init { byte: 0, prov }; len],
            live: true,
        };
        let mem =
            MemoryState::new(4, vec![slot(1, 1, None), slot(2, 1, None), slot(3, 8, Some(1))]);
        let at = |alloc_id| {
            Val::Ptr(PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize })
        };
        let fault = |first: &Ty, to, other| {
            let val = Val::Tuple(vec![at(to), at(other)]);
            check_payload(&mem, TargetEndian::Little, &pair(first), &val)
                .err()
                .map(|fault| (fault.kind, fault.reason.contains("overlapping")))
        };
        assert_eq!(fault(&nested, 3, 2), None);
        assert_eq!(fault(&nested, 3, 1), Some((FaultKind::Unsupported, true)));
        assert_eq!(fault(&nested, 3, 3), Some((FaultKind::Undefined, true)));
        assert_eq!(fault(&flat, 1, 1), Some((FaultKind::Undefined, true)));
        assert_eq!(fault(&nested, 3, 9), Some((FaultKind::Undefined, false)));

        // Such a rule changes no type without a stored reference.
        for ty in [Ty::Bool, flat.clone(), pair(&flat)] {
            assert_eq!(stored_refs_as_raw(&ty, false), ty);
        }
        assert_ne!(stored_refs_as_raw(&pair(&nested), false), pair(&nested));
    }
}
