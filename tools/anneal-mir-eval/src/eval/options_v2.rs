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
        Held, MemoryState, TargetEndian, layout_of_ty, ref_or_refs_valid, refs_valid_in_mem,
        values_disjoint, values_fault,
    },
    value::{
        FaultDetail, PtrVal, Val, check_val, is_leaf_cursor, is_leaf_run,
        is_option_payload_supported_v2, is_path_position, is_ref_holder_ty_v2, is_sized_no_ref_v2,
        option_field, result_fields, stored_refs_as_raw, variant_fields,
    },
};

/// Whether `ty` is a payload enum with the variants of `Option<inner>`.
pub(super) fn is_option_enum(ty: &Ty, inner: &Ty) -> bool {
    option_field(ty).is_some_and(|some| some.structural_eq(inner))
}

/// Whether `ty` is a payload enum with the variants of `Result<ok, err>`.
pub(super) fn is_result_enum(ty: &Ty, ok: &Ty, err: &Ty) -> bool {
    result_fields(ty).is_some_and(|(o, e)| o.structural_eq(ok) && e.structural_eq(err))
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

pub(super) fn enum_val(variant: usize, fields: Vec<Val>) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fields)) }
}

/// Variant index and fields of an `Option` value in either form, or of a
/// `Result` value.
pub(super) fn variant_of(val: &Val) -> Result<(usize, &[Val]), FaultDetail> {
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
    let [(ty @ Ty::AdtEnum(_), opt), (fallback, default), (env, Val::Tuple(fields))] = args else {
        return Err(signature_mismatch());
    };
    if !fields.is_empty()
        || !matches!(ret, Ty::Int(IntTy { width: IntWidth::I64, signed: false }))
        || ret != dst
        || ret != fallback
        || !map_or_data(input)
        || !callback_option(ty, input)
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

/// Verify each captured encoding independently (`tbOptionMatches`).
/// A leaf loan has no dedicated Option layout. Its captured enum still
/// needs the same null pointer niche as an optional index reference.
fn callback_option(ty: &Ty, inner: &Ty) -> bool {
    if let Ty::Option { elem } = ty {
        return elem.structural_eq(inner) && is_option_payload_supported_v2(inner);
    }
    if !is_option_enum(ty, inner) || !tagged_option(ty) || option_is_native(inner) {
        return false;
    }
    if !matches!(inner, Ty::Ref { .. }) {
        return true;
    }
    let Ty::AdtEnum(adt) = ty else { return false };
    let layout = &adt.layout;
    let target = crate::target::TargetLayout::current();
    matches!(layout.encoding, AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start: 0 })
        && layout.tag_offset == 0
        && layout.tag.width.byte_size() == layout.size
        && layout.size == target.pointer_bytes()
        && layout.align_log2 == target.pointer_align_log2
        && matches!(&adt.variants[1], Ty::Struct(s) if s.layout.field_offsets == [0])
}

/// Map and is_none_or share the single-payload calling convention. Check
/// both operands even when None skips the call. Only a captured loan
/// environment can be consumed by value in place of the empty closure.
pub(super) fn select_option_callback(
    mem: &MemoryState,
    endian: TargetEndian,
    none_or: bool,
    ret: &Ty,
    params: &[Ty],
    dst: &Ty,
    args: &[(Ty, Val)],
) -> Result<MapOr, FaultDetail> {
    let [param, input] = params else { return Err(signature_mismatch()) };
    let [(ty, opt), (env, v)] = args else { return Err(signature_mismatch()) };
    let (by_value, default) = if none_or {
        let Some(item) = crate::value::shared_pointee(input) else {
            return Err(signature_mismatch());
        };
        if *ret != Ty::Bool
            || *dst != Ty::Bool
            || !callback_option(ty, input)
            || !(is_leaf_cursor(item) || item.is_usize() && crate::value::is_gap_env(env))
        {
            return Err(signature_mismatch());
        }
        (item.is_usize(), Val::Bool(true))
    } else if crate::value::is_lease_mapper(env) {
        if !input.is_usize()
            || !matches!(ty, Ty::Option { elem } if elem.is_usize())
            || !crate::value::is_lease_guard(ret)
            || !callback_option(dst, ret)
        {
            return Err(signature_mismatch());
        }
        (true, enum_val(0, vec![]))
    } else if ret.is_usize() {
        if !index_option(dst, ret) || !index_option(ty, input) {
            return Err(signature_mismatch());
        }
        (false, Val::OptionVal(None))
    } else {
        let record = |opt: &Ty, item: &Ty| {
            matches!(item, Ty::Struct(_)) && map_or_data(item) && callback_option(opt, item)
        };
        if !record(ty, input) || !record(dst, ret) {
            return Err(signature_mismatch());
        }
        (false, enum_val(0, vec![]))
    };
    for (t, x) in args {
        if !check_val(x, t, true) {
            return Err(FaultDetail::undefined("invalid Option callback operand"));
        }
        refs_valid_in_mem(mem, endian, t, x)?;
    }
    if !by_value {
        return prepare_callback(env, param, input, opt, &default);
    }
    if !env.structural_eq(param) {
        return Err(signature_mismatch());
    }
    callback_branch(param, v.clone(), input, opt, &default)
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
    callback_branch(param, receiver, input, opt, default)
}

fn callback_branch(
    param: &Ty,
    receiver: Val,
    input: &Ty,
    opt: &Val,
    default: &Val,
) -> Result<MapOr, FaultDetail> {
    match variant_of(opt)? {
        (0, []) => Ok(MapOr::Default(default.clone())),
        (1, [x]) => Ok(MapOr::Call(vec![(param.clone(), receiver), (input.clone(), x.clone())])),
        _ => Err(FaultDetail::undefined("invalid Option callback payload")),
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
        values_fault(Held::one(mem, endian, ty, val), err)
    })
}

/// A present loan must name the payload in the original allocation. Check
/// the captured tag and the active variant before computing the offset.
/// Both as_ref/as_mut and get_or_insert_with use this projection.
pub(super) fn borrow_payload(
    mem: &MemoryState,
    endian: TargetEndian,
    access: Mutability,
    ty: &Ty,
    inner: &Ty,
    ptr: &Val,
) -> Result<Option<Val>, FaultDetail> {
    let (Ty::AdtEnum(adt), Val::Ptr(base)) = (ty, ptr) else { return Err(signature_mismatch()) };
    let range =
        access == Mutability::Shared && matches!(inner, Ty::Range { elem } if elem.is_usize());
    let lease = is_leaf_cursor(inner)
        || is_path_position(inner)
        || is_leaf_run(inner)
        || access == Mutability::Shared && crate::value::is_handle(inner);
    if !(range || lease) || !is_option_enum(ty, inner) || lease && !tagged_option(ty) {
        return Err(signature_mismatch());
    }
    let Ty::Struct(field) = &adt.variants[1] else { return Err(signature_mismatch()) };
    let [off] = field.layout.field_offsets.as_slice() else { return Err(signature_mismatch()) };
    let lay = layout_of_ty(inner, true).ok_or_else(signature_mismatch)?;
    let value = load_pointee(mem, endian, access, ty, ptr)?;
    match variant_of(&value)? {
        (0, []) => Ok(None),
        (1, [_]) => {
            if (*off as u64).checked_add(lay.size).is_none_or(|end| end > adt.layout.size as u64) {
                return Err(signature_mismatch());
            }
            let q = Val::Ptr(crate::memory::ptr_add_in_mem(mem, 1, *base, *off as u64)?);
            crate::memory::ref_valid_in_mem(mem, endian, access, inner, &q)?;
            Ok(Some(q))
        }
        _ => Err(FaultDetail::undefined("invalid borrowed Option")),
    }
}

fn tagged_option(ty: &Ty) -> bool {
    matches!(ty, Ty::AdtEnum(adt) if adt.layout.discriminants == [0, 1]
        && matches!(adt.layout.encoding, AdtTagEncoding::Direct | AdtTagEncoding::Niche { .. })
        && layout_of_ty(ty, true).is_some())
}

fn expect_inner(ty: &Ty) -> bool {
    use crate::value::{is_entry_view, is_lease_guard, is_path_element, is_read_cursor};
    let frame = match ty {
        Ty::Ref { pointee, .. } => {
            is_leaf_cursor(pointee)
                || is_read_cursor(pointee)
                || is_path_position(pointee)
                || is_path_element(pointee)
        }
        Ty::Struct(s) => {
            s.fields.len() == 2
                && s.fields.iter().all(|f| matches!(f, Ty::Range { elem } if elem.is_usize()))
        }
        _ => false,
    };
    frame
        || crate::value::is_data_ty_v2(ty)
        || crate::value::is_shared_bytes(ty)
        || is_lease_guard(ty)
        || is_path_position(ty)
        || is_path_element(ty)
        || is_entry_view(ty)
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
            if !expect_inner(inner) {
                return Err(signature_mismatch());
            }
            super::validate_panic_abort_args(mem, core::slice::from_ref(msg), endian)?;
            if !values_disjoint(
                mem,
                endian,
                &[arg.0.clone(), msg.0.clone()],
                &[arg.1.clone(), msg.1.clone()],
            ) {
                return Err(FaultDetail::undefined("expect message overlaps an exclusive borrow"));
            }
            super::values_v2::exec_option_unwrap(
                mem,
                endian,
                inner,
                core::slice::from_ref(arg),
                dst_ty,
            )
        }
        CoreCallOp::BoolThenSome => {
            let [(Ty::Bool, Val::Bool(take)), (ty, v)] = args else {
                return Err(signature_mismatch());
            };
            if !ty.is_usize() || !matches!(dst_ty, Ty::Option { elem } if elem.is_usize()) {
                return Err(signature_mismatch());
            }
            if !check_val(v, ty, true) {
                return Err(FaultDetail::undefined("invalid bool::then_some operand"));
            }
            returned(Val::OptionVal(take.then(|| Box::new(v.clone()))))
        }
        CoreCallOp::ResultMapSome => {
            let [(src, val)] = args else { return Err(signature_mismatch()) };
            let (Some((leaf, err)), Some((opt, e))) = (result_fields(src), result_fields(dst_ty))
            else {
                return Err(signature_mismatch());
            };
            if !crate::value::is_owned_data_ty_v2(src)
                || !is_leaf_cursor(leaf)
                || !is_option_enum(opt, leaf)
                || !e.structural_eq(err)
                || layout_of_ty(dst_ty, true).is_none()
            {
                return Err(signature_mismatch());
            }
            if !check_val(val, src, true) {
                return Err(FaultDetail::undefined("invalid Result::map operand"));
            }
            match variant_of(val)? {
                (0, [v]) => {
                    check_payload(mem, endian, leaf, v)?;
                    returned(enum_val(0, vec![enum_val(1, vec![v.clone()])]))
                }
                (1, [v]) => {
                    check_payload(mem, endian, err, v)?;
                    returned(val.clone())
                }
                _ => Err(signature_mismatch()),
            }
        }
        CoreCallOp::OptionFallback { use_default: false }
            if crate::value::is_service_field(dst_ty) =>
        {
            let [(opt @ Ty::Option { elem }, x @ Val::OptionVal(v)), (ty, fallback)] = args else {
                return Err(signature_mismatch());
            };
            if !ty.structural_eq(elem) || !ty.structural_eq(dst_ty) {
                return Err(signature_mismatch());
            }
            refs_valid_in_mem(mem, endian, ty, fallback)?;
            refs_valid_in_mem(mem, endian, opt, x)?;
            returned(v.as_deref().unwrap_or(fallback).clone())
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
        CoreCallOp::OptionBorrow { mutability: access, inner } => {
            let [(Ty::Ref { mutability, pointee }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            if access != mutability
                || !matches!(dst_ty, Ty::Option { elem } if matches!(&**elem,
                Ty::Ref { mutability: m, pointee: t } if m == access && t.structural_eq(inner)))
            {
                return Err(signature_mismatch());
            }
            let loan = borrow_payload(mem, endian, *access, pointee, inner, ptr)?;
            returned(Val::OptionVal(loan.map(Box::new)))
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
        CoreCallOp::OptionEqWordRef | CoreCallOp::OptionGtWordRef => {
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
            let value = |p: &Val| match load_pointee(
                mem,
                endian,
                Mutability::Shared,
                &Ty::Int(IntTy::USIZE),
                p,
            )? {
                Val::Scalar(word) => Ok(word.bits),
                _ => Err(signature_mismatch()),
            };
            let gt = matches!(op, CoreCallOp::OptionGtWordRef);
            let result = match (read(x)?, read(y)?) {
                (Val::OptionVal(Some(a)), Val::OptionVal(Some(b))) => {
                    let (a, b) = (value(&a)?, value(&b)?);
                    if gt { a > b } else { a == b }
                }
                (Val::OptionVal(None), Val::OptionVal(None)) => !gt,
                (Val::OptionVal(Some(_)), Val::OptionVal(None)) => gt,
                (Val::OptionVal(None), Val::OptionVal(Some(_))) => false,
                _ => return Err(signature_mismatch()),
            };
            returned(Val::Bool(result))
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
                        || crate::value::is_pending_insert(inner)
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
                Ty::Vec { elem } if elem.is_usize() || **elem == Ty::Int(IntTy::U8) => {
                    returned(super::heap_v2::empty_vec(elem)?)
                }
                Ty::Option { elem } if crate::value::is_pending_insert(elem) => {
                    returned(Val::OptionVal(None))
                }
                Ty::AdtEnum(a)
                    if a.layout.discriminants == [0, 1]
                        && option_field(ty)
                            .is_some_and(|t| is_path_position(t) || is_leaf_run(t))
                        && layout_of_ty(ty, true).is_some() =>
                {
                    returned(enum_val(0, vec![]))
                }
                _ if crate::value::ring_storage(ty).is_some() => {
                    let empty = Val::Vec { ptr: crate::memory::dangling_ptr(3), cap: 0, len: 0 };
                    returned(Val::Tuple(vec![empty, Val::usize_val(0)]))
                }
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

    #[test]
    fn expect_checks_the_message_against_the_active_borrow() {
        use crate::ir::{StructLayout, StructTy};

        let page =
            Ty::OpaqueHandle(StructLayout { id: 7, size: 8, align_log2: 3, field_offsets: vec![] });
        let frame = Ty::Struct(StructTy {
            layout: StructLayout { id: 8, size: 16, align_log2: 3, field_offsets: vec![0, 8] },
            lean_id: None,
            fields: vec![page, Ty::Int(IntTy::USIZE)],
        });
        let slot = Allocation {
            alloc_id: 1,
            align_log2: 3,
            mutability: Mutability::Mut,
            bytes: vec![AllocByte::Init { byte: b'a', prov: None }; 17],
            live: true,
        };
        let ptr = |offset_bytes| PtrVal { alloc_id: Some(1), offset_bytes, width: IntWidth::Isize };
        let run = |mode, offset| {
            let inner = reference(mode, frame.clone());
            let opt = Ty::Option { elem: Box::new(inner.clone()) };
            let val = Val::OptionVal(Some(Box::new(Val::Ptr(ptr(0)))));
            let msg = Val::SlicePtr { ptr: ptr(offset), len: 1 };
            let args = [(opt, val), (reference(Mutability::Shared, Ty::Str), msg)];
            let mut moved =
                MoveTracker { locals: &mut Default::default(), bytes: &mut Default::default() };
            exec_option_op_v2(
                &mut MemoryState::new(2, vec![slot.clone()]),
                &mut moved,
                &CoreCallOp::OptionExpect { inner: inner.clone() },
                &args,
                &inner,
                TargetEndian::Little,
            )
        };
        for (mode, offset) in [(Mutability::Mut, 16), (Mutability::Shared, 15)] {
            assert!(
                matches!(run(mode, offset), Ok(CoreCallValue::Returned(Val::Ptr(p))) if p == ptr(0))
            );
        }
        assert_eq!(run(Mutability::Mut, 15).err().unwrap().kind, FaultKind::Undefined);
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
