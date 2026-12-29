// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operations of Profile v2 that work on a whole value in memory: `core::mem`,
//! the wrappers `ManuallyDrop`, `MaybeUninit`, `UnsafeCell` and `Atomic*`, and
//! comparisons and clones through references. Matches
//! `Trusted.MirSemantics.{Step.CoreDispatchV2, CoreContracts}`.
//!
//! Only the uses of an `Atomic*` that need no ordering are here. The rest
//! belongs to the concurrent model, `Trusted.Concurrency`.

use alloc::vec;

use super::{
    CoreCallValue, MoveTracker, store_indirect_tracked,
    values_v2::{OpResult, returned, signature_mismatch},
};
use crate::{
    ir::{BinOp, CoreCallOp, IntTy, Mutability, StructTy, Ty},
    memory::{
        LayoutData, MemPlace, MemoryState, TargetEndian, decode_val, encode_val, layout_of_ty,
        load_indirect, ref_or_refs_valid, ref_valid_in_mem, refs_valid_in_mem,
        str_slice_utf8_in_mem, values_disjoint,
    },
    ops::eval_bin_op,
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, PtrVal, UbClass, Val, check_val, has_heap_handle_v2,
        has_interior_mutability_v2, has_provenance, is_array_eq_elem_v2, is_atomic_elem_ty_v2,
        is_data_ty_v2, is_owned_data_ty_v2, is_sized_no_ref_v2, is_supported_v2_local_ty,
        is_uninhabited_v2,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

/// Whether the target admits a value of `size` bytes.
fn fits_isize(size: u64) -> bool {
    size < TargetLayout::current().isize_max_bytes()
}

fn uninit(reason: &'static str) -> FaultDetail {
    FaultDetail::undefined_classified(UbClass::UninitMemoryRead, reason)
}

fn thin_ptr(val: &Val) -> Checked<PtrVal> {
    match val {
        Val::Ptr(ptr) => Ok(*ptr),
        _ => Err(signature_mismatch()),
    }
}

/// Read the `ty` that a checked reference points to (`loadRefPointeeV2`).
fn read_ref(mem: &MemoryState, endian: TargetEndian, ty: &Ty, ptr: PtrVal) -> Checked<Val> {
    match ptr.alloc_id {
        None => decode_val(endian, ty, &[], true)?,
        Some(alloc_id) => {
            load_indirect(mem, endian, ty, MemPlace { alloc_id, offset: ptr.offset_bytes }, true)?
        }
    }
    .ok_or_else(|| uninit("read of an uninitialized value through a reference"))
}

/// Check the reference `val` to a `pointee` and read what it points to.
pub(super) fn load_pointee(
    mem: &MemoryState,
    endian: TargetEndian,
    mutability: Mutability,
    pointee: &Ty,
    val: &Val,
) -> Checked<Val> {
    let ptr = thin_ptr(val)?;
    ref_valid_in_mem(mem, endian, mutability, pointee, val)?;
    read_ref(mem, endian, pointee, ptr)
}

/// Write `new` through the `&mut ty` in `dst` and return the old value
/// (`execMemReplace`).
pub(super) fn replace_pointee(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    ty: &Ty,
    dst: &Val,
    new: &Val,
) -> Checked<Val> {
    if !(is_sized_no_ref_v2(ty) || is_owned_data_ty_v2(ty)) || !check_val(new, ty, true) {
        return Err(signature_mismatch());
    }
    refs_valid_in_mem(mem, endian, ty, new)?;
    let old = load_pointee(mem, endian, Mutability::Mut, ty, dst)?;
    let mut_ref = Ty::Ref { mutability: Mutability::Mut, pointee: ty.clone().into() };
    if !values_disjoint(mem, endian, &[mut_ref, ty.clone()], &[dst.clone(), new.clone()]) {
        return Err(FaultDetail::undefined("replacement value overlaps the replaced place"));
    }
    let ptr = thin_ptr(dst)?;
    if let Some(alloc_id) = ptr.alloc_id {
        let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
        store_indirect_tracked(mem, moved, endian, ty, place, new, true)?;
    }
    Ok(old)
}

/// `mem::swap` (`execMemSwap`).
pub(super) fn swap_pointees(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    ty: &Ty,
    lhs: &Val,
    rhs: &Val,
) -> Checked<()> {
    if !(is_sized_no_ref_v2(ty) || is_owned_data_ty_v2(ty)) {
        return Err(signature_mismatch());
    }
    let old_lhs = load_pointee(mem, endian, Mutability::Mut, ty, lhs)?;
    let old_rhs = load_pointee(mem, endian, Mutability::Mut, ty, rhs)?;
    let mut_ref = Ty::Ref { mutability: Mutability::Mut, pointee: ty.clone().into() };
    if !values_disjoint(mem, endian, &[mut_ref.clone(), mut_ref], &[lhs.clone(), rhs.clone()]) {
        return Err(FaultDetail::undefined_classified(
            UbClass::InvalidReferenceProduced,
            "mem::swap of overlapping places",
        ));
    }
    for (dst, val) in [(lhs, &old_rhs), (rhs, &old_lhs)] {
        let ptr = thin_ptr(dst)?;
        if let Some(alloc_id) = ptr.alloc_id {
            let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
            store_indirect_tracked(mem, moved, endian, ty, place, val, true)?;
        }
    }
    Ok(())
}

/// Whether `ty` is a struct that only wraps `inner`, with its size and
/// alignment (`isTransparentWrapperStructV2`).
fn is_transparent_wrapper(ty: &Ty, inner: &Ty) -> bool {
    let Ty::Struct(StructTy { layout, fields, .. }) = ty else { return false };
    let own = LayoutData { size: layout.size as u64, align_log2: layout.align_log2 };
    layout.field_offsets == [0]
        && matches!(fields.as_slice(), [f] if f.structural_eq(inner))
        && layout_of_ty(inner, true) == Some(own)
}

/// Size of `ty` if it is `MaybeUninit<inner>` (`maybeUninitSizeV2`).
fn maybe_uninit_size(ty: &Ty, inner: &Ty) -> Checked<u64> {
    let is_union = matches!(ty, Ty::Union(uty)
        if matches!(uty.fields.as_slice(), [Ty::Unit, wrapper] if is_transparent_wrapper(wrapper, inner)));
    let admitted = is_union
        && !inner.is_unsized()
        && !is_uninhabited_v2(inner)
        && !has_interior_mutability_v2(inner)
        && is_data_ty_v2(ty);
    match (layout_of_ty(ty, true), layout_of_ty(inner, true)) {
        (Some(own), Some(lay)) if admitted && own == lay && fits_isize(own.size) => Ok(own.size),
        _ => Err(signature_mismatch()),
    }
}

fn host_size(size: u64) -> Checked<usize> {
    if size > crate::memory::MAX_HOST_ALLOC_BYTES {
        return Err(FaultDetail::unsupported("allocation exceeds evaluator host byte limit"));
    }
    usize::try_from(size).map_err(|_| FaultDetail::unsupported("value exceeds host memory"))
}

/// Size and alignment in bytes of the value behind `ptr`
/// (`sizeAndAlignOfValWithVTables`).
fn size_and_align_of_val(mem: &MemoryState, pointee: &Ty, ptr: &Val) -> Option<(u64, u64)> {
    let (count, elem) = match (pointee, ptr) {
        (Ty::Str, Val::SlicePtr { len, .. }) => return Some((*len, 1)),
        (Ty::Slice { elem }, Val::SlicePtr { len, .. }) => (*len, elem.as_ref()),
        (Ty::DynTrait { .. }, Val::DynPtr { vtable, .. }) => (1, &mem.vtable(*vtable)?.concrete_ty),
        (_, Val::Ptr(_)) => (1, pointee),
        _ => return None,
    };
    let lay = layout_of_ty(elem, true)?;
    Some((count.checked_mul(lay.size)?, 1u64 << lay.align_log2))
}

/// `==` of values of a type that `is_array_eq_elem_v2` admits (`arrayValEqV2`).
fn vals_equal(ty: &Ty, lhs: &Val, rhs: &Val) -> Checked<bool> {
    match (ty, lhs, rhs) {
        (Ty::Int(_) | Ty::Bool | Ty::Char, l, r) => {
            Ok(eval_bin_op(BinOp::Eq, l, r)? == Val::Bool(true))
        }
        (Ty::Unit, Val::Unit, Val::Unit) => Ok(true),
        (Ty::Ordering, Val::Ordering(l), Val::Ordering(r)) => Ok(l == r),
        (Ty::Array { elem, .. }, Val::Array(ls), Val::Array(rs)) if ls.len() == rs.len() => {
            for (l, r) in ls.iter().zip(rs) {
                if !vals_equal(elem, l, r)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Err(signature_mismatch()),
    }
}

/// Evaluate one of the operations of this module.
pub(super) fn exec_cell_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let ok_if = |ok: bool| if ok { Ok(()) } else { Err(signature_mismatch()) };
    let cell = |inner: &Ty| Ty::UnsafeCell { inner: inner.clone().into() };
    let atomic = |inner: &Ty| Ty::Atomic { inner: inner.clone().into() };
    let is_ref = |ty: &Ty, m: Mutability, pointee: &Ty| matches!(ty, Ty::Ref { mutability, pointee: p } if *mutability == m && p.structural_eq(pointee));
    let is_raw = |ty: &Ty, m: Mutability, pointee: &Ty| matches!(ty, Ty::RawPtr { mutability, pointee: p } if *mutability == m && p.structural_eq(pointee));
    let (shared, exclusive) = (Mutability::Shared, Mutability::Mut);
    match (op, args) {
        (
            CoreCallOp::MemReplace { ty },
            [(Ty::Ref { mutability, pointee }, dst), (new_ty, new)],
        ) => {
            ok_if(
                *mutability == exclusive
                    && pointee.structural_eq(ty)
                    && new_ty.structural_eq(ty)
                    && dst_ty.structural_eq(ty),
            )?;
            replace_pointee(mem, moved, endian, ty, dst, new).map(CoreCallValue::Returned)
        }
        (CoreCallOp::MemSwap { ty }, [(lhs_ty, lhs), (rhs_ty, rhs)]) => {
            let operands_ok = is_ref(lhs_ty, exclusive, ty) && is_ref(rhs_ty, exclusive, ty);
            ok_if(operands_ok && *dst_ty == Ty::Unit)?;
            swap_pointees(mem, moved, endian, ty, lhs, rhs)?;
            returned(Val::Unit)
        }
        (CoreCallOp::MemZeroed { ty }, []) => {
            let lay = layout_of_ty(ty, true).filter(|l| fits_isize(l.size));
            let admitted = dst_ty.structural_eq(ty)
                && !ty.is_unsized()
                && is_supported_v2_local_ty(ty)
                && ty.as_overflow_pair().is_none()
                && !has_heap_handle_v2(ty);
            let Some(lay) = lay.filter(|_| admitted) else { return Err(signature_mismatch()) };
            let zeros = vec![AllocByte::Init { byte: 0, prov: None }; host_size(lay.size)?];
            // Capture admits only a type of which zero bytes are a valid value.
            decode_val(endian, ty, &zeros, true)
                .ok()
                .flatten()
                .filter(|v| check_val(v, ty, true) && refs_valid_in_mem(mem, endian, ty, v).is_ok())
                .map(CoreCallValue::Returned)
                .ok_or_else(|| FaultDetail::unsupported("zero bytes are not a value of the type"))
        }
        (
            CoreCallOp::MemSizeOfVal { pointee } | CoreCallOp::MemAlignOfVal { pointee },
            [(arg_ty, ptr)],
        ) => {
            ok_if(is_ref(arg_ty, shared, pointee) && dst_ty.is_usize())?;
            ref_valid_in_mem(mem, endian, shared, pointee, ptr)?;
            let (size, align) =
                size_and_align_of_val(mem, pointee, ptr).ok_or_else(signature_mismatch)?;
            let bytes = if matches!(op, CoreCallOp::MemSizeOfVal { .. }) { size } else { align };
            ok_if(fits_isize(bytes))?;
            returned(Val::usize_val(bytes))
        }
        (CoreCallOp::StrAsBytes, [(arg_ty, val)]) => {
            let bytes = Ty::Slice { elem: Ty::Int(IntTy::U8).into() };
            ok_if(is_ref(arg_ty, shared, &Ty::Str) && is_ref(dst_ty, shared, &bytes))?;
            ref_valid_in_mem(mem, endian, shared, &Ty::Str, val)?;
            returned(val.clone())
        }
        (CoreCallOp::ArrayEq { elem, len }, [(lhs_ty, lhs), (rhs_ty, rhs)]) => {
            let array = Ty::Array { elem: elem.clone().into(), len: *len };
            compare_pointees(mem, endian, &array, (lhs_ty, lhs), (rhs_ty, rhs), dst_ty)
                .and_then(|eq| returned(Val::Bool(eq)))
        }
        (CoreCallOp::PartialEqNe { ty }, [(lhs_ty, lhs), (rhs_ty, rhs)]) => {
            compare_pointees(mem, endian, ty, (lhs_ty, lhs), (rhs_ty, rhs), dst_ty)
                .and_then(|eq| returned(Val::Bool(!eq)))
        }
        (CoreCallOp::UnitPartialEq { is_ne }, [(lhs_ty, lhs), (rhs_ty, rhs)]) => {
            compare_pointees(mem, endian, &Ty::Unit, (lhs_ty, lhs), (rhs_ty, rhs), dst_ty)
                .and_then(|eq| returned(Val::Bool(eq != *is_ne)))
        }
        (CoreCallOp::RefIntPartialEq { int_ty, is_ne }, [(lhs_ty, lhs), (rhs_ty, rhs)]) => {
            let int = Ty::Int(*int_ty);
            let int_ref = Ty::Ref { mutability: shared, pointee: int.clone().into() };
            ok_if(
                is_ref(lhs_ty, shared, &int_ref)
                    && is_ref(rhs_ty, shared, &int_ref)
                    && *dst_ty == Ty::Bool,
            )?;
            let load = |outer: &Val| {
                let inner = load_pointee(mem, endian, shared, &int_ref, outer)?;
                load_pointee(mem, endian, shared, &int, &inner)
            };
            returned(Val::Bool(vals_equal(&int, &load(lhs)?, &load(rhs)?)? != *is_ne))
        }
        (CoreCallOp::RefIntOrdCmp { int_ty }, [(lhs_ty, lhs), (rhs_ty, rhs)]) => {
            let int = Ty::Int(*int_ty);
            let operands_ok = is_ref(lhs_ty, shared, &int) && is_ref(rhs_ty, shared, &int);
            ok_if(operands_ok && *dst_ty == Ty::Ordering)?;
            let load = |val: &Val| load_pointee(mem, endian, shared, &int, val);
            returned(eval_bin_op(BinOp::Cmp, &load(lhs)?, &load(rhs)?)?)
        }
        (CoreCallOp::ScalarClone { ty }, [(arg_ty, val)]) => {
            let scalar = matches!(ty, Ty::Bool | Ty::Char | Ty::Int(_));
            ok_if(scalar && is_ref(arg_ty, shared, ty) && dst_ty.structural_eq(ty))?;
            load_pointee(mem, endian, shared, ty, val).map(CoreCallValue::Returned)
        }
        (CoreCallOp::ManuallyDropNew { ty }, [(arg_ty, val)]) => {
            ok_if(
                arg_ty.structural_eq(ty)
                    && is_transparent_wrapper(dst_ty, ty)
                    && is_supported_v2_local_ty(dst_ty)
                    && check_val(val, ty, true),
            )?;
            ref_or_refs_valid(mem, endian, ty, val)?;
            returned(Val::Tuple(vec![val.clone()]))
        }
        (CoreCallOp::ManuallyDropIntoInner { ty }, [(arg_ty, Val::Tuple(fields))]) => {
            let [val] = fields.as_slice() else { return Err(signature_mismatch()) };
            ok_if(
                dst_ty.structural_eq(ty)
                    && is_transparent_wrapper(arg_ty, ty)
                    && is_supported_v2_local_ty(arg_ty)
                    && check_val(val, ty, true),
            )?;
            ref_or_refs_valid(mem, endian, ty, val)?;
            returned(val.clone())
        }
        (
            CoreCallOp::ManuallyDropDeref { mutability, ty },
            [(arg_ty @ Ty::Ref { mutability: arg_mut, pointee }, val)],
        ) => {
            ok_if(
                arg_mut == mutability
                    && is_ref(dst_ty, *mutability, ty)
                    && is_transparent_wrapper(pointee, ty)
                    && is_supported_v2_local_ty(arg_ty)
                    && is_supported_v2_local_ty(dst_ty),
            )?;
            ref_valid_in_mem(mem, endian, *mutability, pointee, val)?;
            returned(val.clone())
        }
        (CoreCallOp::MaybeUninitUninit { ty }, []) => {
            let size = host_size(maybe_uninit_size(dst_ty, ty)?)?;
            returned(Val::Bytes(vec![AllocByte::Uninit; size]))
        }
        (CoreCallOp::MaybeUninitZeroed { ty }, []) => {
            // Returning it is a typed copy, which does not keep the padding.
            let size = host_size(maybe_uninit_size(dst_ty, ty)?)?;
            let zeros = vec![AllocByte::Init { byte: 0, prov: None }; size];
            decode_val(endian, dst_ty, &zeros, true)?
                .map(CoreCallValue::Returned)
                .ok_or_else(|| uninit("zeroed of a type without a value"))
        }
        (CoreCallOp::MaybeUninitNew { ty }, [(arg_ty, val)]) => {
            ok_if(arg_ty.structural_eq(ty))?;
            let size = maybe_uninit_size(dst_ty, ty)?;
            let bytes = encode_val(endian, ty, val, true)?;
            ok_if(bytes.len() as u64 == size && !has_provenance(&bytes))?;
            returned(Val::Bytes(bytes))
        }
        (CoreCallOp::MaybeUninitAssumeInit { ty }, [(arg_ty, Val::Bytes(bytes))]) => {
            ok_if(dst_ty.structural_eq(ty))?;
            let size = maybe_uninit_size(arg_ty, ty)?;
            ok_if(bytes.len() as u64 == size && !has_provenance(bytes))?;
            decode_val(endian, ty, bytes, true)?
                .map(CoreCallValue::Returned)
                .ok_or_else(|| uninit("assume_init of an uninitialized value"))
        }
        (
            CoreCallOp::MaybeUninitAssumeInitRead { ty },
            [(Ty::Ref { mutability: Mutability::Shared, pointee }, val)],
        ) => {
            ok_if(dst_ty.structural_eq(ty))?;
            maybe_uninit_size(pointee, ty)?;
            ref_valid_in_mem(mem, endian, shared, pointee, val)?;
            read_ref(mem, endian, ty, thin_ptr(val)?).map(CoreCallValue::Returned)
        }
        (
            CoreCallOp::MaybeUninitAssumeInitRef { ty }
            | CoreCallOp::MaybeUninitAssumeInitMut { ty },
            [(Ty::Ref { mutability, pointee }, val)],
        ) => {
            let required = match op {
                CoreCallOp::MaybeUninitAssumeInitRef { .. } => shared,
                _ => exclusive,
            };
            let types_ok = is_ref(dst_ty, required, ty) && is_supported_v2_local_ty(dst_ty);
            ok_if(*mutability == required && types_ok)?;
            maybe_uninit_size(pointee, ty)?;
            ref_valid_in_mem(mem, endian, required, pointee, val)?;
            ref_valid_in_mem(mem, endian, required, ty, val)?;
            returned(val.clone())
        }
        (
            CoreCallOp::MaybeUninitWrite { ty },
            [(Ty::Ref { mutability: Mutability::Mut, pointee }, ptr), (new_ty, new)],
        ) => {
            ok_if(
                new_ty.structural_eq(ty)
                    && is_ref(dst_ty, exclusive, ty)
                    && is_supported_v2_local_ty(dst_ty)
                    && check_val(new, ty, true),
            )?;
            maybe_uninit_size(pointee, ty)?;
            ref_valid_in_mem(mem, endian, exclusive, pointee, ptr)?;
            let thin = thin_ptr(ptr)?;
            if let Some(alloc_id) = thin.alloc_id {
                let place = MemPlace { alloc_id, offset: thin.offset_bytes };
                store_indirect_tracked(mem, moved, endian, ty, place, new, true)?;
            }
            returned(ptr.clone())
        }
        (CoreCallOp::UnsafeCellNew { inner }, [(arg_ty, val)]) => {
            ok_if(arg_ty.structural_eq(inner) && dst_ty.structural_eq(&cell(inner)))?;
            returned(val.clone())
        }
        (CoreCallOp::UnsafeCellIntoInner { inner }, [(arg_ty, val)]) => {
            ok_if(arg_ty.structural_eq(&cell(inner)) && dst_ty.structural_eq(inner))?;
            returned(val.clone())
        }
        (CoreCallOp::UnsafeCellRawGet { inner }, [(arg_ty, val)]) => {
            ok_if(is_raw(arg_ty, shared, &cell(inner)) && is_raw(dst_ty, exclusive, inner))?;
            returned(val.clone())
        }
        (CoreCallOp::UnsafeCellGetMut { inner }, [(arg_ty, val)]) => {
            ok_if(is_ref(arg_ty, exclusive, &cell(inner)) && is_ref(dst_ty, exclusive, inner))?;
            ref_valid_in_mem(mem, endian, exclusive, inner, val)?;
            returned(val.clone())
        }
        (CoreCallOp::AtomicNew { inner }, [(arg_ty, val)]) => {
            ok_if(arg_ty.structural_eq(inner) && dst_ty.structural_eq(&atomic(inner)))?;
            ok_if(is_atomic_elem_ty_v2(inner))?;
            returned(val.clone())
        }
        (CoreCallOp::AtomicIntoInner { inner }, [(arg_ty, val)]) => {
            ok_if(arg_ty.structural_eq(&atomic(inner)) && dst_ty.structural_eq(inner))?;
            ok_if(is_atomic_elem_ty_v2(inner))?;
            returned(val.clone())
        }
        (CoreCallOp::AtomicGetMut { inner }, [(arg_ty, val)]) => {
            ok_if(is_ref(arg_ty, exclusive, &atomic(inner)) && is_ref(dst_ty, exclusive, inner))?;
            ok_if(is_atomic_elem_ty_v2(inner))?;
            ref_valid_in_mem(mem, endian, exclusive, &atomic(inner), val)?;
            returned(val.clone())
        }
        (CoreCallOp::SpinLoop, []) => {
            ok_if(*dst_ty == Ty::Unit)?;
            returned(Val::Unit)
        }
        _ => Err(signature_mismatch()),
    }
}

/// Compare what two references of type `&ty` or `&mut ty` point to.
fn compare_pointees(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    lhs: (&Ty, &Val),
    rhs: (&Ty, &Val),
    dst_ty: &Ty,
) -> Checked<bool> {
    if !is_array_eq_elem_v2(ty) || *dst_ty != Ty::Bool {
        return Err(signature_mismatch());
    }
    let load = |(ref_ty, val): (&Ty, &Val)| match ref_ty {
        Ty::Ref { mutability, pointee } if pointee.structural_eq(ty) => {
            load_pointee(mem, endian, *mutability, ty, val)
        }
        _ => Err(signature_mismatch()),
    };
    vals_equal(ty, &load(lhs)?, &load(rhs)?)
}

/// `Formatter::write_str` (`execFmtWriteStrOutcome`). The model does not say
/// whether the formatter accepts the text, so a run may go on with `Ok(())` or
/// `Err(Error)` or panic. The evaluator follows the first of them.
pub(super) fn exec_fmt_write_str(
    mem: &MemoryState,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> Checked<Val> {
    let is_result = matches!(dst_ty, Ty::AdtEnum(aty) if matches!(aty.variants.as_slice(),
        [Ty::Struct(ok), Ty::Struct(err)]
            if ok.fields.as_slice() == [Ty::Unit]
                && matches!(err.fields.as_slice(), [Ty::Struct(e)] if e.fields.is_empty())));
    let [
        (Ty::Ref { mutability: Mutability::Mut, pointee: fmt }, fmt_val),
        (Ty::Ref { mutability: Mutability::Shared, pointee: text }, text_val),
    ] = args
    else {
        return Err(signature_mismatch());
    };
    let admitted = **fmt == Ty::FmtFormatter && **text == Ty::Str && is_result;
    let Val::SlicePtr { ptr, len } = text_val else { return Err(signature_mismatch()) };
    if !admitted || layout_of_ty(dst_ty, true).is_none() {
        return Err(signature_mismatch());
    }
    ref_valid_in_mem(mem, endian, Mutability::Mut, fmt, fmt_val)?;
    ref_valid_in_mem(mem, endian, Mutability::Shared, text, text_val)?;
    if !str_slice_utf8_in_mem(mem, *ptr, *len) {
        return Err(FaultDetail::unsupported("formatted text is not valid UTF-8"));
    }
    Ok(Val::AdtVal { variant: 0, payload: Val::Tuple(vec![Val::Unit]).into() })
}
