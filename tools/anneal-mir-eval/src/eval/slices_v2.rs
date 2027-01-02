// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `core::slice` and range-iterator core calls of Profile v2, matching
//! `execCoreContractOpOutcome` and its helpers in
//! `Trusted.MirSemantics.CoreContracts`.
//!
//! A failed bounds check is a panic (`CoreCallValue::Panicked`), an invalid
//! reference is `Undefined`, and a signature or element type outside the model
//! is `Unsupported`, in that module's order.

use alloc::{boxed::Box, vec, vec::Vec};
use core::slice::from_ref;

use super::{
    CoreCallValue, MoveTracker, exec_ptr_copy_nonoverlapping,
    options_v2::{is_option, is_option_enum, option_item},
    store_indirect_tracked,
    values_v2::int_arg,
};
use crate::{
    ir::{CoreCallOp, IntTy, IntWidth, Mutability, StructTy, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, decode_val, encode_val, iterator_fault, layout_of_ty,
        load_indirect, ptr_add_in_mem, ref_valid_in_mem, refs_valid_in_mem,
        slice_get_unchecked_check, values_disjoint,
    },
    target::TargetLayout,
    value::{
        FaultDetail, PtrVal, ScalarVal, UbClass, Val, check_val, has_interior_mutability_v2,
        is_data_ty_v2, is_owned_data_ty_v2, is_sized_no_ref_v2, is_slice_iterator_state,
    },
};

pub(super) type OpResult = Result<CoreCallValue, FaultDetail>;

pub(super) fn signature_mismatch() -> FaultDetail {
    FaultDetail::unsupported("core slice call signature is outside the Profile v2 model")
}

pub(super) fn returned(val: Val) -> OpResult {
    Ok(CoreCallValue::Returned(val))
}

pub(super) fn some(val: Val) -> Val {
    Val::OptionVal(Some(Box::new(val)))
}

/// `(mutability, element type)` of `&[T]` or `&mut [T]`.
pub(super) fn slice_ref(ty: &Ty) -> Option<(Mutability, &Ty)> {
    let Ty::Ref { mutability, pointee } = ty else { return None };
    let Ty::Slice { elem } = pointee.as_ref() else { return None };
    Some((*mutability, elem))
}

/// A slice reference argument together with its element type.
pub(super) struct SliceArg<'a> {
    pub(super) mutability: Mutability,
    pub(super) elem: &'a Ty,
    pub(super) ptr: PtrVal,
    pub(super) len: u64,
}

pub(super) fn slice_arg<'a>(arg: &'a (Ty, Val)) -> Option<SliceArg<'a>> {
    let (mutability, elem) = slice_ref(&arg.0)?;
    let Val::SlicePtr { ptr, len } = arg.1 else { return None };
    Some(SliceArg { mutability, elem, ptr, len })
}

/// A slice argument, or an array reference argument read as a slice.
fn slice_or_array_arg<'a>(arg: &'a (Ty, Val)) -> Option<SliceArg<'a>> {
    if let (Ty::Ref { mutability, pointee }, Val::Ptr(ptr)) = (&arg.0, &arg.1)
        && let Ty::Array { elem, len } = pointee.as_ref()
    {
        return Some(SliceArg { mutability: *mutability, elem, ptr: *ptr, len: *len });
    }
    slice_arg(arg)
}

fn shared_slice_arg<'a>(args: &'a [(Ty, Val)]) -> Option<SliceArg<'a>> {
    let [arg] = args else { return None };
    slice_arg(arg).filter(|s| s.mutability == Mutability::Shared)
}

pub(super) fn elem_size(elem: &Ty) -> Result<u64, FaultDetail> {
    layout_of_ty(elem, true)
        .map(|lay| lay.size)
        .ok_or_else(|| FaultDetail::unsupported("slice element has no Profile v2 layout"))
}

pub(super) fn check_slice(
    mem: &MemoryState,
    endian: TargetEndian,
    mutability: Mutability,
    elem: &Ty,
    ptr: PtrVal,
    len: u64,
) -> Result<(), FaultDetail> {
    let pointee = Ty::Slice { elem: Box::new(elem.clone()) };
    ref_valid_in_mem(mem, endian, mutability, &pointee, &Val::SlicePtr { ptr, len })
}

/// Evaluate one of the slice and range-iterator operations.
pub(super) fn exec_slice_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match op {
        CoreCallOp::SliceIndexRange { mutability, elem } => {
            let [_, (Ty::Range { elem: idx }, Val::Range { start, end })] = args else {
                return Err(signature_mismatch());
            };
            exec_subslice(mem, endian, *mutability, elem, args, dst_ty, idx, *start, Some(*end))
        }
        CoreCallOp::SliceIndexRangeFrom { mutability, elem } => {
            let [_, (Ty::RangeFrom { elem: idx }, Val::RangeFrom(start))] = args else {
                return Err(signature_mismatch());
            };
            exec_subslice(mem, endian, *mutability, elem, args, dst_ty, idx, *start, None)
        }
        CoreCallOp::SliceIndexRangeTo { mutability, elem } => {
            let [_, (Ty::RangeTo { elem: idx }, Val::RangeTo(end))] = args else {
                return Err(signature_mismatch());
            };
            exec_subslice(mem, endian, *mutability, elem, args, dst_ty, idx, 0, Some(*end))
        }
        CoreCallOp::SliceIsEmpty { elem } => {
            let [arg] = args else { return Err(signature_mismatch()) };
            let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
            if !elem.structural_eq(s.elem) || *dst_ty != Ty::Bool || !is_sized_no_ref_v2(elem) {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, s.mutability, elem, s.ptr, s.len)?;
            returned(Val::Bool(s.len == 0))
        }
        CoreCallOp::SliceFirstWord => {
            let s = shared_slice_arg(args).ok_or_else(signature_mismatch)?;
            exec_slice_element(mem, endian, &Ty::Int(IntTy::USIZE), &s, Some(0), dst_ty)
        }
        CoreCallOp::SliceReverseWord => {
            let [arg] = args else { return Err(signature_mismatch()) };
            let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
            if s.mutability != Mutability::Mut
                || !s.elem.is_usize()
                || *dst_ty != Ty::Unit
                || TargetLayout::current().pointer_bytes() != 8
            {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, s.mutability, s.elem, s.ptr, s.len)?;
            for i in 0..s.len / 2 {
                let left = Val::Ptr(ptr_add_in_mem(mem, 8, s.ptr, i)?);
                let right = Val::Ptr(ptr_add_in_mem(mem, 8, s.ptr, s.len - 1 - i)?);
                super::cells_v2::swap_pointees(mem, moved, endian, s.elem, &left, &right)?;
            }
            returned(Val::Unit)
        }
        CoreCallOp::SliceLastMut => {
            let [arg] = args else { return Err(signature_mismatch()) };
            let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
            let item = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(s.elem.clone()) };
            if !crate::value::is_plan_or_child(s.elem) || s.mutability != Mutability::Mut {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Mut, s.elem, s.ptr, s.len)?;
            let last = match s.len.checked_sub(1) {
                None => None,
                Some(idx) => Some(Val::Ptr(ptr_add_in_mem(mem, elem_size(s.elem)?, s.ptr, idx)?)),
            };
            returned(option_item(dst_ty, &item, last)?)
        }
        // A range miss is None. Invalid memory still faults before
        // the bounds check, just as in execSliceGetRange.
        CoreCallOp::SliceGetRange { elem } => {
            let [(src, _), (Ty::Range { elem: idx }, Val::Range { start, end })] = args else {
                return Err(signature_mismatch());
            };
            // Only byte slices have the native option here. The
            // checked enum representation also admits other integers.
            let valid = match dst_ty {
                Ty::Option { elem: slice } => {
                    crate::value::is_shared_bytes(src) && slice.structural_eq(src)
                }
                _ => {
                    matches!(elem, Ty::Int(_))
                        && matches!(slice_ref(src), Some((Mutability::Shared, _)))
                        && is_option_enum(dst_ty, src)
                }
            };
            if !valid {
                return Err(signature_mismatch());
            }
            let item = match exec_subslice(
                mem,
                endian,
                Mutability::Shared,
                elem,
                args,
                src,
                idx,
                *start,
                Some(*end),
            )? {
                CoreCallValue::Returned(value) => Some(value),
                CoreCallValue::Panicked(_) => None,
            };
            returned(option_item(dst_ty, src, item)?)
        }
        CoreCallOp::SliceLast { elem } => {
            let s = shared_slice_arg(args).ok_or_else(signature_mismatch)?;
            exec_slice_element(mem, endian, elem, &s, s.len.checked_sub(1), dst_ty)
        }
        CoreCallOp::SliceGet { elem } => {
            let [slice, index] = args else { return Err(signature_mismatch()) };
            let s =
                shared_slice_arg(core::slice::from_ref(slice)).ok_or_else(signature_mismatch)?;
            let index = int_arg(index, IntTy::USIZE)?.bits as u64;
            exec_slice_element(mem, endian, elem, &s, Some(index), dst_ty)
        }
        CoreCallOp::SliceGetUncheckedRangeTo
        | CoreCallOp::SliceGetUncheckedRangeFrom
        | CoreCallOp::SliceGetUncheckedRange
        | CoreCallOp::SliceGetUncheckedIndex => exec_get_unchecked(mem, endian, op, args, dst_ty),
        CoreCallOp::SliceSplitAt { mutability, elem } => {
            exec_split_at(mem, endian, *mutability, elem, args, dst_ty)
        }
        CoreCallOp::SliceFirstChunk { elem, len } => {
            let s = chunk_ref_signature(elem, *len, args, dst_ty)?;
            chunk_precheck(mem, endian, elem, is_sized_no_ref_v2, *len, &s)?;
            returned(Val::OptionVal((s.len >= *len).then(|| Box::new(Val::Ptr(s.ptr)))))
        }
        CoreCallOp::SliceLastChunk { elem, len } => {
            let s = chunk_ref_signature(elem, *len, args, dst_ty)?;
            let size = chunk_precheck(mem, endian, elem, is_sized_no_ref_v2, *len, &s)?;
            let Some(start) = s.len.checked_sub(*len) else {
                return returned(Val::OptionVal(None));
            };
            returned(some(Val::Ptr(ptr_add_in_mem(mem, size, s.ptr, start)?)))
        }
        CoreCallOp::SliceAsChunks { elem, len } => {
            let s = shared_slice_arg(args).ok_or_else(signature_mismatch)?;
            exec_as_chunks(mem, endian, Mutability::Shared, elem, *len, &s, dst_ty)
        }
        CoreCallOp::SliceAsChunksMut { elem, len } => {
            let [arg] = args else { return Err(signature_mismatch()) };
            let s = slice_arg(arg)
                .filter(|s| s.mutability == Mutability::Mut)
                .ok_or_else(signature_mismatch)?;
            if !matches!(dst_ty, Ty::Tuple { fields } if matches!(fields.as_slice(), [
                Ty::Ref { mutability: Mutability::Mut, .. },
                Ty::Ref { mutability: Mutability::Mut, .. },
            ])) {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Mut, s.elem, s.ptr, s.len)?;
            exec_as_chunks(mem, endian, Mutability::Mut, elem, *len, &s, dst_ty)
        }
        CoreCallOp::ArrayTryFromSlice { elem, len } => {
            exec_array_try_from_slice(mem, moved, endian, elem, *len, args, dst_ty)
        }
        CoreCallOp::ArrayRefTryFromSlice { elem, len } => {
            let s = shared_slice_arg(args).ok_or_else(signature_mismatch)?;
            let is_ok = |t: &Ty| {
                matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                if is_array_of(pointee, elem, *len))
            };
            if !elem.structural_eq(s.elem) || !is_try_from_slice_result(dst_ty, is_ok) {
                return Err(signature_mismatch());
            }
            chunk_precheck(mem, endian, elem, is_sized_no_ref_v2, *len, &s)?;
            returned(try_from_slice_result((s.len == *len).then_some(Val::Ptr(s.ptr))))
        }
        CoreCallOp::SliceCopyWithin { elem } => {
            let [arg, (Ty::Range { elem: idx }, Val::Range { start, end }), offset] = args else {
                return Err(signature_mismatch());
            };
            let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
            let offset = int_arg(offset, IntTy::USIZE)?.bits as u64;
            if s.mutability != Mutability::Mut
                || !idx.is_usize()
                || !matches!(elem, Ty::Int(_))
                || elem != s.elem
                || *dst_ty != Ty::Unit
            {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Mut, elem, s.ptr, s.len)?;
            if start > end || *end > s.len || offset > s.len - (end - start) {
                return Ok(CoreCallValue::Panicked("copy_within out of range"));
            }
            let size = elem_size(elem)?;
            let src = ptr_add_in_mem(mem, size, s.ptr, *start)?;
            let dst = ptr_add_in_mem(mem, size, s.ptr, offset)?;
            super::exec_ptr_copy(mem, moved, elem, src, dst, end - start, true)?;
            returned(Val::Unit)
        }
        CoreCallOp::SliceCopyFromSlice { elem } => {
            let [dst, src] = args else { return Err(signature_mismatch()) };
            let (Some(dst), Some(src)) = (slice_arg(dst), slice_arg(src)) else {
                return Err(signature_mismatch());
            };
            if dst.mutability != Mutability::Mut
                || src.mutability != Mutability::Shared
                || *dst_ty != Ty::Unit
                || !is_sized_no_ref_v2(elem)
                || !dst.elem.structural_eq(elem)
                || !src.elem.structural_eq(elem)
            {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Mut, elem, dst.ptr, dst.len)?;
            check_slice(mem, endian, Mutability::Shared, elem, src.ptr, src.len)?;
            if dst.len != src.len {
                return Ok(CoreCallValue::Panicked("copy_from_slice length mismatch"));
            }
            exec_ptr_copy_nonoverlapping(mem, moved, elem, src.ptr, dst.ptr, dst.len)?;
            returned(Val::Unit)
        }
        CoreCallOp::SliceSortByKey { path } => {
            let ([arg], Ty::Unit) = (args, dst_ty) else { return Err(signature_mismatch()) };
            let s = slice_arg(arg)
                .filter(|s| s.mutability == Mutability::Mut)
                .ok_or_else(signature_mismatch)?;
            check_slice(mem, endian, Mutability::Mut, s.elem, s.ptr, s.len)?;
            exec_sort_by_key(mem, endian, path, &s)?;
            returned(Val::Unit)
        }
        CoreCallOp::SliceAsPtr { elem } => {
            exec_as_ptr(mem, endian, Mutability::Shared, elem, args, dst_ty)
        }
        CoreCallOp::SliceAsMutPtr { elem } => {
            exec_as_ptr(mem, endian, Mutability::Mut, elem, args, dst_ty)
        }
        CoreCallOp::RangeInclusiveNew => match (args, dst_ty) {
            ([(lo_ty, lo), (hi_ty, hi)], Ty::Struct(sty))
                if range_index(dst_ty).is_some()
                    && matches!(sty.fields.as_slice(), [a, b, Ty::Bool]
                        if a.structural_eq(lo_ty) && b.structural_eq(hi_ty)) =>
            {
                returned(Val::Tuple(vec![lo.clone(), hi.clone(), Val::Bool(false)]))
            }
            _ => Err(signature_mismatch()),
        },
        CoreCallOp::RangeRev => match (args, dst_ty) {
            ([(ty, v)], Ty::Struct(sty))
                if range_index(ty).is_some()
                    && matches!(sty.fields.as_slice(), [inner] if inner.structural_eq(ty)) =>
            {
                returned(Val::Tuple(vec![v.clone()]))
            }
            _ => Err(signature_mismatch()),
        },
        CoreCallOp::RangeIntoIter => match args {
            [(ty, v)] if range_iter_index(ty).is_some() && ty.structural_eq(dst_ty) => {
                returned(v.clone())
            }
            _ => Err(signature_mismatch()),
        },
        CoreCallOp::RangeIsEmpty | CoreCallOp::RangeLen | CoreCallOp::RangeClone => {
            let [(Ty::Ref { mutability: Mutability::Shared, pointee }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            let load =
                |ty, p| super::cells_v2::load_pointee(mem, endian, Mutability::Shared, ty, p);
            let (ty, value) = match pointee.as_ref() {
                Ty::Ref { mutability: Mutability::Mut, pointee: inner }
                    if matches!(op, CoreCallOp::RangeLen) =>
                {
                    let q = load(pointee, ptr)?;
                    (inner.as_ref(), load(inner, &q)?)
                }
                ty => (ty, load(ty, ptr)?),
            };
            let (Ty::Range { elem }, Val::Range { start, end }) = (ty, &value) else {
                return Err(signature_mismatch());
            };
            if !elem.is_usize() {
                return Err(signature_mismatch());
            }
            match op {
                CoreCallOp::RangeClone if ty.structural_eq(dst_ty) => returned(value),
                CoreCallOp::RangeIsEmpty if *dst_ty == Ty::Bool => {
                    returned(Val::Bool(start >= end))
                }
                CoreCallOp::RangeLen if dst_ty.is_usize() => {
                    returned(Val::usize_val(end.saturating_sub(*start)))
                }
                _ => Err(signature_mismatch()),
            }
        }
        CoreCallOp::RangeNext => exec_range_next(mem, moved, endian, args, dst_ty),
        CoreCallOp::SliceNext => exec_slice_next(mem, moved, endian, args, dst_ty),
        CoreCallOp::SliceIter
        | CoreCallOp::SliceTake
        | CoreCallOp::SliceTakeWhile
        | CoreCallOp::SliceWindows
        | CoreCallOp::SliceIntoIter
        | CoreCallOp::SliceEnumerate
        | CoreCallOp::SliceZip
        | CoreCallOp::SliceChunksExact => exec_make_iterator(mem, endian, op, args, dst_ty),
        _ => Err(signature_mismatch()),
    }
}

/// Shared element lookup for first, last and get (`execSliceElement`).
fn exec_slice_element(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    s: &SliceArg<'_>,
    index: Option<u64>,
    dst_ty: &Ty,
) -> OpResult {
    let item = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(elem.clone()) };
    if !(is_sized_no_ref_v2(elem)
        || crate::value::is_shared_record(elem)
        || crate::value::is_path_element(elem))
        || !elem.structural_eq(s.elem)
        || !is_option(dst_ty, &item)
    {
        return Err(signature_mismatch());
    }
    check_slice(mem, endian, Mutability::Shared, elem, s.ptr, s.len)?;
    let value = match index.filter(|i| *i < s.len) {
        None => None,
        Some(i) => Some(Val::Ptr(ptr_add_in_mem(mem, elem_size(elem)?, s.ptr, i)?)),
    };
    returned(option_item(dst_ty, &item, value)?)
}

/// `slice.get_unchecked(index)` and `get_unchecked_mut`. An index out of bounds
/// is undefined. The ranges are modeled for integer slices only.
fn exec_get_unchecked(
    mem: &MemoryState,
    endian: TargetEndian,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [slice, index] = args else { return Err(signature_mismatch()) };
    let s = slice_arg(slice).ok_or_else(signature_mismatch)?;
    let Ty::Ref { mutability: out_mut, pointee: out } = dst_ty else {
        return Err(signature_mismatch());
    };
    let by_index = matches!(op, CoreCallOp::SliceGetUncheckedIndex);
    let (start, end) = match (op, index) {
        (CoreCallOp::SliceGetUncheckedIndex, index) => {
            let index = int_arg(index, IntTy::USIZE)?.bits as u64;
            (index, index.saturating_add(1))
        }
        (CoreCallOp::SliceGetUncheckedRange, (Ty::Range { .. }, Val::Range { start, end })) => {
            (*start, *end)
        }
        (CoreCallOp::SliceGetUncheckedRangeTo, (Ty::RangeTo { .. }, Val::RangeTo(end))) => {
            (0, *end)
        }
        (CoreCallOp::SliceGetUncheckedRangeFrom, (Ty::RangeFrom { .. }, Val::RangeFrom(start))) => {
            (*start, s.len)
        }
        _ => return Err(signature_mismatch()),
    };
    let dst_ok = if by_index {
        is_sized_no_ref_v2(s.elem) && out.structural_eq(s.elem)
    } else {
        matches!(s.elem, Ty::Int(_))
            && matches!(out.as_ref(), Ty::Slice { elem } if elem.structural_eq(s.elem))
    };
    if !dst_ok {
        return Err(signature_mismatch());
    }
    if s.mutability == Mutability::Shared && *out_mut == Mutability::Mut {
        return Err(FaultDetail::undefined("get_unchecked makes a `&mut` from a `&`"));
    }
    check_slice(mem, endian, s.mutability, s.elem, s.ptr, s.len)?;
    let part = slice_get_unchecked_check(mem, s.ptr, s.len, start, end, elem_size(s.elem)?)?;
    returned(match part {
        Val::SlicePtr { ptr, .. } if by_index => Val::Ptr(ptr),
        part => part,
    })
}

/// `s[start..end]` on a slice or array reference
/// (`execSliceSubsliceOutcome`); `end` defaults to the length.
#[allow(clippy::too_many_arguments)]
fn exec_subslice(
    mem: &MemoryState,
    endian: TargetEndian,
    req_mut: Mutability,
    elem: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    idx_ty: &Ty,
    start: u64,
    end: Option<u64>,
) -> OpResult {
    let s = slice_or_array_arg(&args[0]).ok_or_else(signature_mismatch)?;
    let (out_mut, out_elem) = slice_ref(dst_ty).ok_or_else(signature_mismatch)?;
    if !idx_ty.is_usize()
        || !elem.structural_eq(s.elem)
        || !elem.structural_eq(out_elem)
        || req_mut != out_mut
        || !(is_sized_no_ref_v2(elem)
            || (crate::value::is_shared_record(elem)
                && s.mutability == Mutability::Shared
                && req_mut == Mutability::Shared))
    {
        return Err(signature_mismatch());
    }
    if s.mutability == Mutability::Shared && req_mut == Mutability::Mut {
        return Err(FaultDetail::undefined("mutable subslice of a shared slice"));
    }
    check_slice(mem, endian, s.mutability, elem, s.ptr, s.len)?;
    let end = end.unwrap_or(s.len);
    if start > end || end > s.len {
        return Ok(CoreCallValue::Panicked("slice range index out of bounds"));
    }
    let ptr = ptr_add_in_mem(mem, elem_size(elem)?, s.ptr, start)?;
    returned(Val::SlicePtr { ptr, len: end - start })
}

/// `execSliceSplitAtCall`, whose elements may also be owned data
/// (`sliceSplitElemV2`).
fn exec_split_at(
    mem: &MemoryState,
    endian: TargetEndian,
    req_mut: Mutability,
    elem: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [arg, (mid_ty, Val::Scalar(mid))] = args else { return Err(signature_mismatch()) };
    let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
    let half_ok = |ty: &Ty| {
        slice_ref(ty).is_some_and(|(m, out_elem)| m == req_mut && out_elem.structural_eq(elem))
    };
    let dst_ok = matches!(dst_ty, Ty::Tuple { fields } if fields.len() == 2
        && fields.iter().all(half_ok));
    let elem_ok = is_sized_no_ref_v2(elem) || is_owned_data_ty_v2(elem);
    if !mid_ty.is_usize() || !dst_ok || !elem_ok || !elem.structural_eq(s.elem) {
        return Err(signature_mismatch());
    }
    if s.mutability == Mutability::Shared && req_mut == Mutability::Mut {
        return Err(FaultDetail::undefined("mutable split of a shared slice"));
    }
    check_slice(mem, endian, s.mutability, elem, s.ptr, s.len)?;
    let mid = mid.truncated_bits() as u64;
    let Some(rest_len) = s.len.checked_sub(mid) else {
        return Ok(CoreCallValue::Panicked("split_at index out of bounds"));
    };
    let rest = ptr_add_in_mem(mem, elem_size(elem)?, s.ptr, mid)?;
    returned(Val::Tuple(vec![
        Val::SlicePtr { ptr: s.ptr, len: mid },
        Val::SlicePtr { ptr: rest, len: rest_len },
    ]))
}

/// `sliceAsChunksElemV2`: the element types of `as_chunks` and
/// `as_chunks_mut`, which include arrays of plain data that occupy at least
/// one byte and have no interior mutability.
fn is_as_chunks_elem(elem: &Ty) -> bool {
    is_sized_no_ref_v2(elem)
        || matches!(elem, Ty::Array { .. })
            && is_data_ty_v2(elem)
            && !has_interior_mutability_v2(elem)
            && layout_of_ty(elem, true).is_some_and(|lay| lay.size > 0)
}

/// `sliceChunkPrecheckV2`: the size of one element, once the slice and the
/// chunk type are known to be valid. `elem_ok` holds the element types that
/// the operation admits.
fn chunk_precheck(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    elem_ok: fn(&Ty) -> bool,
    chunk_len: u64,
    s: &SliceArg<'_>,
) -> Result<u64, FaultDetail> {
    if !elem_ok(elem) {
        return Err(signature_mismatch());
    }
    let size = elem_size(elem)?;
    if u128::from(size) * u128::from(chunk_len)
        >= u128::from(TargetLayout::current().isize_max_bytes())
    {
        return Err(FaultDetail::unsupported("slice chunk type is larger than isize::MAX"));
    }
    check_slice(mem, endian, Mutability::Shared, elem, s.ptr, s.len)?;
    Ok(size)
}

/// Check `&[T] -> Option<&[T; N]>`.
fn chunk_ref_signature<'a>(
    elem: &Ty,
    chunk_len: u64,
    args: &'a [(Ty, Val)],
    dst_ty: &Ty,
) -> Result<SliceArg<'a>, FaultDetail> {
    let s = shared_slice_arg(args).ok_or_else(signature_mismatch)?;
    let dst_ok = matches!(dst_ty, Ty::Option { elem: r } if matches!(r.as_ref(),
        Ty::Ref { mutability: Mutability::Shared, pointee }
            if is_array_of(pointee, elem, chunk_len)));
    if !elem.structural_eq(s.elem) || !dst_ok {
        return Err(signature_mismatch());
    }
    Ok(s)
}

fn is_array_of(ty: &Ty, elem: &Ty, len: u64) -> bool {
    matches!(ty, Ty::Array { elem: e, len: n } if *n == len && e.structural_eq(elem))
}

fn exec_as_chunks(
    mem: &MemoryState,
    endian: TargetEndian,
    mutability: Mutability,
    elem: &Ty,
    chunk_len: u64,
    s: &SliceArg<'_>,
    dst_ty: &Ty,
) -> OpResult {
    let dst_ok = matches!(dst_ty, Ty::Tuple { fields } if matches!(fields.as_slice(),
        [chunks, rest]
            if slice_ref(chunks).is_some_and(|(m, e)| {
                m == mutability && is_array_of(e, elem, chunk_len)
            }) && slice_ref(rest).is_some_and(|(m, e)| m == mutability && e.structural_eq(elem))));
    if !elem.structural_eq(s.elem) || !dst_ok {
        return Err(signature_mismatch());
    }
    let size = chunk_precheck(mem, endian, elem, is_as_chunks_elem, chunk_len, s)?;
    if chunk_len == 0 {
        return Ok(CoreCallValue::Panicked("as_chunks chunk length is zero"));
    }
    let chunks = s.len / chunk_len;
    let rounded = chunks * chunk_len;
    let rest = ptr_add_in_mem(mem, size, s.ptr, rounded)?;
    returned(Val::Tuple(vec![
        Val::SlicePtr { ptr: s.ptr, len: chunks },
        Val::SlicePtr { ptr: rest, len: s.len - rounded },
    ]))
}

/// `<[T; N]>::try_from(&[T])` (`execSliceToArrayCall`'s `.arrayTryFromSlice`).
fn exec_array_try_from_slice(
    mem: &MemoryState,
    moved: &MoveTracker<'_>,
    endian: TargetEndian,
    elem: &Ty,
    len: u64,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let s = shared_slice_arg(args).ok_or_else(signature_mismatch)?;
    let array_ty = Ty::Array { elem: Box::new(elem.clone()), len };
    let dst_ok = is_try_from_slice_result(dst_ty, |t| is_array_of(t, elem, len));
    if !elem.structural_eq(s.elem) || !dst_ok || !is_data_ty_v2(&array_ty) {
        return Err(signature_mismatch());
    }
    chunk_precheck(mem, endian, elem, is_sized_no_ref_v2, len, &s)?;
    if s.len != len {
        return returned(try_from_slice_result(None));
    }
    let (loaded, class) = match s.ptr.alloc_id {
        None => (decode_val(endian, &array_ty, &[], true)?, UbClass::UninitMemoryRead),
        Some(alloc_id) => {
            let place = MemPlace { alloc_id, offset: s.ptr.offset_bytes };
            let size = layout_of_ty(&array_ty, true).map_or(0, |lay| lay.size);
            (
                load_indirect(mem, endian, &array_ty, place, true)?,
                moved.as_view().uninit_deref(place, size),
            )
        }
    };
    let array = loaded.ok_or_else(|| {
        FaultDetail::undefined_classified(class, "array conversion reads uninitialized bytes")
    })?;
    returned(try_from_slice_result(Some(array)))
}

/// Whether `ty` is `Result<T, TryFromSliceError>` for a `T` that satisfies
/// `is_ok`. The error is `struct(())`.
fn is_try_from_slice_result(ty: &Ty, is_ok: impl Fn(&Ty) -> bool) -> bool {
    matches!(ty, Ty::AdtEnum(aty) if matches!(aty.variants.as_slice(),
        [Ty::Struct(ok), Ty::Struct(err)]
            if matches!(ok.fields.as_slice(), [t] if is_ok(t))
                && matches!(err.fields.as_slice(),
                    [Ty::Struct(e)] if e.fields.as_slice() == [Ty::Unit])))
}

fn try_from_slice_result(ok: Option<Val>) -> Val {
    let variant = usize::from(ok.is_none());
    let field = ok.unwrap_or_else(|| Val::Tuple(vec![Val::Unit]));
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(vec![field])) }
}

fn exec_as_ptr(
    mem: &MemoryState,
    endian: TargetEndian,
    mutability: Mutability,
    elem: &Ty,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [arg] = args else { return Err(signature_mismatch()) };
    let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
    let dst_ok = matches!(dst_ty, Ty::RawPtr { mutability: m, pointee }
        if *m == mutability && pointee.structural_eq(elem));
    if s.mutability != mutability
        || !elem.structural_eq(s.elem)
        || !dst_ok
        || !(is_sized_no_ref_v2(elem) || is_data_ty_v2(elem))
        || s.ptr.width != IntWidth::Isize
    {
        return Err(signature_mismatch());
    }
    check_slice(mem, endian, mutability, elem, s.ptr, s.len)?;
    returned(Val::Ptr(s.ptr))
}

/// The index type of `Range<T>` or `RangeInclusive<T>` over an integer `T`
/// (`rangeIndexTy?`). The fields are start, end and, for an inclusive range,
/// the exhausted flag.
fn range_index(ty: &Ty) -> Option<IntTy> {
    match ty {
        Ty::Range { elem } if elem.is_usize() => {
            Some(IntTy { width: IntWidth::Isize, signed: false })
        }
        Ty::Struct(sty) => match sty.fields.as_slice() {
            [Ty::Int(lo), Ty::Int(hi)] | [Ty::Int(lo), Ty::Int(hi), Ty::Bool] if lo == hi => {
                Some(*lo)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The index type of a range, or of the `Rev` of one (`rangeIterIndexTy?`).
fn range_iter_index(ty: &Ty) -> Option<IntTy> {
    match ty {
        Ty::Struct(sty) if sty.fields.len() == 1 => range_index(&sty.fields[0]),
        _ => range_index(ty),
    }
}

/// `rangeRank`: the number of values of the index type below `v`. Flipping the
/// sign bit of a signed integer keeps the order and makes `MIN` rank 0.
fn range_rank(v: ScalarVal) -> u128 {
    let sign = if v.signed { 1 << (v.width.bits() - 1) } else { 0 };
    v.truncated_bits() ^ sign
}

/// `rangeIndexAt`: the value of the index type with the given rank.
fn range_index_at(IntTy { width, signed }: IntTy, rank: u128) -> Val {
    let sign = if signed { 1 << (width.bits() - 1) } else { 0 };
    Val::Scalar(ScalarVal::new(width, signed, rank ^ sign))
}

/// `sortKeyRankV2`: the integer at the field path `path` of `val`, as a rank in
/// the order of its type.
fn sort_key_rank(path: &[u64], ty: &Ty, val: &Val) -> Option<u128> {
    match (path, ty, val) {
        ([], Ty::Int(int), Val::Scalar(v)) if (v.width, v.signed) == (int.width, int.signed) => {
            Some(range_rank(*v))
        }
        ([index, rest @ ..], Ty::Struct(sty), Val::Tuple(vals)) => {
            let index = usize::try_from(*index).ok()?;
            sort_key_rank(rest, sty.fields.get(index)?, vals.get(index)?)
        }
        _ => None,
    }
}

/// `execSliceSortByKey`: sort the elements of `s` by their keys. The order of
/// two different elements with equal keys is unspecified, and so are the bytes
/// of an element that a typed copy does not keep. Both are refused, and so is
/// an element without a valid value.
fn exec_sort_by_key(
    mem: &mut MemoryState,
    endian: TargetEndian,
    path: &[u64],
    s: &SliceArg<'_>,
) -> Result<(), FaultDetail> {
    let no_key = || FaultDetail::unsupported("sorted element has no integer at the key path");
    let lay = layout_of_ty(s.elem, true).ok_or_else(no_key)?;
    if s.len < 2 {
        return Ok(());
    }
    // Only a valid slice of zero-sized elements may have no allocation, and
    // there is no integer in one.
    let Some(alloc_id) = s.ptr.alloc_id.filter(|_| lay.size > 0) else {
        return Err(no_key());
    };
    let place = MemPlace { alloc_id, offset: s.ptr.offset_bytes };
    let bytes = mem.read_bytes(place, s.len * lay.size, lay.align_log2)?;
    let mut entries = Vec::new();
    for stored in bytes.chunks_exact(lay.size as usize) {
        let Ok(Some(val)) = decode_val(endian, s.elem, stored, true) else {
            return Err(FaultDetail::unsupported("sort of an element without a valid value"));
        };
        let rank = sort_key_rank(path, s.elem, &val).ok_or_else(no_key)?;
        if encode_val(endian, s.elem, &val, true).ok().as_deref() != Some(stored) {
            return Err(FaultDetail::unsupported(
                "sort of an element with other bytes than its value",
            ));
        }
        entries.push((rank, stored.to_vec()));
    }
    entries.sort_by_key(|(rank, _)| *rank);
    if entries.windows(2).any(|w| w[0].0 == w[1].0 && w[0].1 != w[1].1) {
        return Err(FaultDetail::unsupported("sort of different elements with equal keys"));
    }
    let sorted: Vec<_> = entries.into_iter().flat_map(|(_, stored)| stored).collect();
    mem.write_bytes(place, lay.align_log2, &sorted)
}

/// The iterator behind a receiver `&ty` or `&mut ty` (`execIteratorNext`): its
/// place and value.
pub(super) fn load_receiver(
    mem: &MemoryState,
    moved: &MoveTracker<'_>,
    endian: TargetEndian,
    mutability: Mutability,
    ty: &Ty,
    ptr: &Val,
) -> Result<(MemPlace, Val), FaultDetail> {
    ref_valid_in_mem(mem, endian, mutability, ty, ptr)?;
    let (Some(lay), Val::Ptr(PtrVal { alloc_id: Some(alloc_id), offset_bytes, .. })) =
        (layout_of_ty(ty, true), ptr)
    else {
        return Err(signature_mismatch());
    };
    let place = MemPlace { alloc_id: *alloc_id, offset: *offset_bytes };
    let val = load_indirect(mem, endian, ty, place, true)?.ok_or_else(|| {
        FaultDetail::undefined_classified(
            moved.as_view().uninit_deref(place, lay.size),
            "a call on an uninitialized iterator",
        )
    })?;
    Ok((place, val))
}

fn exec_range_next(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [(Ty::Ref { mutability: Mutability::Mut, pointee: ty }, ptr)] = args else {
        return Err(signature_mismatch());
    };
    let index = range_iter_index(ty)
        .filter(|i| matches!(dst_ty, Ty::Option { elem } if **elem == Ty::Int(*i)))
        .ok_or_else(signature_mismatch)?;
    let (place, val) = load_receiver(mem, moved, endian, Mutability::Mut, ty, ptr)?;
    // `Rev` holds the range in its only field.
    let (range_ty, range_off, range, reverse) = match (ty.as_ref(), &val) {
        (Ty::Struct(sty), Val::Tuple(vs)) if sty.fields.len() == 1 && vs.len() == 1 => {
            let off = sty.layout.field_offsets.first().copied().ok_or_else(signature_mismatch)?;
            (&sty.fields[0], off as u64, &vs[0], true)
        }
        _ => (ty.as_ref(), 0, &val, false),
    };
    let (lo, hi, inclusive, exhausted, offsets) = match (range_ty, range) {
        (Ty::Range { .. }, Val::Range { start, end }) => (
            u128::from(*start),
            u128::from(*end),
            false,
            false,
            [0, TargetLayout::current().words(1).size, 0],
        ),
        (Ty::Struct(sty), Val::Tuple(vs)) => {
            match (vs.as_slice(), sty.layout.field_offsets.as_slice()) {
                ([Val::Scalar(lo), Val::Scalar(hi)], [a, b]) => {
                    (range_rank(*lo), range_rank(*hi), false, false, [*a as u64, *b as u64, 0])
                }
                ([Val::Scalar(lo), Val::Scalar(hi), Val::Bool(done)], [a, b, flag]) => (
                    range_rank(*lo),
                    range_rank(*hi),
                    true,
                    *done,
                    [*a as u64, *b as u64, *flag as u64],
                ),
                _ => return Err(signature_mismatch()),
            }
        }
        _ => return Err(signature_mismatch()),
    };
    // `rangeIteratorStep`: the item, and the one field that `next` writes.
    let (item, field, new) = if exhausted {
        return returned(Val::OptionVal(None));
    } else if lo < hi {
        if reverse {
            (if inclusive { hi } else { hi - 1 }, 1, range_index_at(index, hi - 1))
        } else {
            (lo, 0, range_index_at(index, lo + 1))
        }
    } else if inclusive && lo == hi {
        (lo, 2, Val::Bool(true))
    } else {
        return returned(Val::OptionVal(None));
    };
    let field_ty = match field {
        2 => Ty::Bool,
        _ => Ty::Int(index),
    };
    let field_place =
        MemPlace { alloc_id: place.alloc_id, offset: place.offset + range_off + offsets[field] };
    store_indirect_tracked(mem, moved, endian, &field_ty, field_place, &new, true)?;
    returned(some(range_index_at(index, item)))
}

/// `sliceIteratorItem`: the type that `next` yields for each iterator state.
fn slice_iterator_item(sty: &StructTy) -> Option<Ty> {
    let elem_ref = |f: &Ty| {
        let (mutability, elem) = slice_ref(f)?;
        Some(Ty::Ref { mutability, pointee: Box::new(elem.clone()) })
    };
    let pair = |x: Ty, y: Ty| Ty::Tuple { fields: vec![x, y] };
    match sty.fields.as_slice() {
        [s] => elem_ref(s),
        [s, Ty::NonZero(IntTy::USIZE)] => Some(s.clone()),
        [s, n] if n.is_usize() => Some(pair(n.clone(), elem_ref(s)?)),
        [s, t] | [s, t, Ty::Int(IntTy::USIZE), Ty::Int(IntTy::USIZE)] => {
            Some(pair(elem_ref(s)?, elem_ref(t)?))
        }
        [s, w, Ty::Unit] if w.is_usize() => {
            slice_ref(s).filter(|(m, _)| *m == Mutability::Shared).map(|_| s.clone())
        }
        [s, w, n] if w.is_usize() && n.is_usize() => slice_ref(s)
            .filter(|(m, _)| *m == Mutability::Shared)
            .map(|_| pair(n.clone(), s.clone())),
        [s, t, u] => Some(pair(pair(elem_ref(s)?, elem_ref(t)?), elem_ref(u)?)),
        _ => None,
    }
}

/// Split `width` elements off the front of a cursor (`sliceIteratorTake`):
/// the pointer to them, and the remaining cursor. `None` means that the
/// cursor holds fewer.
pub(super) fn take_front(
    mem: &MemoryState,
    cursor_ty: &Ty,
    cursor: &Val,
    width: u64,
) -> Result<Option<(PtrVal, Val)>, FaultDetail> {
    let (Some((_, elem)), Val::SlicePtr { ptr, len }) = (slice_ref(cursor_ty), cursor) else {
        return Err(signature_mismatch());
    };
    let size = elem_size(elem)?;
    if width == 0 || width > *len {
        return Ok(None);
    }
    let tail = ptr_add_in_mem(mem, size, *ptr, width)?;
    Ok(Some((*ptr, Val::SlicePtr { ptr: tail, len: len - width })))
}

/// The checks of the slice iterator `val` of type `ty` behind `receiver`
/// (`sliceCursorValid`). A step has a fault of its own if one fails.
pub(super) fn check_cursor(
    mem: &MemoryState,
    endian: TargetEndian,
    receiver: &(Ty, Val),
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    refs_valid_in_mem(mem, endian, ty, val)?;
    let (receiver_ty, ptr) = receiver.clone();
    if !values_disjoint(mem, endian, &[receiver_ty, ty.clone()], &[ptr, val.clone()]) {
        return Err(FaultDetail::undefined("a slice iterator whose references overlap"));
    }
    Ok(())
}

fn exec_slice_next(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let [(Ty::Ref { mutability: Mutability::Mut, pointee: ty }, ptr)] = args else {
        return Err(signature_mismatch());
    };
    let Ty::Struct(sty) = ty.as_ref() else { return Err(signature_mismatch()) };
    let buffer = crate::value::is_buffer_cursor(ty);
    let item_ty = if buffer {
        match sty.fields.as_slice() {
            [s] | [s, Ty::Int(IntTy::USIZE)] => slice_ref(s)
                .map(|(mutability, e)| Ty::Ref { mutability, pointee: Box::new(e.clone()) }),
            _ => None,
        }
    } else {
        slice_iterator_item(sty)
            .filter(|_| is_slice_iterator_state(ty) || crate::value::is_record_cursor(ty))
    };
    let dst_ok = matches!((dst_ty, &item_ty), (Ty::Option { elem }, Some(item))
        if elem.structural_eq(item));
    if !dst_ok {
        return Err(signature_mismatch());
    }
    let (place, val) = load_receiver(mem, moved, endian, Mutability::Mut, ty, ptr)?;
    check_cursor(mem, endian, &args[0], ty, &val)
        .map_err(|err| iterator_fault(mem, endian, ty, &val, err))?;
    let Val::Tuple(vals) = &val else { return Err(signature_mismatch()) };
    let mut next = vals.clone();
    let incremented = |count: &Val| {
        let Val::Scalar(count) = count else { return Err(signature_mismatch()) };
        (count.truncated_bits() as u64)
            .checked_add(1)
            .filter(|next| *next <= TargetLayout::current().usize_max())
            .map(Val::usize_val)
            .ok_or_else(|| FaultDetail::unsupported("enumerate count exceeds usize"))
    };
    let item = match (sty.fields.as_slice(), vals.as_slice()) {
        // Take decrements the limit before asking for an item. Even a
        // failed read at the end of the slice consumes one unit.
        ([s_ty, n_ty], [s, n @ Val::Scalar(limit)]) if buffer => {
            if !check_val(n, n_ty, true) {
                return Err(FaultDetail::undefined("invalid take limit"));
            }
            let remaining = limit.truncated_bits() as u64;
            if remaining == 0 {
                return returned(Val::OptionVal(None));
            }
            next[1] = Val::usize_val(remaining - 1);
            let Some((head, tail)) = take_front(mem, s_ty, s, 1)? else {
                store_indirect_tracked(mem, moved, endian, ty, place, &Val::Tuple(next), true)?;
                return returned(Val::OptionVal(None));
            };
            next[0] = tail;
            Val::Ptr(head)
        }
        // Each window keeps its full width, but the cursor advances by
        // only one element. A short suffix yields no more windows.
        ([s_ty, width @ Ty::NonZero(IntTy::USIZE)], [s @ Val::SlicePtr { ptr, len }, w]) => {
            if !check_val(w, width, true) {
                return Err(FaultDetail::undefined("invalid window width"));
            }
            let Val::Scalar(n) = w else { return Err(signature_mismatch()) };
            let size = n.truncated_bits() as u64;
            if size > *len {
                return returned(Val::OptionVal(None));
            }
            let Some((_, tail)) = take_front(mem, s_ty, s, 1)? else {
                return Err(signature_mismatch());
            };
            next[0] = tail;
            Val::SlicePtr { ptr: *ptr, len: size }
        }
        // The specialized Zip retains the two original slices. Only the
        // index advances, bounded by the shorter slice at construction.
        ([view, _, _, _], [a, b, Val::Scalar(i), Val::Scalar(n)])
            if crate::value::is_path_zip(ty) =>
        {
            if i.bits >= n.bits {
                return returned(Val::OptionVal(None));
            }
            let (_, elem) = slice_ref(view).ok_or_else(signature_mismatch)?;
            let stride = elem_size(elem)?;
            let at = |v: &Val| {
                let Val::SlicePtr { ptr, len } = v else { return Err(signature_mismatch()) };
                if i.bits >= u128::from(*len) {
                    return Err(FaultDetail::undefined("path zip index exceeds a source slice"));
                }
                Ok(Val::Ptr(ptr_add_in_mem(mem, stride, *ptr, i.bits as u64)?))
            };
            next[2] = incremented(&vals[2])?;
            Val::Tuple(vec![at(a)?, at(b)?])
        }
        // `chunks_exact` yields a slice of `w` elements, and its `enumerate`
        // pairs that slice with the count.
        ([s_ty, w_ty, last_ty], [s, Val::Scalar(w), last])
            if w_ty.is_usize() && (*last_ty == Ty::Unit || last_ty.is_usize()) =>
        {
            let width = w.truncated_bits() as u64;
            let Some((head, tail)) = take_front(mem, s_ty, s, width)? else {
                return returned(Val::OptionVal(None));
            };
            next[0] = tail;
            let chunk = Val::SlicePtr { ptr: head, len: width };
            if last_ty.is_usize() {
                next[2] = incremented(last)?;
                Val::Tuple(vec![last.clone(), chunk])
            } else {
                chunk
            }
        }
        (field_tys, _) => {
            // One element of each cursor. All are read before any of them
            // decides that the iterator is finished, as in Lean.
            let mut heads: Vec<Option<Val>> = Vec::new();
            for (i, (field_ty, field)) in field_tys.iter().zip(vals).enumerate() {
                if field_ty.is_usize() {
                    continue;
                }
                heads.push(match take_front(mem, field_ty, field, 1)? {
                    Some((head, tail)) => {
                        next[i] = tail;
                        Some(Val::Ptr(head))
                    }
                    None => None,
                });
            }
            let Some(heads) = heads.into_iter().collect::<Option<Vec<Val>>>() else {
                return returned(Val::OptionVal(None));
            };
            let mut heads = heads.into_iter();
            match (heads.next(), heads.next(), heads.next()) {
                (Some(x), None, None) => match vals.as_slice() {
                    [_] => x,
                    [_, n] => {
                        next[1] = incremented(n)?;
                        Val::Tuple(vec![n.clone(), x])
                    }
                    _ => return Err(signature_mismatch()),
                },
                (Some(x), Some(y), None) => Val::Tuple(vec![x, y]),
                (Some(x), Some(y), Some(z)) => Val::Tuple(vec![Val::Tuple(vec![x, y]), z]),
                _ => return Err(signature_mismatch()),
            }
        }
    };
    store_indirect_tracked(mem, moved, endian, ty, place, &Val::Tuple(next), true)?;
    returned(some(item))
}

fn vec_view(
    mem: &MemoryState,
    endian: TargetEndian,
    arg: &(Ty, Val),
) -> Result<(Ty, Val), FaultDetail> {
    let Some(buf @ Ty::Vec { elem }) = crate::value::shared_pointee(&arg.0) else {
        return Err(signature_mismatch());
    };
    let Val::Vec { ptr, len, .. } =
        super::cells_v2::load_pointee(mem, endian, Mutability::Shared, buf, &arg.1)?
    else {
        return Err(signature_mismatch());
    };
    let view = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: elem.clone() }),
    };
    Ok((view, Val::SlicePtr { ptr, len }))
}

/// `execSliceIterator`'s constructors and adaptors.
fn exec_make_iterator(
    mem: &MemoryState,
    endian: TargetEndian,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
) -> OpResult {
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    // The cursors of an iterator argument with exactly `n` fields.
    let state = |(ty, val): &(Ty, Val), n: usize| match (ty, val) {
        (Ty::Struct(sty), Val::Tuple(vs))
            if sty.fields.len() == n && vs.len() == n && is_slice_iterator_state(ty) =>
        {
            Some((sty.fields.clone(), vs.clone()))
        }
        _ => None,
    };
    let (mut fields, mut vals): (Vec<Ty>, Vec<Val>);
    match (op, args) {
        (CoreCallOp::SliceIter, [arg])
            if matches!(crate::value::shared_pointee(&arg.0), Some(Ty::Vec { .. })) =>
        {
            if !crate::value::is_record_cursor(dst_ty) {
                return Err(signature_mismatch());
            }
            let (view, slice) = vec_view(mem, endian, arg)?;
            (fields, vals) = (vec![view], vec![slice]);
        }
        (CoreCallOp::SliceIter, [(ty, s)]) => {
            (fields, vals) = (vec![ty.clone()], vec![s.clone()]);
        }
        (CoreCallOp::SliceTake, [(ty @ Ty::Struct(src), Val::Tuple(vs)), (count, n)])
            if count.is_usize()
                && crate::value::is_buffer_cursor(ty)
                && crate::value::is_buffer_cursor(dst_ty)
                && src.fields.len() == 1
                && vs.len() == 1 =>
        {
            fields = vec![src.fields[0].clone(), usize_ty];
            vals = vec![vs[0].clone(), n.clone()];
        }
        (
            CoreCallOp::SliceTakeWhile,
            [(ty @ Ty::Struct(src), Val::Tuple(vs)), (f, Val::Tuple(env))],
        ) if env.is_empty()
            && crate::value::is_byte_zip(ty)
            && crate::value::is_prefix_cursor(dst_ty)
            && vs.len() == 2 =>
        {
            fields = src.fields.clone();
            fields.push(f.clone());
            vals = vs.clone();
            vals.push(Val::Tuple(vec![]));
        }
        (CoreCallOp::SliceWindows, [view, width]) => {
            let s = shared_slice_arg(core::slice::from_ref(view)).ok_or_else(signature_mismatch)?;
            if !s.elem.is_usize() {
                return Err(signature_mismatch());
            }
            let n = int_arg(width, IntTy::USIZE)?;
            check_slice(mem, endian, Mutability::Shared, s.elem, s.ptr, s.len)?;
            if n.bits == 0 {
                return Ok(CoreCallValue::Panicked("window size must be non-zero"));
            }
            fields = vec![view.0.clone(), Ty::NonZero(IntTy::USIZE)];
            vals = vec![view.1.clone(), width.1.clone()];
        }
        (CoreCallOp::SliceChunksExact, [(ty, s), (w_ty, w @ Val::Scalar(_))])
            if w_ty.is_usize() =>
        {
            fields = vec![ty.clone(), usize_ty, Ty::Unit];
            vals = vec![s.clone(), w.clone(), Val::Unit];
        }
        (CoreCallOp::SliceIntoIter, [(ty, val)]) => {
            if !(is_slice_iterator_state(ty)
                || crate::value::is_buffer_cursor(ty)
                || crate::value::is_record_cursor(ty)
                || crate::value::is_child_chain(ty, true))
                || !ty.structural_eq(dst_ty)
            {
                return Err(signature_mismatch());
            }
            check_payload_valid(mem, endian, ty, val)?;
            return returned(val.clone());
        }
        (CoreCallOp::SliceEnumerate, [iter]) => {
            // The count replaces the `()` of a `chunks_exact` state.
            let chunks = || {
                state(iter, 3).filter(|(fields, _)| fields[2] == Ty::Unit).map(
                    |(mut fields, mut vals)| {
                        fields.pop();
                        vals.pop();
                        (fields, vals)
                    },
                )
            };
            (fields, vals) = state(iter, 1).or_else(chunks).ok_or_else(signature_mismatch)?;
            fields.push(usize_ty);
            vals.push(Val::usize_val(0));
        }
        (CoreCallOp::SliceZip, [(it @ Ty::Struct(s), Val::Tuple(xs)), arg])
            if crate::value::is_path_zip(dst_ty) =>
        {
            let ([t], [left @ Val::SlicePtr { len: a, .. }]) = (s.fields.as_slice(), xs.as_slice())
            else {
                return Err(signature_mismatch());
            };
            let (view, right) = vec_view(mem, endian, arg)?;
            let Val::SlicePtr { len: b, .. } = right else { return Err(signature_mismatch()) };
            if !crate::value::is_record_cursor(it) || !t.structural_eq(&view) {
                return Err(signature_mismatch());
            }
            fields = vec![t.clone(), view, usize_ty.clone(), usize_ty];
            vals = vec![left.clone(), right, Val::usize_val(0), Val::usize_val((*a).min(b))];
        }
        (CoreCallOp::SliceZip, [left, right]) => {
            // `(iter, iter)` is also a two-cursor state, so the left side
            // must not be an `enumerate` or `chunks_exact` state.
            (fields, vals) =
                state(left, 1).or_else(|| state(left, 2)).ok_or_else(signature_mismatch)?;
            if !fields.iter().all(|f| slice_ref(f).is_some()) {
                return Err(signature_mismatch());
            }
            match state(right, 1) {
                Some((right_fields, right_vals)) => {
                    fields.extend(right_fields);
                    vals.extend(right_vals);
                }
                None if slice_ref(&right.0).is_some() => {
                    fields.push(right.0.clone());
                    vals.push(right.1.clone());
                }
                None => return Err(signature_mismatch()),
            }
        }
        _ => return Err(signature_mismatch()),
    }
    // `makeSliceIterator`.
    let dst_ok = matches!(dst_ty, Ty::Struct(sty) if sty.fields.len() == fields.len()
        && sty.fields.iter().zip(&fields).all(|(a, b)| a.structural_eq(b)));
    if !dst_ok
        || !(is_slice_iterator_state(dst_ty)
            || crate::value::is_record_cursor(dst_ty)
            || crate::value::is_buffer_cursor(dst_ty)
            || matches!(op, CoreCallOp::SliceTakeWhile) && crate::value::is_prefix_cursor(dst_ty))
    {
        return Err(signature_mismatch());
    }
    let zero_width = matches!(op, CoreCallOp::SliceChunksExact)
        && matches!(vals[1], Val::Scalar(w) if w.truncated_bits() == 0);
    let val = Val::Tuple(vals);
    if !check_val(&val, dst_ty, true) {
        let err = FaultDetail::undefined("slice iterator state disagrees with its type");
        return Err(iterator_fault(mem, endian, dst_ty, &val, err));
    }
    check_payload_valid(mem, endian, dst_ty, &val)?;
    if zero_width {
        return Ok(CoreCallValue::Panicked("chunks_exact chunk size is zero"));
    }
    returned(val)
}

/// `tryPayloadValidV2`.
pub(super) fn check_payload_valid(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    let is_disjoint = || values_disjoint(mem, endian, from_ref(ty), from_ref(val));
    refs_valid_in_mem(mem, endian, ty, val)
        .and_then(|()| match is_disjoint() {
            true => Ok(()),
            false => Err(FaultDetail::undefined("slice iterator references overlap")),
        })
        .map_err(|err| iterator_fault(mem, endian, ty, val, err))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ir::StructLayout,
        memory::Allocation,
        value::{AllocByte, FaultKind},
    };

    /// What a `Zip` of two `IterMut<Vec<u8>>` gives access to includes the
    /// buffers of the `Vec`s. The checks of the entry arguments keep every
    /// program from a buffer with two owners.
    #[test]
    fn the_items_of_an_iterator_own_disjoint_buffers() {
        let at =
            |alloc_id| PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize };
        let reference = |pointee: &Ty| Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(pointee.clone()),
        };
        let endian = TargetEndian::Little;
        let byte_vec = Ty::Vec { elem: Box::new(Ty::Int(IntTy::U8)) };
        let slice = reference(&Ty::Slice { elem: Box::new(byte_vec.clone()) });
        let zip = Ty::Struct(StructTy {
            layout: StructLayout { id: 1, size: 32, align_log2: 3, field_offsets: vec![0, 16] },
            fields: vec![slice.clone(), slice],
            lean_id: Some(StructTy::ITERATOR_IDS.start),
        });
        let slices = [1, 2].map(|alloc_id| Val::SlicePtr { ptr: at(alloc_id), len: 1 });
        let state = Val::Tuple(slices.to_vec());
        let receiver = (reference(&zip), Val::Ptr(at(5)));
        for (buffers, fits) in [([3, 4], true), ([3, 3], false)] {
            let vec = |alloc_id| {
                let vec = Val::Vec { ptr: at(alloc_id), cap: 1, len: 1 };
                encode_val(endian, &byte_vec, &vec, true).unwrap()
            };
            let byte = || vec![AllocByte::Init { byte: 7, prov: None }];
            let contents = [vec(buffers[0]), vec(buffers[1]), byte(), byte()];
            let allocations = contents.into_iter().zip(1..).map(|(bytes, alloc_id)| Allocation {
                alloc_id,
                align_log2: if bytes.len() == 1 { 0 } else { 3 },
                mutability: Mutability::Mut,
                bytes,
                live: true,
            });
            let mem = MemoryState::new(5, allocations.collect());
            assert_eq!(check_cursor(&mem, endian, &receiver, &zip, &state).is_ok(), fits);
            let fault = check_payload_valid(&mem, endian, &zip, &state).err();
            assert_eq!(fault.map(|f| f.kind), (!fits).then_some(FaultKind::Unsupported));
        }
    }
}
