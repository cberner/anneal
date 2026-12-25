// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `SliceOp`, `StructuralOp`, and `get_unchecked` by an index, matching
//! `Trusted.MirSemantics.{SliceContracts,StructuralContracts}` and
//! `execCoreCallOp`.

use alloc::{boxed::Box, vec};

use super::{
    CoreCallValue, MoveTracker,
    slices_v2::{OpResult, check_slice, elem_size, returned, signature_mismatch, slice_arg},
    store_indirect_tracked,
    vec_ops_v2::clone_val,
};
use crate::{
    ir::{BinOp, Mutability, SliceOp, StructuralOp, Ty},
    memory::{
        MAX_HOST_DECODE_NODES, MemPlace, MemoryState, TargetEndian, decode_val_with_budget,
        layout_of_ty, load_indirect_with_budget, ptr_add_in_mem, ref_valid_in_mem,
    },
    ops::eval_bin_op,
    value::{
        FaultDetail, OrderingVal, PtrVal, UbClass, Val, is_owned_data_ty_v2, is_sized_no_ref_v2,
    },
};

/// The value of type `ty` at the pointer `ptr`, which the caller has checked
/// to be valid. `budget` bounds the size of the values that one operation
/// decodes.
fn load(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
    budget: &mut u64,
) -> Result<Val, FaultDetail> {
    match ptr.alloc_id {
        None => decode_val_with_budget(endian, ty, &[], true, budget)?,
        Some(alloc_id) => {
            let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
            load_indirect_with_budget(mem, endian, ty, place, true, budget)?
        }
    }
    .ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::UninitMemoryRead,
            "library call reads uninitialized bytes",
        )
    })
}

/// `<[T]>::get_unchecked(usize)` and `<[T]>::get_unchecked_mut(usize)`.
pub(super) fn exec_get_unchecked_index(
    mem: &MemoryState,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let ([arg, (idx_ty, Val::Scalar(idx))], Ty::Ref { mutability: out_mut, pointee }) =
        (args, dst_ty)
    else {
        return Err(signature_mismatch());
    };
    let s = slice_arg(arg).ok_or_else(signature_mismatch)?;
    if !idx_ty.is_usize()
        || !(is_sized_no_ref_v2(s.elem) || is_owned_data_ty_v2(s.elem))
        || !pointee.structural_eq(s.elem)
    {
        return Err(signature_mismatch());
    }
    if s.mutability == Mutability::Shared && *out_mut == Mutability::Mut {
        return Err(FaultDetail::undefined("mutable element of a shared slice"));
    }
    check_slice(mem, endian, s.mutability, s.elem, s.ptr, s.len)?;
    let idx = idx.truncated_bits() as u64;
    if idx >= s.len {
        return Err(FaultDetail::undefined_classified(
            UbClass::SliceGetUncheckedOutOfBounds,
            "slice::get_unchecked index exceeds slice bounds",
        ));
    }
    returned(Val::Ptr(ptr_add_in_mem(mem, elem_size(s.elem)?, s.ptr, idx)?))
}

/// `execSliceOpOutcome`.
pub(super) fn exec_slice(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &SliceOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match op {
        SliceOp::Swap { elem } => {
            let [arg, (a_ty, Val::Scalar(a)), (b_ty, Val::Scalar(b))] = args else {
                return Err(signature_mismatch());
            };
            let s = slice_arg(arg)
                .filter(|s| s.mutability == Mutability::Mut)
                .ok_or_else(signature_mismatch)?;
            if !a_ty.is_usize()
                || !b_ty.is_usize()
                || *dst_ty != Ty::Unit
                || !elem.structural_eq(s.elem)
            {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Mut, elem, s.ptr, s.len)?;
            let (a, b) = (a.truncated_bits() as u64, b.truncated_bits() as u64);
            if a >= s.len || b >= s.len {
                return Ok(CoreCallValue::Panicked("slice swap index out of bounds"));
            }
            swap_elems(mem, moved, elem, s.ptr, a, b)?;
            returned(Val::Unit)
        }
        SliceOp::Reverse { elem } => {
            let [arg] = args else { return Err(signature_mismatch()) };
            let s = slice_arg(arg)
                .filter(|s| s.mutability == Mutability::Mut)
                .ok_or_else(signature_mismatch)?;
            if *dst_ty != Ty::Unit || !elem.structural_eq(s.elem) {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Mut, elem, s.ptr, s.len)?;
            let size = elem_size(elem)?;
            let Some(alloc_id) = s.ptr.alloc_id.filter(|_| size != 0) else {
                return returned(Val::Unit);
            };
            for i in 0..s.len / 2 {
                let place = |i| MemPlace { alloc_id, offset: s.ptr.offset_bytes + i * size };
                let (a, b) = (place(i), place(s.len - 1 - i));
                // `mem::swap` makes typed copies, which lose the padding.
                let read = |place: MemPlace| {
                    let ptr = PtrVal { offset_bytes: place.offset, ..s.ptr };
                    load(mem, endian, elem, ptr, &mut { MAX_HOST_DECODE_NODES })
                };
                let (x, y) = (read(a)?, read(b)?);
                store_indirect_tracked(mem, moved, endian, elem, a, &y, true)?;
                store_indirect_tracked(mem, moved, endian, elem, b, &x, true)?;
            }
            returned(Val::Unit)
        }
        SliceOp::BinarySearch(int) => {
            let elem = Ty::Int(*int);
            let [arg, (Ty::Ref { mutability: Mutability::Shared, pointee }, Val::Ptr(x_ptr))] =
                args
            else {
                return Err(signature_mismatch());
            };
            let s = slice_arg(arg)
                .filter(|s| s.mutability == Mutability::Shared)
                .ok_or_else(signature_mismatch)?;
            // `Result<usize, usize>`.
            let dst_ok = matches!(dst_ty, Ty::AdtEnum(aty)
                if matches!(aty.variants.as_slice(), [Ty::Struct(ok), Ty::Struct(err)]
                    if matches!(ok.fields.as_slice(), [t] if t.is_usize())
                        && matches!(err.fields.as_slice(), [t] if t.is_usize())));
            if !elem.structural_eq(s.elem) || !elem.structural_eq(pointee) || !dst_ok {
                return Err(signature_mismatch());
            }
            check_slice(mem, endian, Mutability::Shared, &elem, s.ptr, s.len)?;
            let x = load_int_ref(mem, endian, &elem, *x_ptr)?;
            let (found, idx) = binary_search(mem, endian, &elem, s.ptr, s.len, &x)?;
            returned(Val::AdtVal {
                variant: usize::from(!found),
                payload: Box::new(Val::Tuple(vec![Val::usize_val(idx)])),
            })
        }
    }
}

/// `ptr::swap` of elements `a` and `b`, which are in bounds.
fn swap_elems(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    elem: &Ty,
    ptr: PtrVal,
    a: u64,
    b: u64,
) -> Result<(), FaultDetail> {
    let lay = layout_of_ty(elem, true).ok_or_else(signature_mismatch)?;
    let Some(alloc_id) = ptr.alloc_id.filter(|_| lay.size != 0) else {
        return Ok(());
    };
    let place = |i: u64| MemPlace { alloc_id, offset: ptr.offset_bytes + i * lay.size };
    let a_bytes = mem.read_bytes(place(a), lay.size, lay.align_log2)?;
    let b_bytes = mem.read_bytes(place(b), lay.size, lay.align_log2)?;
    mem.write_bytes(place(a), lay.align_log2, &b_bytes)?;
    mem.write_bytes(place(b), lay.align_log2, &a_bytes)?;
    moved.clear_bytes_span(place(a), lay.size);
    moved.clear_bytes_span(place(b), lay.size);
    Ok(())
}

/// `loadIntRefV2`.
fn load_int_ref(
    mem: &MemoryState,
    endian: TargetEndian,
    int: &Ty,
    ptr: PtrVal,
) -> Result<Val, FaultDetail> {
    if ptr.alloc_id.is_none() {
        return Err(FaultDetail::undefined_classified(
            UbClass::NullOrNoProvPtrAccess,
            "integer reference without provenance",
        ));
    }
    load(mem, endian, int, ptr, &mut { MAX_HOST_DECODE_NODES })
}

fn cmp_ints(x: &Val, y: &Val) -> Result<OrderingVal, FaultDetail> {
    match eval_bin_op(BinOp::Cmp, x, y)? {
        Val::Ordering(ordering) => Ok(ordering),
        _ => Err(signature_mismatch()),
    }
}

/// `evalSliceBinarySearch` after its validity checks: whether `x` was found,
/// and the index in `Ok` or `Err`.
fn binary_search(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    ptr: PtrVal,
    len: u64,
    x: &Val,
) -> Result<(bool, u64), FaultDetail> {
    let size = elem_size(elem)?;
    let cmp = |idx: u64| {
        let elem_ptr = ptr_add_in_mem(mem, size, ptr, idx)?;
        cmp_ints(&load_int_ref(mem, endian, elem, elem_ptr)?, x)
    };
    if len == 0 {
        return Ok((false, 0));
    }
    let (mut rest, mut base) = (len, 0);
    while rest > 1 {
        let half = rest / 2;
        if cmp(base + half)? != OrderingVal::Greater {
            base += half;
        }
        rest -= half;
    }
    Ok(match cmp(base)? {
        OrderingVal::Equal => (true, base),
        OrderingVal::Less => (false, base + 1),
        OrderingVal::Greater => (false, base),
    })
}

/// `execStructuralOpOutcome`.
pub(super) fn exec_structural(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &StructuralOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let StructuralOp::Clone { ty, copies } = op;
    let [(Ty::Ref { mutability: Mutability::Shared, pointee }, Val::Ptr(p))] = args else {
        return Err(signature_mismatch());
    };
    if !pointee.structural_eq(ty) || !dst_ty.structural_eq(ty) {
        return Err(signature_mismatch());
    }
    let val = read_owned_ref(mem, endian, ty, *p, &mut { MAX_HOST_DECODE_NODES })?;
    returned(clone_val(mem, moved, endian, *copies, ty, &val)?)
}

/// `readOwnedRefV2`.
fn read_owned_ref(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
    budget: &mut u64,
) -> Result<Val, FaultDetail> {
    if ty.is_unsized() || !is_owned_data_ty_v2(ty) {
        return Err(signature_mismatch());
    }
    ref_valid_in_mem(mem, endian, Mutability::Shared, ty, &Val::Ptr(ptr))?;
    load(mem, endian, ty, ptr, budget)
}
