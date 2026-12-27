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
//!
//! `VecOp` and `BTreeSetOp` are in `vec_ops_v2`.

use alloc::{boxed::Box, vec, vec::Vec};

use super::{
    CoreCallValue, MoveTracker,
    slices_v2::{OpResult, check_slice, elem_size, returned, signature_mismatch, slice_arg},
    store_indirect_tracked,
    vec_ops_v2::clone_val,
};
use crate::{
    ir::{AdtEnumTy, BinOp, IntTy, Mutability, SliceOp, StructuralOp, Ty},
    memory::{
        MAX_HOST_DECODE_NODES, MemPlace, MemoryState, TargetEndian, decode_val_with_budget,
        layout_of_ty, load_indirect_with_budget, ptr_add_in_mem, read_elems, ref_valid_in_mem,
    },
    ops::eval_bin_op,
    value::{
        FaultDetail, OrderingVal, PtrVal, ScalarVal, UbClass, Val, is_owned_data_ty_v2,
        is_sized_no_ref_v2,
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
    let mut budget = MAX_HOST_DECODE_NODES;
    let mut compare = |mem: &MemoryState, ty: &Ty, args: &[(Ty, Val)]| {
        let [a, b] = args else { return Err(signature_mismatch()) };
        let a = read_cmp_arg(mem, endian, ty, a, &mut budget)?;
        let b = read_cmp_arg(mem, endian, ty, b, &mut budget)?;
        struct_cmp(mem, endian, ty, &a, &b)
    };
    match (op, dst_ty) {
        (StructuralOp::Clone { ty, copies }, _) => {
            let [(Ty::Ref { mutability: Mutability::Shared, pointee }, Val::Ptr(p))] = args else {
                return Err(signature_mismatch());
            };
            if !pointee.structural_eq(ty) || !dst_ty.structural_eq(ty) {
                return Err(signature_mismatch());
            }
            let val = read_owned_ref(mem, endian, ty, *p, &mut budget)?;
            returned(clone_val(mem, moved, endian, *copies, ty, &val)?)
        }
        (StructuralOp::Eq { ty, is_ne }, Ty::Bool) => {
            returned(Val::Bool((compare(mem, ty, args)? == OrderingVal::Equal) != *is_ne))
        }
        (StructuralOp::Cmp { ty }, Ty::Ordering) => {
            returned(Val::Ordering(compare(mem, ty, args)?))
        }
        _ => Err(signature_mismatch()),
    }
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

/// `readCmpArgV2`.
fn read_cmp_arg(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    arg: &(Ty, Val),
    budget: &mut u64,
) -> Result<Val, FaultDetail> {
    let (Ty::Ref { mutability: Mutability::Shared, pointee }, val) = arg else {
        return Err(signature_mismatch());
    };
    let inner;
    let reference = match (pointee.as_ref(), val) {
        (Ty::Ref { mutability: Mutability::Shared, pointee: t }, Val::Ptr(p))
            if t.structural_eq(ty) =>
        {
            ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, val)?;
            inner = load(mem, endian, pointee, *p, budget)?;
            &inner
        }
        (t, _) if t.structural_eq(ty) => val,
        _ => return Err(signature_mismatch()),
    };
    match (ty, reference) {
        (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => {
            check_slice(mem, endian, Mutability::Shared, elem, *ptr, *len)?;
            let size = elem_size(elem)?;
            let elems = (0..*len)
                .map(|i| load(mem, endian, elem, ptr_add_in_mem(mem, size, *ptr, i)?, budget));
            Ok(Val::Array(elems.collect::<Result<Vec<Val>, FaultDetail>>()?))
        }
        (_, Val::Ptr(p)) => read_owned_ref(mem, endian, ty, *p, budget),
        _ => Err(signature_mismatch()),
    }
}

/// `structCmpV2`.
pub(super) fn struct_cmp(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    x: &Val,
    y: &Val,
) -> Result<OrderingVal, FaultDetail> {
    let cmp = |ty: &Ty, x: &Val, y: &Val| struct_cmp(mem, endian, ty, x, y);
    // Lexicographically, as `cmpValsV2`.
    let elems = |ty: &Ty, xs: &[Val], ys: &[Val]| {
        for (x, y) in xs.iter().zip(ys) {
            let ordering = cmp(ty, x, y)?;
            if ordering != OrderingVal::Equal {
                return Ok(ordering);
            }
        }
        Ok(ordering_val(xs.len().cmp(&ys.len())))
    };
    let buffers = |elem: &Ty, x: (PtrVal, u64), y: (PtrVal, u64)| {
        let [xs, ys] = [x, y].map(|(ptr, len)| read_elems(mem, endian, elem, ptr, len));
        elems(elem, &xs?, &ys?)
    };
    let fields = |tys: &[Ty], xs: &[Val], ys: &[Val]| {
        if tys.len() != xs.len() || tys.len() != ys.len() {
            return Err(signature_mismatch());
        }
        for (ty, (x, y)) in tys.iter().zip(xs.iter().zip(ys)) {
            let ordering = cmp(ty, x, y)?;
            if ordering != OrderingVal::Equal {
                return Ok(ordering);
            }
        }
        Ok(OrderingVal::Equal)
    };
    match (ty, x, y) {
        (Ty::Int(_) | Ty::Char, _, _) => cmp_ints(x, y),
        (Ty::Bool, Val::Bool(x), Val::Bool(y)) => Ok(ordering_val(x.cmp(y))),
        (Ty::Unit, Val::Unit, Val::Unit) => Ok(OrderingVal::Equal),
        (Ty::Vec { elem }, Val::Vec { ptr: p, len: m, .. }, Val::Vec { ptr: q, len: n, .. }) => {
            buffers(elem, (*p, *m), (*q, *n))
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr: p, len: m }, Val::BoxPtr { ptr: q, len: n }) => {
            match (pointee.as_ref(), m, n) {
                (Ty::Slice { elem }, Some(m), Some(n)) => buffers(elem, (*p, *m), (*q, *n)),
                (pt, None, None) => buffers(pt, (*p, 1), (*q, 1)),
                _ => Err(signature_mismatch()),
            }
        }
        (Ty::Slice { elem } | Ty::Array { elem, .. }, Val::Array(xs), Val::Array(ys)) => {
            elems(elem, xs, ys)
        }
        (Ty::Tuple { fields: tys }, Val::Tuple(xs), Val::Tuple(ys)) => fields(tys, xs, ys),
        (Ty::Struct(sty), Val::Tuple(xs), Val::Tuple(ys)) => fields(&sty.fields, xs, ys),
        (Ty::Option { elem }, Val::OptionVal(x), Val::OptionVal(y)) => match (x, y) {
            (Some(x), Some(y)) => cmp(elem, x, y),
            (x, y) => Ok(ordering_val(x.is_some().cmp(&y.is_some()))),
        },
        (Ty::Enum(ety), Val::EnumVal { variant: i, .. }, Val::EnumVal { variant: j, .. }) => {
            cmp_variants(ety.discr(), &ety.discriminants, *i, *j)
        }
        (
            Ty::AdtEnum(aty),
            Val::AdtVal { variant: i, payload: x },
            Val::AdtVal { variant: j, payload: y },
        ) => {
            let AdtEnumTy { layout, variants, .. } = aty.as_ref();
            match cmp_variants(layout.discr, &layout.discriminants, *i, *j)? {
                OrderingVal::Equal => cmp(variants.get(*i).ok_or_else(signature_mismatch)?, x, y),
                ordering => Ok(ordering),
            }
        }
        _ => Err(signature_mismatch()),
    }
}

fn ordering_val(ordering: core::cmp::Ordering) -> OrderingVal {
    match ordering {
        core::cmp::Ordering::Less => OrderingVal::Less,
        core::cmp::Ordering::Equal => OrderingVal::Equal,
        core::cmp::Ordering::Greater => OrderingVal::Greater,
    }
}

/// `cmpVariantsV2`.
fn cmp_variants(
    discr: IntTy,
    discriminants: &[u128],
    i: usize,
    j: usize,
) -> Result<OrderingVal, FaultDetail> {
    let discriminant = |variant: usize| {
        let bits = *discriminants.get(variant).ok_or_else(signature_mismatch)?;
        Ok(Val::Scalar(ScalarVal::new(discr.width, discr.signed, bits)))
    };
    cmp_ints(&discriminant(i)?, &discriminant(j)?)
}
