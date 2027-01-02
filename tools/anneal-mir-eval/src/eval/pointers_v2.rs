// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Raw-pointer arithmetic, reads, writes and copies of Profile v2, matching
//! `Trusted.MirSemantics.{Memory, CoreContracts, Step.CoreDispatchV2}`. The
//! unaligned accesses are in the parent module.

use alloc::vec::Vec;

use super::{
    CoreCallValue, MoveTracker, check_zero_byte_copy_ptr,
    values_v2::{OpResult, int_arg, returned, signature_mismatch},
};
use crate::{
    ir::{CoreCallOp, IntTy, IntWidth, Mutability, Ty},
    memory::{
        LayoutData, MemPlace, MemoryState, TargetEndian, decode_val, encode_val, layout_of_ty,
        ptr_add_in_mem, span_fault,
    },
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, PtrVal, ScalarVal, UbClass, Val, check_val, has_provenance,
        is_sized_no_ref_v2, is_supported_pointee_v2, is_supported_v2_local_ty,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

const ISIZE: IntTy = IntTy { width: IntWidth::Isize, signed: true };

fn null_access(reason: &'static str) -> FaultDetail {
    FaultDetail::undefined_classified(UbClass::NullOrNoProvPtrAccess, reason)
}

/// Layout of a type that raw pointers may read, write and copy.
fn pointee_layout(ty: &Ty) -> Checked<LayoutData> {
    let admitted = !ty.is_unsized() && ty.as_overflow_pair().is_none();
    layout_of_ty(ty, true)
        .filter(|_| admitted && is_supported_pointee_v2(ty))
        .ok_or_else(signature_mismatch)
}

/// The thin pointer in an argument of type `*const ty` or `*mut ty`.
fn thin_arg(arg: &(Ty, Val), mutability: Mutability, ty: &Ty) -> Checked<PtrVal> {
    match arg {
        (Ty::RawPtr { mutability: m, pointee }, Val::Ptr(ptr))
            if *m == mutability
                && pointee.structural_eq(ty)
                && !ty.is_unsized()
                && ptr.width == IntWidth::Isize =>
        {
            Ok(*ptr)
        }
        _ => Err(signature_mismatch()),
    }
}

fn is_raw(ty: &Ty, mutability: Mutability, pointee: &Ty) -> bool {
    matches!(ty, Ty::RawPtr { mutability: m, pointee: p }
        if *m == mutability && p.structural_eq(pointee))
}

/// Move `ptr` back by `count` elements within its allocation
/// (`ptrSubInMem`).
fn ptr_sub_in_mem(mem: &MemoryState, elem_size: u64, ptr: PtrVal, count: u64) -> Checked<PtrVal> {
    let delta = u128::from(count) * u128::from(elem_size);
    let class = UbClass::PtrOffsetOverflowOrOob;
    let out = |reason| Err(FaultDetail::undefined_classified(class, reason));
    if delta >= u128::from(TargetLayout::current().isize_max_bytes()) {
        return out("pointer offset delta exceeds isize::MAX");
    }
    match ptr.alloc_id {
        None if delta == 0 => Ok(ptr),
        None => out("non-zero pointer offset on provenance-free pointer"),
        Some(aid) => match mem.find(aid) {
            Some(alloc)
                if alloc.live
                    && ptr.offset_bytes <= alloc.bytes.len() as u64
                    && delta <= u128::from(ptr.offset_bytes) =>
            {
                Ok(PtrVal { offset_bytes: ptr.offset_bytes - delta as u64, ..ptr })
            }
            alloc => Err(span_fault(
                alloc,
                ptr.offset_bytes,
                delta as u64,
                class,
                "pointer offset out of bounds or on dead allocation",
            )),
        },
    }
}

/// How far a pointer moves, in elements, and whether it must stay in bounds.
struct Offset {
    count: ScalarVal,
    backward: bool,
    wrapping: bool,
}

impl Offset {
    fn apply(&self, mem: &MemoryState, elem_size: u64, ptr: PtrVal) -> Checked<PtrVal> {
        if self.wrapping {
            // The count of a signed offset wraps like its two's complement
            // bits, and the address like the target's `usize` (`wrapAddrV2`).
            let delta = (self.count.bits as u64).wrapping_mul(elem_size);
            let moved = if self.backward {
                ptr.offset_bytes.wrapping_sub(delta)
            } else {
                ptr.offset_bytes.wrapping_add(delta)
            };
            let offset_bytes = moved & TargetLayout::current().usize_max();
            return Ok(PtrVal { offset_bytes, ..ptr });
        }
        let (backward, count) = if self.count.signed {
            let signed = self.count.to_signed_i128();
            (signed < 0, signed.unsigned_abs() as u64)
        } else {
            (self.backward, self.count.bits as u64)
        };
        if backward {
            ptr_sub_in_mem(mem, elem_size, ptr, count)
        } else {
            ptr_add_in_mem(mem, elem_size, ptr, count)
        }
    }
}

/// `ptr::{offset, sub, wrapping_*}` counting in elements, or in bytes for the
/// `byte_*` methods, which also move wide pointers
/// (`execPtrElemArith`, `execPtrByteArith`).
fn exec_arith(mem: &MemoryState, op: &CoreCallOp, args: &[(Ty, Val)], dst_ty: &Ty) -> OpResult {
    use CoreCallOp as Op;
    let (mutability, pointee, signed, backward, wrapping, in_bytes) = match op {
        Op::PtrOffset { mutability, pointee } => (mutability, pointee, true, false, false, false),
        Op::PtrSub { mutability, pointee } => (mutability, pointee, false, true, false, false),
        Op::PtrWrappingOffset { mutability, pointee } => {
            (mutability, pointee, true, false, true, false)
        }
        Op::PtrWrappingAdd { mutability, pointee } => {
            (mutability, pointee, false, false, true, false)
        }
        Op::PtrWrappingSub { mutability, pointee } => {
            (mutability, pointee, false, true, true, false)
        }
        Op::PtrByteOffset { mutability, pointee } => {
            (mutability, pointee, true, false, false, true)
        }
        Op::PtrByteAdd { mutability, pointee } => (mutability, pointee, false, false, false, true),
        Op::PtrByteSub { mutability, pointee } => (mutability, pointee, false, true, false, true),
        Op::PtrWrappingByteOffset { mutability, pointee } => {
            (mutability, pointee, true, false, true, true)
        }
        Op::PtrWrappingByteAdd { mutability, pointee } => {
            (mutability, pointee, false, false, true, true)
        }
        Op::PtrWrappingByteSub { mutability, pointee } => {
            (mutability, pointee, false, true, true, true)
        }
        _ => return Err(signature_mismatch()),
    };
    let [(ptr_ty, ptr), count] = args else { return Err(signature_mismatch()) };
    let count = int_arg(count, if signed { ISIZE } else { IntTy::USIZE })?;
    if !is_raw(ptr_ty, *mutability, pointee) || !dst_ty.structural_eq(ptr_ty) {
        return Err(signature_mismatch());
    }
    let elem_size = if in_bytes {
        if !is_supported_v2_local_ty(ptr_ty) {
            return Err(signature_mismatch());
        }
        1
    } else {
        layout_of_ty(pointee, true)
            .map(|lay| lay.size)
            .filter(|size| *size < TargetLayout::current().isize_max_bytes())
            .filter(|_| !pointee.is_unsized())
            .ok_or_else(signature_mismatch)?
    };
    let offset = Offset { count, backward, wrapping };
    match ptr {
        Val::Ptr(p) if !pointee.is_unsized() => {
            returned(Val::Ptr(offset.apply(mem, elem_size, *p)?))
        }
        Val::SlicePtr { ptr, len } if matches!(pointee, Ty::Slice { .. } | Ty::Str) => {
            returned(Val::SlicePtr { ptr: offset.apply(mem, elem_size, *ptr)?, len: *len })
        }
        _ => Err(signature_mismatch()),
    }
}

/// Bytes of the aligned `ty` at `ptr`. A stored pointer cannot be read as
/// plain data.
fn read_place(mem: &mut MemoryState, lay: LayoutData, ptr: PtrVal) -> Checked<Vec<AllocByte>> {
    if lay.size == 0 {
        check_zero_byte_copy_ptr(mem, false, lay.align_log2, ptr)?;
        return Ok(Vec::new());
    }
    let alloc_id = ptr.alloc_id.ok_or_else(|| null_access("read through a dangling pointer"))?;
    let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
    let bytes = mem.read_bytes(place, lay.size, lay.align_log2)?;
    if has_provenance(&bytes) {
        return Err(FaultDetail::unsupported("raw read of the bytes of a stored pointer"));
    }
    Ok(bytes)
}

fn write_place(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    lay: LayoutData,
    ptr: PtrVal,
    bytes: &[AllocByte],
) -> Checked {
    if bytes.is_empty() {
        return check_zero_byte_copy_ptr(mem, true, lay.align_log2, ptr);
    }
    let alloc_id = ptr.alloc_id.ok_or_else(|| null_access("write through a dangling pointer"))?;
    let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
    mem.write_bytes(place, lay.align_log2, bytes)?;
    moved.clear_bytes_span(place, bytes.len() as u64);
    Ok(())
}

/// `ptr::copy`, whose ranges may overlap (`execPtrCopy`).
fn copy_elems(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    elem: &Ty,
    src: PtrVal,
    dst: PtrVal,
    count: u64,
) -> OpResult {
    let lay = pointee_layout(elem)?;
    let limit = TargetLayout::current().isize_max_bytes();
    let Some(size) = count.checked_mul(lay.size).filter(|size| *size < limit) else {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "ptr::copy byte length exceeds isize::MAX",
        ));
    };
    let whole = LayoutData { size, align_log2: lay.align_log2 };
    if size != 0 && dst.alloc_id.is_none() {
        return Err(null_access("ptr::copy to a dangling pointer"));
    }
    let bytes = read_place(mem, whole, src)?;
    write_place(mem, moved, whole, dst, &bytes)?;
    returned(Val::Unit)
}

/// Evaluate one of the operations of this module.
pub(super) fn exec_pointer_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let ok_if = |ok: bool| if ok { Ok(()) } else { Err(signature_mismatch()) };
    match (op, args) {
        (CoreCallOp::PtrNull { mutability, pointee }, []) => {
            ok_if(
                is_raw(dst_ty, *mutability, pointee)
                    && !pointee.is_unsized()
                    && is_supported_pointee_v2(pointee),
            )?;
            returned(Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize }))
        }
        (CoreCallOp::PtrSliceFromRawParts { mutability, elem }, [ptr, len]) => {
            let slice = Ty::Slice { elem: elem.clone().into() };
            ok_if(is_raw(dst_ty, *mutability, &slice) && is_sized_no_ref_v2(elem))?;
            let ptr = thin_arg(ptr, *mutability, elem)?;
            returned(Val::SlicePtr { ptr, len: int_arg(len, IntTy::USIZE)?.bits as u64 })
        }
        (CoreCallOp::NonNullNewUnchecked { pointee }, [(ptr_ty, val)]) => {
            ok_if(
                is_raw(ptr_ty, Mutability::Mut, pointee)
                    && dst_ty.structural_eq(ptr_ty)
                    && is_supported_v2_local_ty(ptr_ty),
            )?;
            let ptr = match val {
                Val::Ptr(ptr) if !pointee.is_unsized() => ptr,
                Val::SlicePtr { ptr, .. } if matches!(pointee, Ty::Slice { .. } | Ty::Str) => ptr,
                _ => return Err(signature_mismatch()),
            };
            match ptr.alloc_id {
                None if ptr.offset_bytes == 0 => Err(FaultDetail::undefined_classified(
                    UbClass::InvalidMemoryValue,
                    "NonNull::new_unchecked of a null pointer",
                )),
                None => returned(val.clone()),
                // Whether a pointer outside its allocation is null depends on
                // its address.
                Some(aid) if mem.alloc_byte_len(aid).is_some_and(|len| ptr.offset_bytes <= len) => {
                    returned(val.clone())
                }
                Some(_) => Err(FaultDetail::unsupported("null check of an out-of-bounds pointer")),
            }
        }
        (CoreCallOp::PtrRead { mutability, ty }, [ptr]) => {
            ok_if(dst_ty.structural_eq(ty))?;
            let (lay, ptr) = (pointee_layout(ty)?, thin_arg(ptr, *mutability, ty)?);
            let bytes = read_place(mem, lay, ptr)?;
            let class = match ptr.alloc_id {
                Some(alloc_id) if lay.size > 0 => {
                    let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
                    moved.as_view().uninit_deref(place, lay.size)
                }
                _ => UbClass::InvalidMemoryValue,
            };
            decode_val(endian, ty, &bytes, true)?.map(CoreCallValue::Returned).ok_or_else(|| {
                FaultDetail::undefined_classified(class, "ptr::read of uninitialized bytes")
            })
        }
        (CoreCallOp::PtrWrite { ty }, [ptr, (val_ty, val)]) => {
            ok_if(*dst_ty == Ty::Unit && val_ty.structural_eq(ty) && check_val(val, ty, true))?;
            let (lay, ptr) = (pointee_layout(ty)?, thin_arg(ptr, Mutability::Mut, ty)?);
            let bytes = encode_val(endian, ty, val, true)?;
            write_place(mem, moved, lay, ptr, &bytes)?;
            returned(Val::Unit)
        }
        (CoreCallOp::PtrCopy { src_mutability, elem }, [src, dst, count]) => {
            ok_if(*dst_ty == Ty::Unit)?;
            let src = thin_arg(src, *src_mutability, elem)?;
            let dst = thin_arg(dst, Mutability::Mut, elem)?;
            let count = int_arg(count, IntTy::USIZE)?.bits as u64;
            copy_elems(mem, moved, elem, src, dst, count)
        }
        (CoreCallOp::PtrCopyFrom { elem }, [dst, src, count]) => {
            ok_if(*dst_ty == Ty::Unit)?;
            let src = thin_arg(src, Mutability::Shared, elem)?;
            let dst = thin_arg(dst, Mutability::Mut, elem)?;
            let count = int_arg(count, IntTy::USIZE)?.bits as u64;
            copy_elems(mem, moved, elem, src, dst, count)
        }
        (CoreCallOp::PtrSwap { ty }, [lhs, rhs]) => {
            ok_if(*dst_ty == Ty::Unit)?;
            let lay = pointee_layout(ty)?;
            let lhs = thin_arg(lhs, Mutability::Mut, ty)?;
            let rhs = thin_arg(rhs, Mutability::Mut, ty)?;
            let (lhs_bytes, rhs_bytes) = (read_place(mem, lay, lhs)?, read_place(mem, lay, rhs)?);
            write_place(mem, moved, lay, lhs, &rhs_bytes)?;
            write_place(mem, moved, lay, rhs, &lhs_bytes)?;
            returned(Val::Unit)
        }
        _ => exec_arith(mem, op, args, dst_ty),
    }
}
