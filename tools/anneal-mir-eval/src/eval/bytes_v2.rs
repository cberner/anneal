// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operations of Profile v2 on byte strings: comparisons of `&[u8]` and the
//! tests of an `Ordering`, `String`, `Cow<[u8]>`, and the `Bound`s of a range.
//! Matches `Trusted.MirSemantics.{CoreContracts, AllocContracts}`.

use alloc::{boxed::Box, vec, vec::Vec};
use core::cmp::Ordering;

use super::{
    CoreCallValue, MoveTracker,
    cells_v2::load_pointee,
    heap_v2::{copy_byte_vec, exec_heap_op_v2},
    values_v2::{OpResult, returned, signature_mismatch},
};
use crate::{
    ir::{BinOp, CoreCallOp, IntTy, Mutability, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, owned_valid, ptr_add_in_mem, read_key_enum,
        ref_valid_in_mem, slice_from_raw_parts_check, str_slice_utf8_in_mem,
    },
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, PtrVal, UbClass, Val, bound_payload, has_provenance,
        is_bound_input, is_byte_cow, is_byte_vec, is_shared_bytes, is_string,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

fn shared(pointee: Ty) -> Ty {
    Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) }
}

/// The value of the enum variant `variant` with the given field.
fn enum_val(variant: usize, field: Val) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(vec![field])) }
}

/// What the `core::cmp::Ordering` predicate of the comparison `op` says about
/// `order` (`orderingTestValue`).
fn test_ordering(op: BinOp, order: Ordering) -> Checked<bool> {
    Ok(match op {
        BinOp::Lt => order.is_lt(),
        BinOp::Le => order.is_le(),
        BinOp::Gt => order.is_gt(),
        BinOp::Ge => order.is_ge(),
        BinOp::Eq => order.is_eq(),
        BinOp::Ne => order.is_ne(),
        _ => return Err(signature_mismatch()),
    })
}

/// The slice behind an argument of a comparison: a `&[u8]`, or a `&&[u8]` if
/// `by_ref` (`byteCmpSlice`).
fn compared_slice(
    mem: &MemoryState,
    endian: TargetEndian,
    by_ref: bool,
    (ty, val): &(Ty, Val),
) -> Checked<(PtrVal, u64)> {
    let slice = match (by_ref, ty) {
        (true, Ty::Ref { mutability: Mutability::Shared, pointee }) if is_shared_bytes(pointee) => {
            load_pointee(mem, endian, Mutability::Shared, pointee, val)?
        }
        (false, Ty::Ref { pointee, .. }) if is_shared_bytes(ty) => {
            ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, val)?;
            val.clone()
        }
        _ => return Err(signature_mismatch()),
    };
    match slice {
        Val::SlicePtr { ptr, len } => Ok((ptr, len)),
        _ => Err(signature_mismatch()),
    }
}

/// Read the `len` bytes that a comparison looks at (`byteCmpRead`).
fn compared_bytes(mem: &MemoryState, ptr: PtrVal, len: u64) -> Checked<Vec<u8>> {
    if len == 0 {
        return Ok(Vec::new());
    }
    let undefined = |class, reason| FaultDetail::undefined_classified(class, reason);
    let alloc_id = ptr.alloc_id.ok_or_else(|| {
        undefined(UbClass::NullOrNoProvPtrAccess, "comparison through a dangling pointer")
    })?;
    let bytes = mem.read_bytes(MemPlace { alloc_id, offset: ptr.offset_bytes }, len, 0)?;
    if has_provenance(&bytes) {
        return Err(FaultDetail::unsupported("comparison of bytes that belong to a pointer"));
    }
    bytes
        .iter()
        .map(|byte| match byte {
            AllocByte::Init { byte, .. } => Ok(*byte),
            AllocByte::Uninit => {
                Err(undefined(UbClass::UninitMemoryRead, "comparison of uninitialized bytes"))
            }
        })
        .collect()
}

/// Compare two byte strings (`execByteCmp`). Equality looks at the lengths
/// first, and an ordering reads only the part that both have.
fn compare_slices(
    mem: &MemoryState,
    op: BinOp,
    (lhs, lhs_len): (PtrVal, u64),
    (rhs, rhs_len): (PtrVal, u64),
    dst_ty: &Ty,
) -> OpResult {
    let read = match op {
        BinOp::Eq | BinOp::Ne if lhs_len != rhs_len => 0,
        _ => lhs_len.min(rhs_len),
    };
    let order = compared_bytes(mem, lhs, read)?
        .cmp(&compared_bytes(mem, rhs, read)?)
        .then(lhs_len.cmp(&rhs_len));
    match (op, dst_ty) {
        (BinOp::Cmp, Ty::Ordering) => returned(Val::Ordering(order.into())),
        (_, Ty::Bool) => returned(Val::Bool(test_ordering(op, order)?)),
        _ => Err(signature_mismatch()),
    }
}

/// Fail unless `view` is a valid `&str` with UTF-8 text, which `String` relies
/// on (`validateStringView`).
fn check_text(mem: &MemoryState, endian: TargetEndian, view: &Val) -> Checked {
    let Val::SlicePtr { ptr, len } = view else { return Err(signature_mismatch()) };
    ref_valid_in_mem(mem, endian, Mutability::Shared, &Ty::Str, view)?;
    if str_slice_utf8_in_mem(mem, *ptr, *len) {
        Ok(())
    } else {
        Err(FaultDetail::undefined("String of bytes that are not valid UTF-8"))
    }
}

/// `Bound::as_ref` on the `Bound` of type `ty` at `ptr` (`borrowBoundV2`).
fn borrow_bound(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
    dst_ty: &Ty,
) -> OpResult {
    let (Some(input), Some(Ty::Ref { mutability: Mutability::Shared, pointee: output })) =
        (bound_payload(ty), bound_payload(dst_ty))
    else {
        return Err(signature_mismatch());
    };
    let (Ty::AdtEnum(aty), Val::Ptr(ptr)) = (ty, val) else { return Err(signature_mismatch()) };
    if !is_bound_input(input) || !input.structural_eq(output) {
        return Err(signature_mismatch());
    }
    let Val::AdtVal { variant, .. } = load_pointee(mem, endian, Mutability::Shared, ty, val)?
    else {
        return Err(signature_mismatch());
    };
    let Some(Ty::Struct(fields)) = aty.variants.get(variant) else {
        return Err(signature_mismatch());
    };
    let payload = match fields.layout.field_offsets.as_slice() {
        [] => Vec::new(),
        [offset] => {
            let field = Val::Ptr(ptr_add_in_mem(mem, 1, *ptr, *offset as u64)?);
            ref_valid_in_mem(mem, endian, Mutability::Shared, input, &field)?;
            vec![field]
        }
        _ => return Err(signature_mismatch()),
    };
    returned(Val::AdtVal { variant, payload: Box::new(Val::Tuple(payload)) })
}

/// Evaluate one of the operations of this module.
pub(super) fn exec_byte_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let ok_if = |ok: bool| if ok { Ok(()) } else { Err(signature_mismatch()) };
    // The new buffer of an operation that copies, inside the value it returns.
    let copied = |copy: OpResult, wrap: fn(Val) -> Val| {
        Ok(match copy? {
            CoreCallValue::Returned(vec) => CoreCallValue::Returned(wrap(vec)),
            panicked => panicked,
        })
    };
    let byte_vec = || Ty::Vec { elem: Box::new(Ty::Int(IntTy::U8)) };
    match (op, args) {
        (CoreCallOp::OrderingTest { op }, [(Ty::Ordering, Val::Ordering(order))]) => {
            ok_if(*dst_ty == Ty::Bool)?;
            returned(Val::Bool(test_ordering(*op, (*order).into())?))
        }
        (CoreCallOp::OrderingEq { is_ne }, [lhs, rhs]) => {
            ok_if([lhs, rhs].iter().all(|(ty, _)| *ty == shared(Ty::Ordering)))?;
            ok_if(*dst_ty == Ty::Bool)?;
            let load =
                |val: &Val| load_pointee(mem, endian, Mutability::Shared, &Ty::Ordering, val);
            returned(Val::Bool((load(&lhs.1)? == load(&rhs.1)?) != *is_ne))
        }
        (CoreCallOp::ByteSliceCmp { op, by_ref }, [lhs, rhs]) => {
            let lhs = compared_slice(mem, endian, *by_ref, lhs)?;
            let rhs = compared_slice(mem, endian, *by_ref, rhs)?;
            compare_slices(mem, *op, lhs, rhs, dst_ty)
        }
        (
            CoreCallOp::ArrayAsSlice,
            [(Ty::Ref { mutability: Mutability::Shared, pointee: array }, val @ Val::Ptr(ptr))],
        ) => {
            let Ty::Array { elem, len } = array.as_ref() else { return Err(signature_mismatch()) };
            let slice = Ty::Slice { elem: elem.clone() };
            ok_if(*len <= TargetLayout::current().usize_max())?;
            ok_if(dst_ty.structural_eq(&shared(slice.clone())))?;
            let view = Val::SlicePtr { ptr: *ptr, len: *len };
            ref_valid_in_mem(mem, endian, Mutability::Shared, array, val)?;
            ref_valid_in_mem(mem, endian, Mutability::Shared, &slice, &view)?;
            returned(view)
        }
        (CoreCallOp::BoundAsRef, [(Ty::Ref { mutability: Mutability::Shared, pointee }, val)]) => {
            borrow_bound(mem, endian, pointee, val, dst_ty)
        }
        // `&vec[..]` is the slice that `Vec::deref` returns.
        (
            CoreCallOp::VecIndexFull,
            [vec @ (Ty::Ref { pointee, .. }, _), (Ty::Struct(full), Val::Tuple(fields))],
        ) => {
            let layout = &full.layout;
            let is_full = (layout.size, layout.align_log2) == (0, 0)
                && layout.field_offsets.is_empty()
                && full.fields.is_empty()
                && fields.is_empty();
            ok_if(is_full && is_byte_vec(pointee))?;
            let vec = core::slice::from_ref(vec);
            exec_heap_op_v2(mem, moved, &CoreCallOp::VecDeref, vec, dst_ty, endian)
        }
        (
            CoreCallOp::StrToString,
            [
                (
                    Ty::Ref { mutability: Mutability::Shared, pointee },
                    text @ Val::SlicePtr { ptr, len },
                ),
            ],
        ) => {
            ok_if(**pointee == Ty::Str && is_string(dst_ty))?;
            check_text(mem, endian, text)?;
            copied(copy_byte_vec(mem, moved, *ptr, *len), |vec| Val::Tuple(vec![vec]))
        }
        // The one field of a `String` starts at offset 0.
        (CoreCallOp::StringAsStr, [(Ty::Ref { mutability: Mutability::Shared, pointee }, val)]) => {
            ok_if(is_string(pointee) && *dst_ty == shared(Ty::Str))?;
            let vec = [(shared(byte_vec()), val.clone())];
            let bytes = shared(Ty::Slice { elem: Box::new(Ty::Int(IntTy::U8)) });
            let view = exec_heap_op_v2(mem, moved, &CoreCallOp::VecDeref, &vec, &bytes, endian)?;
            if let CoreCallValue::Returned(text) = &view {
                check_text(mem, endian, text)?;
            }
            Ok(view)
        }
        (
            CoreCallOp::CowAsBytes | CoreCallOp::CowClone,
            [(Ty::Ref { mutability: Mutability::Shared, pointee: cow }, Val::Ptr(ptr))],
        ) => {
            let clones = matches!(op, CoreCallOp::CowClone);
            ok_if(is_byte_cow(cow))?;
            ok_if(if clones { dst_ty.structural_eq(cow) } else { is_shared_bytes(dst_ty) })?;
            let val = read_key_enum(mem, endian, cow, *ptr)?;
            let Val::AdtVal { payload, .. } = &val else { return Err(signature_mismatch()) };
            match payload.as_ref() {
                Val::Tuple(fields) => match fields.as_slice() {
                    [Val::SlicePtr { .. }] if clones => returned(val),
                    [view @ Val::SlicePtr { .. }] => returned(view.clone()),
                    [Val::Vec { ptr, len, .. }] if clones => {
                        copied(copy_byte_vec(mem, moved, *ptr, *len), |vec| enum_val(1, vec))
                    }
                    [Val::Vec { ptr, len, .. }] => returned(Val::SlicePtr { ptr: *ptr, len: *len }),
                    _ => Err(signature_mismatch()),
                },
                _ => Err(signature_mismatch()),
            }
        }
        (CoreCallOp::CowFromSlice, [(ty, view @ Val::SlicePtr { ptr, len })]) => {
            ok_if(is_shared_bytes(ty) && is_byte_cow(dst_ty))?;
            slice_from_raw_parts_check(mem, false, 1, 0, *ptr, *len)?;
            returned(enum_val(0, view.clone()))
        }
        (CoreCallOp::CowFromVec, [(ty, vec)]) => {
            ok_if(is_byte_vec(ty) && is_byte_cow(dst_ty))?;
            owned_valid(mem, endian, true, ty, vec)?;
            returned(enum_val(1, vec.clone()))
        }
        (CoreCallOp::CowIntoOwned, [(ty, Val::AdtVal { payload, .. })]) => {
            ok_if(is_byte_cow(ty) && is_byte_vec(dst_ty))?;
            let Val::Tuple(fields) = payload.as_ref() else { return Err(signature_mismatch()) };
            match fields.as_slice() {
                [Val::SlicePtr { ptr, len }] => copy_byte_vec(mem, moved, *ptr, *len),
                [vec @ Val::Vec { .. }] => {
                    owned_valid(mem, endian, true, dst_ty, vec)?;
                    returned(vec.clone())
                }
                _ => Err(signature_mismatch()),
            }
        }
        _ => Err(signature_mismatch()),
    }
}
