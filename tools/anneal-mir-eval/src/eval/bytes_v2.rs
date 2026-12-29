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
    ir::{BinOp, CoreCallOp, IntTy, IntWidth, Mutability, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, layout_of_ty, load_indirect, owned_valid,
        ptr_add_in_mem, read_key_enum, ref_valid_in_mem, slice_from_raw_parts_check,
        store_indirect, str_slice_utf8_in_mem, values_disjoint,
    },
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, PtrVal, UbClass, Val, bound_payload, check_val, endpoint_payload,
        has_provenance, is_bound_input, is_bound_key_ref, is_byte_cow, is_byte_vec,
        is_frame_cursor, is_owned_key_cursor, is_shared_bytes, is_string,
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
    if ptr.width != IntWidth::Isize {
        return Err(signature_mismatch());
    }
    ref_valid_in_mem(mem, endian, Mutability::Shared, &Ty::Str, view)?;
    if str_slice_utf8_in_mem(mem, *ptr, *len) {
        Ok(())
    } else {
        Err(FaultDetail::undefined("String of bytes that are not valid UTF-8"))
    }
}

/// The variant of a `Cow<[u8]>`, 0 for `Borrowed` and 1 for `Owned`, and its
/// field.
fn cow_payload(cow: &Val) -> Checked<(usize, &Val)> {
    if let Val::AdtVal { variant, payload } = cow
        && let Val::Tuple(fields) = payload.as_ref()
        && let [field] = fields.as_slice()
    {
        return Ok((*variant, field));
    }
    Err(signature_mismatch())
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
        (bound_payload(ty), endpoint_payload(dst_ty))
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

fn check_buffer(src: &Ty, v: &Val) -> Checked {
    if check_val(v, src, true) {
        Ok(())
    } else {
        Err(FaultDetail::undefined("invalid iterator buffer"))
    }
}

fn into_owned(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    cow: &Val,
    dst: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match cow_payload(cow)? {
        (0, Val::SlicePtr { ptr, len }) => copy_byte_vec(mem, moved, *ptr, *len),
        (1, vec @ Val::Vec { .. }) => {
            owned_valid(mem, endian, true, dst, vec)?;
            returned(vec.clone())
        }
        _ => Err(signature_mismatch()),
    }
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
        (
            CoreCallOp::ArcServiceRef,
            [(Ty::Ref { mutability: Mutability::Shared, pointee }, Val::Ptr(p))],
        ) => {
            let Some(l) = crate::value::arc_service_layout(pointee) else {
                return Err(signature_mismatch());
            };
            ok_if(matches!(dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee }
                if **pointee == Ty::OpaqueHandle(l)))?;
            let inner = crate::memory::read_service_arc(mem, endian, pointee, *p)?;
            returned(Val::Ptr(PtrVal { offset_bytes: 16, ..inner }))
        }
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
        (CoreCallOp::SliceAsRefBytes, [arg]) => {
            ok_if(is_shared_bytes(dst_ty))?;
            let (ptr, len) = compared_slice(mem, endian, true, arg)?;
            let view = Val::SlicePtr { ptr, len };
            let Ty::Ref { pointee, .. } = dst_ty else { return Err(signature_mismatch()) };
            ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, &view)?;
            returned(view)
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
        (
            CoreCallOp::BorrowKey,
            [(src @ Ty::Ref { mutability: Mutability::Shared, pointee }, val @ Val::Ptr(_))],
        ) => {
            ok_if(is_bound_key_ref(dst_ty) && dst_ty.structural_eq(src))?;
            ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, val)?;
            returned(val.clone())
        }
        (
            CoreCallOp::RangeFullBound,
            [(Ty::Ref { mutability: Mutability::Shared, pointee }, val @ Val::Ptr(_))],
        ) => {
            ok_if(
                crate::value::empty_env(pointee)
                    && endpoint_payload(dst_ty).is_some_and(is_bound_key_ref),
            )?;
            ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, val)?;
            returned(Val::AdtVal { variant: 2, payload: Box::new(Val::Tuple(vec![])) })
        }
        (
            CoreCallOp::RangeKeyBound { end },
            [(Ty::Ref { mutability: Mutability::Shared, pointee }, val @ Val::Ptr(p))],
        ) => {
            let (Ty::Struct(s), Some(loan)) = (&**pointee, endpoint_payload(dst_ty)) else {
                return Err(signature_mismatch());
            };
            let key = crate::value::shared_pointee(loan).ok_or_else(signature_mismatch)?;
            ok_if(
                is_bound_key_ref(loan)
                    && s.fields.len() == 2
                    && s.fields.iter().all(|t| t.structural_eq(key))
                    && s.layout.field_offsets.len() == 2,
            )?;
            ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, val)?;
            let i = usize::from(*end);
            let slot = Val::Ptr(ptr_add_in_mem(mem, 1, *p, s.layout.field_offsets[i] as u64)?);
            ref_valid_in_mem(mem, endian, Mutability::Shared, key, &slot)?;
            returned(enum_val(i, slot))
        }
        (CoreCallOp::BoundAsRef, [(Ty::Ref { mutability: Mutability::Shared, pointee }, val)]) => {
            borrow_bound(mem, endian, pointee, val, dst_ty)
        }
        (CoreCallOp::BoundMapBytes, [(src, v)]) => {
            let Some(buf) = endpoint_payload(src).and_then(crate::value::shared_pointee) else {
                return Err(signature_mismatch());
            };
            ok_if(is_byte_vec(buf) && endpoint_payload(dst_ty).is_some_and(is_shared_bytes))?;
            if !check_val(v, src, true) {
                return Err(FaultDetail::undefined("invalid Bound::map operand"));
            }
            match super::options_v2::variant_of(v)? {
                (2, []) => returned(v.clone()),
                (tag @ 0..=1, [p]) => {
                    let Val::Vec { ptr, len, .. } =
                        load_pointee(mem, endian, Mutability::Shared, buf, p)?
                    else {
                        return Err(signature_mismatch());
                    };
                    returned(enum_val(tag, Val::SlicePtr { ptr, len }))
                }
                _ => Err(signature_mismatch()),
            }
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
            match cow_payload(&val)? {
                (0, _) if clones => returned(val),
                (0, view) => returned(view.clone()),
                (1, Val::Vec { ptr, len, .. }) if clones => {
                    copied(copy_byte_vec(mem, moved, *ptr, *len), |vec| enum_val(1, vec))
                }
                (1, Val::Vec { ptr, len, .. }) => returned(Val::SlicePtr { ptr: *ptr, len: *len }),
                _ => Err(signature_mismatch()),
            }
        }
        (
            CoreCallOp::SliceToVecBytes | CoreCallOp::SliceToVecUsize,
            [(ty, Val::SlicePtr { ptr, len })],
        ) => {
            let words = matches!(op, CoreCallOp::SliceToVecUsize);
            let e = Ty::Int(if words { IntTy::USIZE } else { IntTy::U8 });
            ok_if(
                *ty == shared(Ty::Slice { elem: Box::new(e.clone()) })
                    && matches!(dst_ty, Ty::Vec { elem } if **elem == e),
            )?;
            super::heap_v2::copy_scalar_vec(mem, moved, *ptr, *len, words)
        }
        (
            CoreCallOp::OptionCloneVec | CoreCallOp::OptionVecAsDeref,
            [(Ty::Ref { mutability: Mutability::Shared, pointee }, ptr)],
        ) => {
            let clone = matches!(op, CoreCallOp::OptionCloneVec);
            ok_if(
                matches!(pointee.as_ref(), Ty::Option { elem } if is_byte_vec(elem))
                    && if clone {
                        pointee.structural_eq(dst_ty)
                    } else {
                        matches!(dst_ty, Ty::Option { elem } if is_shared_bytes(elem))
                    },
            )?;
            let Val::OptionVal(opt) = load_pointee(mem, endian, Mutability::Shared, pointee, ptr)?
            else {
                return Err(signature_mismatch());
            };
            match opt.as_deref() {
                None => returned(Val::OptionVal(None)),
                Some(Val::Vec { ptr, len, .. }) if clone => {
                    copied(copy_byte_vec(mem, moved, *ptr, *len), |v| {
                        Val::OptionVal(Some(Box::new(v)))
                    })
                }
                Some(Val::Vec { ptr, len, .. }) => {
                    returned(Val::OptionVal(Some(Box::new(Val::SlicePtr { ptr: *ptr, len: *len }))))
                }
                _ => Err(signature_mismatch()),
            }
        }
        (CoreCallOp::CowFromSlice, [(Ty::Ref { mutability: Mutability::Shared, pointee }, _)])
            if is_byte_vec(pointee) && is_byte_cow(dst_ty) =>
        {
            let dst = shared(Ty::Slice { elem: Box::new(Ty::Int(IntTy::U8)) });
            match exec_heap_op_v2(mem, moved, &CoreCallOp::VecDeref, args, &dst, endian)? {
                CoreCallValue::Returned(v) => returned(enum_val(0, v)),
                panic => Ok(panic),
            }
        }
        (CoreCallOp::CowFromSlice, [(ty, Val::SlicePtr { ptr, len })]) => {
            ok_if(is_shared_bytes(ty) && is_byte_cow(dst_ty))?;
            returned(enum_val(0, slice_from_raw_parts_check(mem, false, 1, 0, *ptr, *len)?))
        }
        (CoreCallOp::CowIdentity, [(ty, key)]) => {
            ok_if(is_byte_cow(ty) && ty.structural_eq(dst_ty))?;
            match cow_payload(key)? {
                (0, Val::SlicePtr { ptr, len }) => {
                    slice_from_raw_parts_check(mem, false, 1, 0, *ptr, *len)?;
                }
                (1, vec @ Val::Vec { .. }) => owned_valid(
                    mem,
                    endian,
                    true,
                    &Ty::Vec { elem: Box::new(Ty::Int(IntTy::U8)) },
                    vec,
                )?,
                _ => return Err(signature_mismatch()),
            }
            returned(key.clone())
        }
        (CoreCallOp::OptionMapToVec, [(Ty::Option { elem }, Val::OptionVal(value))]) => {
            ok_if(
                is_shared_bytes(elem) && matches!(dst_ty, Ty::Option { elem } if is_byte_vec(elem)),
            )?;
            match value.as_deref() {
                None => returned(Val::OptionVal(None)),
                Some(Val::SlicePtr { ptr, len }) => {
                    copied(copy_byte_vec(mem, moved, *ptr, *len), |v| {
                        Val::OptionVal(Some(Box::new(v)))
                    })
                }
                _ => Err(signature_mismatch()),
            }
        }
        (CoreCallOp::CowFromVec, [(ty, vec)]) => {
            ok_if(is_byte_vec(ty) && is_byte_cow(dst_ty))?;
            owned_valid(mem, endian, true, ty, vec)?;
            returned(enum_val(1, vec.clone()))
        }
        (CoreCallOp::CowIntoOwned, [(ty, cow)]) => {
            ok_if(is_byte_cow(ty) && is_byte_vec(dst_ty))?;
            into_owned(mem, moved, cow, dst_ty, endian)
        }
        (CoreCallOp::VecIntoIter, [(src, v)]) if crate::value::is_vec_cursor(dst_ty) => {
            let Ty::Struct(it) = dst_ty else { return Err(signature_mismatch()) };
            ok_if(matches!(it.fields.as_slice(), [buf, _] if buf.structural_eq(src)))?;
            check_buffer(src, v)?;
            returned(Val::Tuple(vec![v.clone(), Val::usize_val(0)]))
        }
        (CoreCallOp::VecIntoIterRev, [(src, v)]) => {
            let (Ty::Struct(a), Ty::Struct(b)) = (src, dst_ty) else {
                return Err(signature_mismatch());
            };
            ok_if(
                crate::value::is_reversible_cursor(src)
                    && crate::value::is_reversible_cursor(dst_ty)
                    && a.fields[0].structural_eq(&b.fields[0]),
            )?;
            check_buffer(src, v)?;
            returned(v.clone())
        }
        (
            CoreCallOp::VecIntoIterNext | CoreCallOp::VecIntoIterNextBack,
            [(Ty::Ref { mutability: Mutability::Mut, pointee }, arg @ Val::Ptr(at))],
        ) if crate::value::is_vec_cursor(pointee) => {
            let back = matches!(op, CoreCallOp::VecIntoIterNextBack);
            ok_if(!back || crate::value::is_reversible_cursor(pointee))?;
            let Ty::Struct(cursor) = &**pointee else { return Err(signature_mismatch()) };
            let [Ty::Vec { elem }, _] = cursor.fields.as_slice() else {
                return Err(signature_mismatch());
            };
            let immediate = matches!(dst_ty, Ty::Option { .. });
            if let Ty::Option { elem: out } = dst_ty {
                ok_if(if crate::value::is_stored_pair(elem) {
                    matches!(&**out, Ty::Tuple { fields }
                        if fields.len() == 2 && fields.iter().all(is_shared_bytes))
                } else {
                    out.structural_eq(elem)
                })?;
            } else {
                ok_if(
                    !crate::value::is_stored_pair(elem)
                        && super::options_v2::is_option_enum(dst_ty, elem),
                )?;
            }
            let Val::Tuple(fields) = load_pointee(mem, endian, Mutability::Mut, pointee, arg)?
            else {
                return Err(signature_mismatch());
            };
            let [Val::Vec { ptr, len, .. }, Val::Scalar(i)] = fields.as_slice() else {
                return Err(signature_mismatch());
            };
            let first = i.bits as u64;
            if first == *len {
                return returned(if immediate {
                    Val::OptionVal(None)
                } else {
                    Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(vec![])) }
                });
            }
            if first > *len {
                return Err(FaultDetail::undefined("vector iterator advanced beyond its bound"));
            }
            // Only one endpoint moves. A forward drain after a reverse
            // read cannot visit the transferred suffix.
            let pos = if back { len - 1 } else { first };
            let endpoint = super::heap_v2::place(*at, if back { 16 } else { 24 })?;
            store_indirect(
                mem,
                endian,
                &Ty::Int(IntTy::USIZE),
                endpoint,
                &Val::usize_val(if back { pos } else { pos + 1 }),
                true,
            )?;
            let stride = layout_of_ty(elem, true).ok_or_else(signature_mismatch)?.size;
            let slot = super::heap_v2::place(
                *ptr,
                pos.checked_mul(stride)
                    .ok_or_else(|| FaultDetail::undefined("record offset overflow"))?,
            )?;
            let v = load_indirect(mem, endian, elem, slot, true)?
                .ok_or_else(|| FaultDetail::undefined("uninitialized record"))?;
            returned(if immediate { Val::OptionVal(Some(Box::new(v))) } else { enum_val(1, v) })
        }
        (CoreCallOp::VecIntoIter, [(src, v)])
            if is_owned_key_cursor(dst_ty)
                || is_frame_cursor(dst_ty)
                || crate::value::is_bound_cursor(dst_ty) =>
        {
            let Ty::Struct(it) = dst_ty else { return Err(signature_mismatch()) };
            ok_if(matches!(it.fields.as_slice(), [buf] if buf.structural_eq(src)))?;
            check_buffer(src, v)?;
            returned(Val::Tuple(vec![v.clone()]))
        }
        (
            CoreCallOp::IterChain,
            [(a @ Ty::Struct(left), Val::Tuple(xs)), (b @ Ty::Struct(right), Val::Tuple(ys))],
        ) => {
            use crate::value::{is_child_chain, is_child_map};
            let Ty::Struct(out) = dst_ty else { return Err(signature_mismatch()) };
            let complete = is_child_chain(a, false);
            ok_if(
                (is_child_map(a) || complete)
                    && is_child_map(b)
                    && is_child_chain(dst_ty, complete)
                    && out.fields.len() == left.fields.len() + right.fields.len()
                    && left
                        .fields
                        .iter()
                        .chain(&right.fields)
                        .zip(&out.fields)
                        .all(|(t, u)| t.structural_eq(u)),
            )?;
            let val = Val::Tuple(xs.iter().chain(ys).cloned().collect());
            ok_if(check_val(&val, dst_ty, true))?;
            super::slices_v2::check_payload_valid(mem, endian, dst_ty, &val)?;
            returned(val)
        }
        (CoreCallOp::SliceMap, [(src @ Ty::Struct(it), Val::Tuple(vs)), (f, env)])
            if (crate::value::is_buffer_cursor(src)
                && crate::value::is_buffer_cursor(dst_ty)
                && crate::value::empty_env(f))
                || (crate::value::is_ring_cursor(src) && crate::value::is_entry_map(dst_ty))
                || (crate::value::is_bound_cursor(src)
                    && crate::value::is_bound_cursor(dst_ty))
                || (crate::value::is_slice_iterator_state(src)
                    && crate::value::is_index_cursor(dst_ty)) =>
        {
            let Ty::Struct(out) = dst_ty else { return Err(signature_mismatch()) };
            let Some((closure, data)) = out.fields.split_last() else {
                return Err(signature_mismatch());
            };
            ok_if(
                f.structural_eq(closure)
                    && data.len() == it.fields.len()
                    && data.iter().zip(&it.fields).all(|(a, b)| a.structural_eq(b))
                    && matches!(env, Val::Tuple(_)),
            )?;
            let mut fields = vs.clone();
            fields.push(env.clone());
            let v = Val::Tuple(fields);
            if !check_val(&v, dst_ty, true) {
                return Err(FaultDetail::undefined("invalid borrowed map"));
            }
            super::slices_v2::check_payload_valid(mem, endian, dst_ty, &v)?;
            returned(v)
        }
        (CoreCallOp::SliceMap, [(src, val), (f, env)])
            if crate::value::is_child_map(dst_ty) || crate::value::is_range_map(dst_ty) =>
        {
            let Ty::Struct(out) = dst_ty else { return Err(signature_mismatch()) };
            let [data, closure] = out.fields.as_slice() else { return Err(signature_mismatch()) };
            let input = match (src, val) {
                (Ty::Range { elem }, _) if elem.is_usize() && src.structural_eq(data) => val,
                (Ty::Struct(it), Val::Tuple(fields))
                    if crate::value::is_record_cursor(src)
                        && it.fields[0].structural_eq(data)
                        && fields.len() == 1 =>
                {
                    &fields[0]
                }
                _ => return Err(signature_mismatch()),
            };
            ok_if(f.structural_eq(closure))?;
            let val = Val::Tuple(vec![input.clone(), env.clone()]);
            if !check_val(&val, dst_ty, true) {
                return Err(FaultDetail::undefined("map fields disagree with the cursor"));
            }
            super::slices_v2::check_payload_valid(mem, endian, dst_ty, &val)?;
            returned(val)
        }
        (CoreCallOp::SliceMap, [(t @ Ty::Struct(it), Val::Tuple(vals)), (f, Val::Unit)])
            if is_owned_key_cursor(t) && is_owned_key_cursor(dst_ty)
                || is_frame_cursor(t) && is_frame_cursor(dst_ty) =>
        {
            let Ty::Struct(map) = dst_ty else { return Err(signature_mismatch()) };
            let ([src], [v], [buf, g]) =
                (it.fields.as_slice(), vals.as_slice(), map.fields.as_slice())
            else {
                return Err(signature_mismatch());
            };
            ok_if(src.structural_eq(buf) && f.structural_eq(g))?;
            check_buffer(src, v)?;
            returned(Val::Tuple(vec![v.clone(), Val::Unit]))
        }
        (CoreCallOp::VecCollectOwned, [(t @ Ty::Struct(it), Val::Tuple(vals))])
            if is_owned_key_cursor(t) =>
        {
            let Ty::Vec { elem: out } = dst_ty else { return Err(signature_mismatch()) };
            ok_if(is_byte_vec(out))?;
            let (
                [src @ Ty::Vec { elem }, Ty::FnDef { .. }],
                [v @ Val::Vec { ptr, len, .. }, Val::Unit],
            ) = (it.fields.as_slice(), vals.as_slice())
            else {
                return Err(signature_mismatch());
            };
            check_buffer(src, v)?;
            owned_valid(mem, endian, true, src, v)?;
            if !values_disjoint(mem, endian, core::slice::from_ref(src), core::slice::from_ref(v)) {
                return Err(FaultDetail::undefined("overlapping key buffers"));
            }
            // The cursor checks both layouts and the complete source
            // allocation before the first in-place conversion.
            for i in 0..*len {
                let slot = super::heap_v2::place(*ptr, i * 24)?;
                let key = load_indirect(mem, endian, elem, slot, true)?
                    .ok_or_else(|| FaultDetail::undefined("uninitialized key"))?;
                match into_owned(mem, moved, &key, out, endian)? {
                    CoreCallValue::Returned(val) => {
                        store_indirect(mem, endian, out, slot, &val, true)?
                    }
                    panic @ CoreCallValue::Panicked(_) => return Ok(panic),
                }
            }
            returned(v.clone())
        }
        _ => Err(signature_mismatch()),
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;

    use super::*;
    use crate::{
        eval::MoveDeinitBytes,
        ir::{AdtEnumLayout, AdtEnumTy, AdtTagEncoding, StructLayout, StructTy},
        memory::Allocation,
        value::FaultKind,
    };

    const BYTES: &[u8; 2] = b"ab";

    fn byte_vec() -> Ty {
        Ty::Vec { elem: Box::new(Ty::Int(IntTy::U8)) }
    }

    /// A struct of three words with one field.
    fn words(id: u32, offset: usize, field: Ty, lean_id: Option<u64>) -> Ty {
        let layout = StructLayout { id, size: 24, align_log2: 3, field_offsets: vec![offset] };
        Ty::Struct(StructTy { layout, fields: vec![field], lean_id })
    }

    /// `Cow<[u8]>` on a 64-bit target.
    fn byte_cow() -> Ty {
        let borrowed = shared(Ty::Slice { elem: Box::new(Ty::Int(IntTy::U8)) });
        let layout = AdtEnumLayout {
            id: 1,
            size: 24,
            align_log2: 3,
            discr: IntTy { width: IntWidth::Isize, signed: true },
            discriminants: vec![0, 1],
            tag_offset: 0,
            tag: IntTy::USIZE,
            tag_valid_start: u64::MAX.into(),
            tag_valid_end: u128::from(u64::MAX / 2),
            encoding: AdtTagEncoding::Niche {
                untagged: 1,
                first: 0,
                last: 0,
                start: u64::MAX.into(),
            },
        };
        let variants = vec![words(2, 8, borrowed, None), words(3, 0, byte_vec(), None)];
        Ty::AdtEnum(Box::new(AdtEnumTy { layout, local: false, variants }))
    }

    fn at(alloc_id: u64) -> PtrVal {
        PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize }
    }

    /// Whether `op` accepts `arg` in a memory with [`BYTES`] at 1 and at 2. If
    /// it does not, it must say that it has no rule for this.
    fn accepts(op: &CoreCallOp, arg: (Ty, Val), dst_ty: &Ty) -> bool {
        let bytes = BYTES.map(|byte| AllocByte::Init { byte, prov: None }).to_vec();
        let allocations = [1, 2].map(|alloc_id| Allocation {
            alloc_id,
            align_log2: 0,
            mutability: Mutability::Mut,
            bytes: bytes.clone(),
            live: true,
        });
        let mut mem = MemoryState::new(3, allocations.to_vec());
        let (mut locals, mut bytes) = (BTreeSet::new(), MoveDeinitBytes::default());
        let mut moved = MoveTracker { locals: &mut locals, bytes: &mut bytes };
        match exec_byte_op_v2(&mut mem, &mut moved, op, &[arg], dst_ty, TargetEndian::Little) {
            Ok(got) => matches!(got, CoreCallValue::Returned(_)),
            Err(fault) => {
                assert_eq!(fault.kind, FaultKind::Unsupported, "{fault:?}");
                false
            }
        }
    }

    /// The variant of a `Cow` says what its field is. No body has a value with
    /// the field of the other variant, but Lean refuses it here.
    #[test]
    fn the_variant_of_a_cow_decides_what_it_holds() {
        let view = Val::SlicePtr { ptr: at(1), len: 2 };
        let vec = Val::Vec { ptr: at(2), cap: 2, len: 2 };
        for (variant, field, fits) in
            [(0, &view, true), (1, &vec, true), (0, &vec, false), (1, &view, false)]
        {
            let cow = (byte_cow(), enum_val(variant, field.clone()));
            let accepted = accepts(&CoreCallOp::CowIntoOwned, cow, &byte_vec());
            assert_eq!(accepted, fits, "variant {variant} with {field:?}");
        }
    }

    #[test]
    fn text_needs_a_pointer_with_the_width_of_usize() {
        let string = words(4, 0, byte_vec(), Some(StructTy::STRING_ID));
        for (width, fits) in [(IntWidth::Isize, true), (IntWidth::I64, false)] {
            let text = Val::SlicePtr { ptr: PtrVal { width, ..at(1) }, len: 2 };
            let accepted = accepts(&CoreCallOp::StrToString, (shared(Ty::Str), text), &string);
            assert_eq!(accepted, fits, "{width:?}");
        }
    }
}
