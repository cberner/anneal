// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use CoreCallValue::{Panicked, Returned};

use super::*;
use crate::value::conversion_result;

fn unsupported() -> FaultDetail {
    FaultDetail::unsupported("invalid CoreCallOp arguments or signature")
}

pub(super) fn execute(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
    endian: TargetEndian,
) -> Result<CoreCallValue, FaultDetail> {
    use CoreCallOp::*;
    if let (IntTryFrom { src, dst: target }, [(arg, Val::Scalar(x))]) = (op, args) {
        let (value, error) = conversion_result(dst).ok_or_else(unsupported)?;
        if src.signed
            || target.signed
            || src.width == IntWidth::Isize
            || target.width == IntWidth::Isize
            || src.width.bits() <= target.width.bits()
            || arg != &Ty::Int(*src)
            || value != &Ty::Int(*target)
            || !check_val(&Val::Scalar(*x), arg, true)
        {
            return Err(unsupported());
        }
        let Ty::Struct(wrapper) = error else { return Err(unsupported()) };
        let [Ty::Enum(kind)] = wrapper.fields.as_slice() else { return Err(unsupported()) };
        let (variant, field) = if x.bits <= target.width.mask() {
            (0, Val::Scalar(ScalarVal::new(target.width, false, x.bits)))
        } else {
            // IntErrorKind::PosOverflow
            (1, Val::Tuple(vec![Val::EnumVal { ty: kind.clone(), variant: 2 }]))
        };
        return Ok(Returned(Val::AdtVal { variant, payload: Box::new(Val::Tuple(vec![field])) }));
    }
    if let (ResultUnwrap { ok_ty, err_ty }, [(ty, val @ Val::AdtVal { variant, payload })]) =
        (op, args)
    {
        if conversion_result(ty) != Some((ok_ty, err_ty))
            || dst != ok_ty
            || !check_val(val, ty, true)
        {
            return Err(unsupported());
        }
        if *variant == 1 {
            return Ok(Panicked("Result::unwrap on conversion error"));
        }
        let Val::Tuple(fields) = payload.as_ref() else { return Err(unsupported()) };
        let [field] = fields.as_slice() else { return Err(unsupported()) };
        return Ok(Returned(field.clone()));
    }
    if let [(Ty::Ref { mutability, pointee }, val @ Val::Ptr(ptr)), index] = args
        && let Ty::Array { elem, len } = pointee.as_ref()
        && matches!(
            op,
            SliceIndexRange { .. } | SliceIndexRangeFrom { .. } | SliceIndexRangeTo { .. }
        )
    {
        ref_valid_in_mem(mem, endian, *mutability, pointee, val)
            .map_err(downgrade_conservative_ref_check)?;
        let ty = Ty::Ref {
            mutability: *mutability,
            pointee: Box::new(Ty::Slice { elem: elem.clone() }),
        };
        let view = Val::SlicePtr { ptr: *ptr, len: *len };
        return execute(mem, moved, op, &[(ty, view), index.clone()], dst, endian);
    }
    let [(ty @ Ty::Ref { mutability, pointee }, val @ Val::SlicePtr { ptr, len }), rest @ ..] =
        args
    else {
        return Err(unsupported());
    };
    let Ty::Slice { elem: element } = pointee.as_ref() else { return Err(unsupported()) };
    if !crate::value::slice_element(element) {
        return Err(unsupported());
    }
    let layout = layout_of_ty(element, true).ok_or_else(unsupported)?;
    let add = |i| ptr_add_in_mem(mem, layout.size, *ptr, i);
    let validate = || {
        ref_valid_in_mem(mem, endian, *mutability, pointee, val)
            .map_err(downgrade_conservative_ref_check)
    };
    match (op, rest) {
        (
            SliceCopyFromSlice { elem },
            [
                (
                    Ty::Ref { mutability: Mutability::Shared, pointee: src_ty },
                    src @ Val::SlicePtr { ptr: src_ptr, len: src_len },
                ),
            ],
        ) if *mutability == Mutability::Mut
            && elem == element.as_ref()
            && src_ty == pointee
            && dst == &Ty::Unit =>
        {
            validate()?;
            ref_valid_in_mem(mem, endian, Mutability::Shared, src_ty, src)
                .map_err(downgrade_conservative_ref_check)?;
            if len != src_len {
                return Ok(Panicked("slice lengths differ"));
            }
            exec_ptr_copy_nonoverlapping(mem, moved, elem, *src_ptr, *ptr, *len)?;
            Ok(Returned(Val::Unit))
        }
        (SliceSplitAt { elem, mutability: m }, [(idx, Val::Scalar(mid))])
            if m == mutability
                && elem == element.as_ref()
                && idx.is_usize()
                && matches!(dst, Ty::Tuple { fields } if fields.as_slice() == [ty.clone(),ty.clone()]) =>
        {
            validate()?;
            let mid = mid.bits as u64;
            if mid > *len {
                return Ok(Panicked("slice split out of bounds"));
            }
            Ok(Returned(Val::Tuple(vec![
                Val::SlicePtr { ptr: *ptr, len: mid },
                Val::SlicePtr { ptr: add(mid)?, len: len - mid },
            ])))
        }
        (SliceAsChunks { elem, len: n } | SliceAsChunksMut { elem, len: n }, [])
            if elem == element.as_ref()
                && (*mutability == Mutability::Mut) == matches!(op, SliceAsChunksMut { .. }) =>
        {
            let array = Ty::Array { elem: element.clone(), len: *n };
            let chunks = Ty::Ref {
                mutability: *mutability,
                pointee: Box::new(Ty::Slice { elem: Box::new(array) }),
            };
            if dst != &(Ty::Tuple { fields: vec![chunks, ty.clone()] }) {
                return Err(unsupported());
            }
            validate()?;
            if *n == 0 {
                return Ok(Panicked("zero chunk width"));
            }
            let rem = len % n;
            Ok(Returned(Val::Tuple(vec![
                Val::SlicePtr { ptr: *ptr, len: len / n },
                Val::SlicePtr { ptr: add(len - rem)?, len: rem },
            ])))
        }

        (
            SliceIndexRange { elem, mutability: m }
            | SliceIndexRangeFrom { elem, mutability: m }
            | SliceIndexRangeTo { elem, mutability: m },
            [(idx, range)],
        ) if elem == element.as_ref()
            && m == mutability
            && ty == dst
            && check_val(range, idx, true) =>
        {
            let (start, end) = match (op, range) {
                (SliceIndexRange { .. }, Val::Range { start, end }) => (*start, *end),
                (SliceIndexRangeFrom { .. }, Val::RangeFrom(start)) => (*start, *len),
                (SliceIndexRangeTo { .. }, Val::RangeTo(end)) => (0, *end),
                _ => return Err(unsupported()),
            };
            validate()?;
            if start > end || end > *len {
                return Ok(Panicked("slice range out of bounds"));
            }
            Ok(Returned(Val::SlicePtr { ptr: add(start)?, len: end - start }))
        }
        (SliceLast { elem }, [])
            if elem == element.as_ref() && *mutability == Mutability::Shared =>
        {
            let Ty::Option { elem: inner } = dst else { return Err(unsupported()) };
            if !matches!(inner.as_ref(), Ty::Ref { mutability: Mutability::Shared, pointee } if pointee.as_ref() == elem)
            {
                return Err(unsupported());
            }
            validate()?;
            let item = if *len == 0 { None } else { Some(Box::new(Val::Ptr(add(len - 1)?))) };
            Ok(Returned(Val::OptionVal(item)))
        }
        (ArrayTryFromSlice { elem, len: n }, [])
            if elem == element.as_ref() && *mutability == Mutability::Shared =>
        {
            let (array, _) = conversion_result(dst).ok_or_else(unsupported)?;
            if !matches!(array, Ty::Array { elem, len } if elem == element && len == n) {
                return Err(unsupported());
            }
            validate()?;
            let (variant, field) = if len == n {
                let data = match ptr.alloc_id {
                    Some(alloc_id) => load_indirect(
                        mem,
                        endian,
                        array,
                        MemPlace { alloc_id, offset: ptr.offset_bytes },
                        true,
                    )?,
                    None => decode_val(endian, array, &[], true)?,
                };
                (0, data.ok_or_else(|| FaultDetail::undefined("uninitialized slice data"))?)
            } else {
                (1, Val::Tuple(vec![Val::Unit]))
            };
            Ok(Returned(Val::AdtVal { variant, payload: Box::new(Val::Tuple(vec![field])) }))
        }
        (SliceFirstChunk { elem, len: n } | SliceLastChunk { elem, len: n }, [])
            if elem == element.as_ref() && *mutability == Mutability::Shared =>
        {
            let Ty::Option { elem: inner } = dst else { return Err(unsupported()) };
            let Ty::Ref { mutability: Mutability::Shared, pointee: array } = inner.as_ref() else {
                return Err(unsupported());
            };
            if !matches!(array.as_ref(), Ty::Array { elem, len } if elem == element && len == n) {
                return Err(unsupported());
            }
            validate()?;
            let chunk = if len < n {
                None
            } else {
                let start = if matches!(op, SliceFirstChunk { .. }) { 0 } else { len - n };
                let chunk = Val::Ptr(add(start)?);
                ref_valid_in_mem(mem, endian, Mutability::Shared, array, &chunk)?;
                Some(Box::new(chunk))
            };
            Ok(Returned(Val::OptionVal(chunk)))
        }
        _ => Err(unsupported()),
    }
}
