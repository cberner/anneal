// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `array::IntoIter`, `vec::IntoIter`, and `vec::Drain`, which move their items
//! out of an array or the buffer of a `Vec`, matching
//! `Trusted.MirSemantics.Iterators`.
//!
//! The array or buffer keeps the bytes of an item that has moved out. No later
//! operation reads them.

use alloc::{boxed::Box, vec, vec::Vec};

use super::{
    CoreCallValue, MoveTracker,
    heap_v2::{self, VecPlace},
    iterators_v2::no_verdict,
    options_v2::is_option_enum,
    slices_v2::load_receiver,
    store_indirect_tracked,
    values_v2::{OpResult, returned, signature_mismatch},
};
use crate::{
    ir::{IteratorOp, Mutability, Ty},
    memory::{
        LayoutData, MemoryState, Owned, OwnedBuffers, TargetEndian, drop_elems, layout_of_ty,
        load_indirect, owned_buffer_valid,
    },
    value::{
        FaultDetail, PtrVal, UbClass, Val, array_iter_items, drain_item, is_owned_data_ty_v2,
        vec_iter_item,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

/// The number of bytes of `count` elements with the layout `lay`. No allocation
/// has as many as a `u64` cannot count, so an access to them is out of bounds,
/// as in the model, which computes with natural numbers.
fn bytes_of(lay: LayoutData, count: u64) -> Checked<u64> {
    let outside = || {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "a Vec iterator past the end of memory",
        )
    };
    count.checked_mul(lay.size).ok_or_else(outside)
}

/// Item `index` of the buffer at `ptr`, with everything that it owns
/// (`takeVecItem`).
fn take_item(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    lay: LayoutData,
    ptr: PtrVal,
    index: u64,
) -> Checked<Val> {
    if ptr.alloc_id.is_none() {
        return Err(FaultDetail::unsupported("a Vec iterator with items but no buffer"));
    }
    let place = heap_v2::place(ptr, bytes_of(lay, index)?)?;
    let item = load_indirect(mem, endian, elem, place, true)?.ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::UninitMemoryRead,
            "a Vec iterator yields an uninitialized or invalid item",
        )
    })?;
    // The item may not own the buffer that it lies in.
    let owned = Vec::from([Owned::Alloc(place.alloc_id)]);
    OwnedBuffers { mem, endian, is_mut: true, owned }.check(elem, &item).map_err(no_verdict)?;
    Ok(item)
}

/// `item` as a value of type `ty`, which is `Option<elem>` in either form
/// (`optionItemV2`).
fn option_item(ty: &Ty, elem: &Ty, item: Option<Val>) -> Checked<Val> {
    if matches!(ty, Ty::Option { elem: inner } if inner.structural_eq(elem)) {
        return Ok(Val::OptionVal(item.map(Box::new)));
    }
    let native = !matches!(elem, Ty::Ref { .. })
        && layout_of_ty(&Ty::Option { elem: Box::new(elem.clone()) }, true).is_some();
    if native || !is_option_enum(ty, elem) {
        return Err(signature_mismatch());
    }
    let fields: Vec<Val> = item.into_iter().collect();
    Ok(Val::AdtVal { variant: fields.len(), payload: Box::new(Val::Tuple(fields)) })
}

fn index(val: &Val) -> Checked<u64> {
    match val {
        Val::Scalar(scalar) => Ok(scalar.truncated_bits() as u64),
        _ => Err(signature_mismatch()),
    }
}

/// The state of a new `IntoIter` of an array of `len` items of type `elem`
/// (`makeArrayIter`).
fn array_into_iter(elem: &Ty, len: u64, items: &[Val], state_ty: &Ty) -> OpResult {
    let of_items = |(item, n): (&Ty, u64)| n == len && item.structural_eq(elem);
    if !array_iter_items(state_ty).is_some_and(of_items) {
        return Err(signature_mismatch());
    }
    returned(Val::Tuple(vec![Val::usize_val(0), Val::usize_val(len), Val::Array(items.to_vec())]))
}

/// The item, if any, that `next` takes from the `array::IntoIter` with the
/// state `fields` (`arrayIterNextValue`).
fn array_next(fields: &mut [Val]) -> Checked<Option<Val>> {
    let [next, stop, Val::Array(items)] = fields else { return Err(signature_mismatch()) };
    let i = index(next)?;
    if index(stop)? <= i {
        return Ok(None);
    }
    let outside =
        || FaultDetail::unsupported("an array iterator yields an item outside of its array");
    let item = items.get(i as usize).cloned().ok_or_else(outside)?;
    *next = Val::usize_val(i + 1);
    Ok(Some(item))
}

/// The state of a new `IntoIter` of the `Vec` `(ptr, cap, len)`
/// (`makeVecIter`).
fn vec_into_iter(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    (ptr, cap, len): (PtrVal, u64, u64),
    state_ty: &Ty,
) -> OpResult {
    let Ty::Struct(state) = state_ty else { return Err(signature_mismatch()) };
    let slot = match state.fields.first() {
        Some(Ty::Vec { elem: slot }) => layout_of_ty(slot, true),
        _ => None,
    };
    let lay = layout_of_ty(elem, true).filter(|lay| lay.size != 0 && slot == Some(*lay));
    if lay.is_none()
        || !is_owned_data_ty_v2(elem)
        || !vec_iter_item(state_ty).is_some_and(|item| item.structural_eq(elem))
    {
        return Err(signature_mismatch());
    }
    owned_buffer_valid(mem, endian, true, elem, ptr, cap, len).map_err(no_verdict)?;
    returned(Val::Tuple(vec![
        Val::Vec { ptr, cap, len },
        Val::usize_val(0),
        Val::Array(Vec::new()),
    ]))
}

/// The state of a new `Drain` of `vec[start..end]`, which leaves the `Vec` with
/// the elements before that (`makeDrain`).
fn vec_drain(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    arg: &(Ty, Val),
    (start, end): (u64, u64),
    state_ty: &Ty,
) -> OpResult {
    let mut vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
    let of_items = drain_item(state_ty).is_some_and(|item| item.structural_eq(vec.elem));
    if vec.lay.size == 0 || !of_items {
        return Err(signature_mismatch());
    }
    if start > end || end > vec.len {
        return Ok(CoreCallValue::Panicked("Vec::drain with a range outside of the Vec"));
    }
    let tail = vec.len - end;
    vec.len = start;
    vec.store(mem, moved, endian)?;
    returned(Val::Tuple(vec![
        arg.1.clone(),
        Val::usize_val(start),
        Val::usize_val(end),
        Val::usize_val(tail),
    ]))
}

/// The next item of the `vec::IntoIter` with the state `fields`, if any, and
/// its index (`vecIterNextValue`).
fn vec_next(
    mem: &MemoryState,
    endian: TargetEndian,
    (elem, lay): (&Ty, LayoutData),
    fields: &[Val],
) -> Checked<Option<(u64, Val)>> {
    let [Val::Vec { ptr, len: stop, .. }, next, _] = fields else {
        return Err(signature_mismatch());
    };
    let next = index(next)?;
    if *stop <= next {
        return Ok(None);
    }
    Ok(Some((next, take_item(mem, endian, elem, lay, *ptr, next)?)))
}

/// The state `fields` of a `Drain` of type `ty`: the `Vec`, as an argument, the
/// index of the next item, the end of the items, and the number of elements
/// after that.
fn drain_fields(ty: &Ty, fields: &[Val]) -> Checked<((Ty, Val), [u64; 3])> {
    match (ty, fields) {
        (Ty::Struct(sty), [vec, next, stop, tail]) if !sty.fields.is_empty() => {
            let numbers = [index(next)?, index(stop)?, index(tail)?];
            Ok(((sty.fields[0].clone(), vec.clone()), numbers))
        }
        _ => Err(signature_mismatch()),
    }
}

/// The next item of the `Drain` with the state `fields`, if any, and its index
/// (`drainNextValue`).
fn drain_next(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    (elem, lay): (&Ty, LayoutData),
    fields: &[Val],
) -> Checked<Option<(u64, Val)>> {
    let (vec, [next, stop, _]) = drain_fields(ty, fields)?;
    if stop <= next {
        return Ok(None);
    }
    let ptr = VecPlace::read(mem, endian, &vec, Mutability::Mut)?.ptr;
    Ok(Some((next, take_item(mem, endian, elem, lay, ptr, next)?)))
}

/// Drop the `Drain` with the state `fields` (`execDrainDrop`).
fn drain_drop(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    ty: &Ty,
    elem: &Ty,
    fields: &[Val],
) -> OpResult {
    let (vec, [next, stop, tail]) = drain_fields(ty, fields)?;
    let ptr = VecPlace::read(mem, endian, &vec, Mutability::Mut)?.ptr;
    if ptr.alloc_id.is_none() && (next < stop || tail != 0) {
        return Err(FaultDetail::unsupported("a Drain of a Vec without a buffer"));
    }
    drop_elems(mem, endian, elem, ptr, next..stop)?;
    keep_tail(mem, moved, endian, &vec, stop, tail)
}

/// Evaluate one of the operations of this module.
pub(super) fn exec_owning_iterator_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: IteratorOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match (op, args) {
        (IteratorOp::ArrayIntoIter, [(Ty::Array { elem, len }, Val::Array(items))]) => {
            array_into_iter(elem, *len, items, dst_ty)
        }
        (IteratorOp::ArrayNext, [(Ty::Ref { mutability: Mutability::Mut, pointee: ty }, ptr)]) => {
            let (elem, _) = array_iter_items(ty).ok_or_else(signature_mismatch)?;
            let (place, state) = load_receiver(mem, moved, endian, Mutability::Mut, ty, ptr)?;
            let Val::Tuple(mut fields) = state else { return Err(signature_mismatch()) };
            let item = array_next(&mut fields)?;
            if item.is_some() {
                store_indirect_tracked(mem, moved, endian, ty, place, &Val::Tuple(fields), true)?;
            }
            returned(option_item(dst_ty, elem, item)?)
        }
        (IteratorOp::VecIntoIter, [(Ty::Vec { elem }, Val::Vec { ptr, cap, len })]) => {
            vec_into_iter(mem, endian, elem, (*ptr, *cap, *len), dst_ty)
        }
        (IteratorOp::VecDrain, [vec, (Ty::Range { elem }, Val::Range { start, end })])
            if elem.is_usize() =>
        {
            vec_drain(mem, moved, endian, vec, (*start, *end), dst_ty)
        }
        (
            IteratorOp::VecNext | IteratorOp::DrainNext,
            [(Ty::Ref { mutability: Mutability::Mut, pointee: ty }, ptr)],
        ) => {
            let is_drain = op == IteratorOp::DrainNext;
            let elem = if is_drain { drain_item(ty) } else { vec_iter_item(ty) };
            let elem = elem.ok_or_else(signature_mismatch)?;
            let (place, state) = load_receiver(mem, moved, endian, Mutability::Mut, ty, ptr)?;
            let Val::Tuple(mut fields) = state else { return Err(signature_mismatch()) };
            let item_ty = (elem, layout_of_ty(elem, true).ok_or_else(signature_mismatch)?);
            let next = if is_drain {
                drain_next(mem, endian, ty, item_ty, &fields)?
            } else {
                vec_next(mem, endian, item_ty, &fields)?
            };
            let Some((next, item)) = next else {
                return returned(option_item(dst_ty, elem, None)?);
            };
            fields[1] = Val::usize_val(next + 1);
            store_indirect_tracked(mem, moved, endian, ty, place, &Val::Tuple(fields), true)?;
            returned(option_item(dst_ty, elem, Some(item))?)
        }
        (IteratorOp::DrainDrop, [(Ty::Ref { mutability: Mutability::Mut, pointee: ty }, ptr)])
            if *dst_ty == Ty::Unit =>
        {
            let elem = drain_item(ty).ok_or_else(signature_mismatch)?;
            let (_, state) = load_receiver(mem, moved, endian, Mutability::Mut, ty, ptr)?;
            let Val::Tuple(fields) = state else { return Err(signature_mismatch()) };
            drain_drop(mem, moved, endian, ty, elem, &fields)
        }
        _ => Err(signature_mismatch()),
    }
}

/// Move the `tail` elements that lie behind a drained range, which ends at
/// `stop`, to the elements that the `Vec` has kept (`execDrainDrop`).
fn keep_tail(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    vec: &(Ty, Val),
    stop: u64,
    tail: u64,
) -> OpResult {
    if tail != 0 {
        let mut vec = VecPlace::read(mem, endian, vec, Mutability::Mut)?;
        let lay = vec.lay;
        let from = heap_v2::place(vec.ptr, bytes_of(lay, stop)?)?;
        let bytes = mem.read_bytes(from, bytes_of(lay, tail)?, lay.align_log2)?;
        heap_v2::write(mem, moved, lay, vec.ptr, bytes_of(lay, vec.len)?, &bytes)?;
        let too_long = || FaultDetail::unsupported("a Drain of a Vec that is too long");
        vec.len = vec.len.checked_add(tail).ok_or_else(too_long)?;
        vec.store(mem, moved, endian)?;
    }
    returned(Val::Unit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ir::IntTy, value::FaultKind};

    /// No captured program has such states. The faults are those of Lean.
    #[test]
    fn a_vec_iterator_without_a_buffer_has_no_item() {
        let (mem, endian) = (MemoryState::new(1, Vec::new()), TargetEndian::Little);
        let byte = Ty::Int(IntTy::U8);
        let item_ty = (&byte, layout_of_ty(&byte, true).unwrap());
        let ptr = PtrVal { alloc_id: None, offset_bytes: 1, width: crate::ir::IntWidth::Isize };
        let state = |next| {
            let vec = Val::Vec { ptr, cap: 0, len: 1 };
            [vec, Val::usize_val(next), Val::Array(Vec::new())]
        };
        assert_eq!(vec_next(&mem, endian, item_ty, &state(1)), Ok(None));
        let fault = vec_next(&mem, endian, item_ty, &state(0)).unwrap_err();
        assert_eq!(fault.kind, FaultKind::Unsupported);
        let fault = bytes_of(layout_of_ty(&Ty::Int(IntTy::USIZE), true).unwrap(), u64::MAX);
        assert_eq!(fault.unwrap_err().kind, FaultKind::Undefined);
    }
}
