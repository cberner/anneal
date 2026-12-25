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
    let place = heap_v2::place(ptr, index * lay.size)?;
    let item = load_indirect(mem, endian, elem, place, true)?.ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::UninitMemoryRead,
            "a Vec iterator yields an uninitialized or invalid item",
        )
    })?;
    // The item may not own the buffer that it lies in.
    let owned = Vec::from([Owned::Alloc(place.alloc_id)]);
    OwnedBuffers { mem, endian, is_mut: true, owned }.check(elem, &item)?;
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
    if !array_iter_items(state_ty).is_some_and(|(item, n)| n == len && item.structural_eq(elem)) {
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
    let item = items.get(i as usize).cloned().ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::SliceGetUncheckedOutOfBounds,
            "an array iterator yields an item outside of its array",
        )
    })?;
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
    owned_buffer_valid(mem, endian, true, elem, ptr, cap, len)?;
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
    if vec.lay.size == 0 || !drain_item(state_ty).is_some_and(|item| item.structural_eq(vec.elem)) {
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
            IteratorOp::VecNext | IteratorOp::DrainNext | IteratorOp::DrainDrop,
            [(Ty::Ref { mutability: Mutability::Mut, pointee: ty }, ptr)],
        ) => {
            let elem = match op {
                IteratorOp::VecNext => vec_iter_item(ty),
                _ => drain_item(ty),
            }
            .ok_or_else(signature_mismatch)?;
            let (place, state) = load_receiver(mem, moved, endian, Mutability::Mut, ty, ptr)?;
            let Val::Tuple(mut fields) = state else { return Err(signature_mismatch()) };
            let drained = match (op, ty.as_ref(), fields.first()) {
                (IteratorOp::VecNext, ..) => None,
                (_, Ty::Struct(sty), Some(vec)) => Some((sty.fields[0].clone(), vec.clone())),
                _ => return Err(signature_mismatch()),
            };
            let (ptr, stop) = match (fields.as_slice(), &drained) {
                ([Val::Vec { ptr, len, .. }, ..], None) => (*ptr, *len),
                ([_, _, stop, _], Some(vec)) => {
                    (VecPlace::read(mem, endian, vec, Mutability::Mut)?.ptr, index(stop)?)
                }
                _ => return Err(signature_mismatch()),
            };
            let next = index(&fields[1])?;
            if let (IteratorOp::DrainDrop, Some(vec)) = (op, &drained) {
                if *dst_ty != Ty::Unit {
                    return Err(signature_mismatch());
                }
                drop_elems(mem, endian, elem, ptr, next..stop)?;
                return keep_tail(mem, moved, endian, vec, stop, index(&fields[3])?);
            }
            if stop <= next {
                return returned(option_item(dst_ty, elem, None)?);
            }
            let lay = layout_of_ty(elem, true).ok_or_else(signature_mismatch)?;
            let item = take_item(mem, endian, elem, lay, ptr, next)?;
            fields[1] = Val::usize_val(next + 1);
            store_indirect_tracked(mem, moved, endian, ty, place, &Val::Tuple(fields), true)?;
            returned(option_item(dst_ty, elem, Some(item))?)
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
        let (lay, size) = (vec.lay, vec.lay.size);
        let from = heap_v2::place(vec.ptr, stop * size)?;
        let bytes = mem.read_bytes(from, tail * size, lay.align_log2)?;
        heap_v2::write(mem, moved, lay, vec.ptr, vec.len * size, &bytes)?;
        vec.len += tail;
        vec.store(mem, moved, endian)?;
    }
    returned(Val::Unit)
}
