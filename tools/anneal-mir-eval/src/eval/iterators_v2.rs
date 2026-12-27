// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Iterators with private state: the operations of `CoreCallOp::Iterator`,
//! matching `Trusted.MirSemantics.Iterators`, and the check that nothing else
//! looks inside such an iterator, matching
//! `Trusted.MirSemantics.bodyIteratorsOpaqueV2`.
//!
//! The operations of the iterators that own their items are in
//! [`super::owning_iterators_v2`].

use alloc::{boxed::Box, vec, vec::Vec};

use super::{
    MoveTracker, body_operands,
    owning_iterators_v2::exec_owning_iterator_op_v2,
    slices_v2::{
        OpResult, check_cursor, elem_size, load_receiver, returned, signature_mismatch, slice_ref,
        some, take_front,
    },
    store_indirect_tracked,
};
use crate::{
    ir::{
        Body, ConstLit, CoreCallOp, IteratorOp, Mutability, Operand, Place, ProjectionElem, Rvalue,
        Statement, Terminator, Ty,
    },
    memory::{MemoryState, TargetEndian, ptr_add_in_mem, refs_valid_in_mem},
    value::{
        FaultDetail, ScalarVal, Val, is_bound_cursor, is_enumerate, is_iterator_state,
        is_owning_iterator, is_range_pair, is_record_into_iter, is_slice_iterator_state,
    },
};

/// `err`, which says why the state of an iterator is not valid, as a limit of
/// the model. No program makes such a state of what the slice says, and a
/// program may have elements that no one has written, as long as it reads none.
pub(super) fn no_verdict(err: FaultDetail) -> FaultDetail {
    FaultDetail::unsupported(err.reason)
}

/// Evaluate `CoreCallOp::Iterator { op }`
/// (`Trusted.MirSemantics.execIteratorOp`).
pub(super) fn exec_iterator_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: IteratorOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    match op {
        IteratorOp::SizeHint => {
            let [(Ty::Ref { mutability: Mutability::Shared, pointee: ty }, ptr)] = args else {
                return Err(signature_mismatch());
            };
            // `(usize, Option<usize>)` is a struct with `rustc`'s layout.
            let dst_ok = matches!(dst_ty, Ty::Struct(sty) if matches!(sty.fields.as_slice(),
                [lower, Ty::Option { elem }] if lower.is_usize() && elem.is_usize()));
            // The state of a `Windows` does not say how many items it has left.
            let windows = matches!(&**ty, Ty::Struct(sty)
                if matches!(sty.fields.as_slice(), [_, Ty::NonZero(_)]));
            let private_vec = matches!(&**ty, Ty::Struct(s) if match s.fields.as_slice() {
                [Ty::Vec { .. }] => is_bound_cursor(ty),
                [Ty::Vec { elem }, next] =>
                    next.is_usize() && is_record_into_iter(ty) && is_range_pair(elem),
                _ => false,
            });
            if !dst_ok || !(is_iterator_state(ty) || private_vec) || windows {
                return Err(signature_mismatch());
            }
            let (_, val) = load_receiver(mem, moved, endian, Mutability::Shared, ty, ptr)?;
            refs_valid_in_mem(mem, endian, ty, &val).map_err(no_verdict)?;
            let left = Val::usize_val(items_left(&val).ok_or_else(signature_mismatch)?);
            returned(Val::Tuple(vec![left.clone(), some(left)]))
        }
        IteratorOp::SliceNextBack => {
            let (receiver, count) = args.split_first().ok_or_else(signature_mismatch)?;
            let (ty, elem, item_ty) = one_slice(receiver)?;
            if !count.is_empty() || !is_option_of(dst_ty, &item_ty) {
                return Err(signature_mismatch());
            }
            let (place, val) = load_receiver(mem, moved, endian, Mutability::Mut, ty, &receiver.1)?;
            check_cursor(mem, endian, receiver, ty, &val).map_err(no_verdict)?;
            let Some((ptr, len)) = whole_slice(&val) else { return Err(signature_mismatch()) };
            let Some(front) = len.checked_sub(1) else {
                return returned(Val::OptionVal(None));
            };
            let last = ptr_add_in_mem(mem, elem_size(elem)?, ptr, front)?;
            let rest = Val::Tuple(vec![Val::SlicePtr { ptr, len: front }]);
            store_indirect_tracked(mem, moved, endian, ty, place, &rest, true)?;
            returned(some(Val::Ptr(last)))
        }
        IteratorOp::SliceNth => {
            let [receiver, (count_ty, Val::Scalar(count))] = args else {
                return Err(signature_mismatch());
            };
            let (ty, elem, item_ty) = one_slice(receiver)?;
            if !count_ty.is_usize() || !is_option_of(dst_ty, &item_ty) {
                return Err(signature_mismatch());
            }
            let (place, val) = load_receiver(mem, moved, endian, Mutability::Mut, ty, &receiver.1)?;
            check_cursor(mem, endian, receiver, ty, &val).map_err(no_verdict)?;
            let Some((ptr, len)) = whole_slice(&val) else { return Err(signature_mismatch()) };
            let skipped = len.min(count.truncated_bits() as u64);
            let start = ptr_add_in_mem(mem, elem_size(elem)?, ptr, skipped)?;
            let skipped = Val::SlicePtr { ptr: start, len: len - skipped };
            let Ty::Struct(sty) = ty else { return Err(signature_mismatch()) };
            let (item, rest) = match take_front(mem, &sty.fields[0], &skipped, 1)? {
                Some((head, tail)) => (some(Val::Ptr(head)), tail),
                None => (Val::OptionVal(None), skipped),
            };
            let rest = Val::Tuple(vec![rest]);
            store_indirect_tracked(mem, moved, endian, ty, place, &rest, true)?;
            returned(item)
        }
        IteratorOp::ArrayIntoIter
        | IteratorOp::ArrayNext
        | IteratorOp::VecIntoIter
        | IteratorOp::VecNext
        | IteratorOp::VecDrain
        | IteratorOp::DrainNext
        | IteratorOp::DrainDrop => exec_owning_iterator_op_v2(mem, moved, op, args, dst_ty, endian),
    }
}

/// `iteratorItemsLeft`.
fn items_left(state: &Val) -> Option<u64> {
    let Val::Tuple(fields) = state else { return None };
    let len = |v: &Val| match v {
        Val::SlicePtr { len, .. } => Some(*len),
        _ => None,
    };
    let index = |sv: &ScalarVal| sv.truncated_bits() as u64;
    match fields.as_slice() {
        [slice, Val::Scalar(width), Val::Unit | Val::Scalar(_)] => {
            len(slice)?.checked_div(index(width))
        }
        [Val::Vec { len, .. }] => Some(*len),
        [Val::Vec { len, .. }, Val::Scalar(next)] => len.checked_sub(index(next)),
        [slice, Val::Scalar(_)] => len(slice),
        [Val::Scalar(next), Val::Scalar(stop), Val::Array(_)] => {
            Some(index(stop).saturating_sub(index(next)))
        }
        [Val::Vec { len: stop, .. }, Val::Scalar(next), Val::Array(items)] if items.is_empty() => {
            Some(stop.saturating_sub(index(next)))
        }
        [Val::Ptr(_), Val::Scalar(next), Val::Scalar(stop), Val::Scalar(_)] => {
            Some(index(stop).saturating_sub(index(next)))
        }
        slices => slices.iter().map(len).collect::<Option<Vec<_>>>()?.into_iter().min(),
    }
}

/// The type of the slice iterator behind a `&mut` receiver, the type of its
/// elements, and that of its items.
fn one_slice((ty, _): &(Ty, Val)) -> Result<(&Ty, &Ty, Ty), FaultDetail> {
    if let Ty::Ref { mutability: Mutability::Mut, pointee } = ty
        && let Ty::Struct(sty) = pointee.as_ref()
        && let [slice] = sty.fields.as_slice()
        && let Some((mutability, elem)) = slice_ref(slice)
        && is_slice_iterator_state(pointee)
    {
        let item = Ty::Ref { mutability, pointee: Box::new(elem.clone()) };
        return Ok((pointee, elem, item));
    }
    Err(signature_mismatch())
}

fn is_option_of(ty: &Ty, item: &Ty) -> bool {
    matches!(ty, Ty::Option { elem } if elem.structural_eq(item))
}

fn whole_slice(state: &Val) -> Option<(crate::value::PtrVal, u64)> {
    match state {
        Val::Tuple(fields) => match fields.as_slice() {
            [Val::SlicePtr { ptr, len }] => Some((*ptr, *len)),
            _ => None,
        },
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Opacity
// ---------------------------------------------------------------------------

/// Whether `test` holds of a struct in `ty`, or in the type that a pointer in
/// it leads to (`Trusted.MirSemantics.tyHasStructV2`).
fn has_struct(ty: &Ty, test: fn(&Ty) -> bool) -> bool {
    let any = |tys: &[Ty]| tys.iter().any(|t| has_struct(t, test));
    match ty {
        Ty::Struct(sty) => test(ty) || any(&sty.fields),
        Ty::Tuple { fields } => any(fields),
        Ty::Union(uty) => any(&uty.fields),
        Ty::AdtEnum(aty) => any(&aty.variants),
        Ty::Ref { pointee: inner, .. }
        | Ty::RawPtr { pointee: inner, .. }
        | Ty::Slice { elem: inner }
        | Ty::Array { elem: inner, .. }
        | Ty::Vec { elem: inner }
        | Ty::Box { pointee: inner }
        | Ty::RangeTo { elem: inner }
        | Ty::RangeFrom { elem: inner }
        | Ty::Range { elem: inner }
        | Ty::Option { elem: inner }
        | Ty::RecAdt { defn: inner, .. }
        | Ty::UnsafeCell { inner }
        | Ty::Atomic { inner } => has_struct(inner, test),
        _ => false,
    }
}

/// `Trusted.MirSemantics.isLibraryIteratorV2`.
fn is_library_iterator(ty: &Ty) -> bool {
    is_iterator_state(ty) || is_enumerate(ty)
}

/// `Trusted.MirSemantics.holdsIteratorStateV2`.
pub(super) fn contains_iterator(ty: &Ty) -> bool {
    has_struct(ty, is_library_iterator)
}

/// Whether a body may use a place of type `ty` only as a whole
/// (`Trusted.MirSemantics.hidesIteratorStateV2`).
fn hides_iterator(ty: &Ty) -> bool {
    is_iterator_state(ty) || matches!(ty, Ty::Union(_)) && contains_iterator(ty)
}

/// The type of a place, or `None` for a part of the private state of an
/// iterator or of a union that holds one
/// (`Trusted.MirSemantics.opaquePlaceTyV2`).
fn place_ty(tys: &[Ty], local: u32, projection: &[ProjectionElem]) -> Option<Ty> {
    let mut ty = tys.get(local as usize)?.clone();
    for elem in projection {
        if hides_iterator(&ty) {
            return None;
        }
        ty = match (elem, ty) {
            (ProjectionElem::Deref, Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. })
            | (ProjectionElem::Deref, Ty::Box { pointee }) => *pointee,
            (ProjectionElem::Field { ty, .. }, _) => ty.clone(),
            (
                ProjectionElem::Index { .. } | ProjectionElem::ConstantIndex { .. },
                Ty::Array { elem, .. } | Ty::Slice { elem },
            ) => *elem,
            (ProjectionElem::Subslice { .. }, Ty::Array { elem, .. } | Ty::Slice { elem }) => {
                Ty::Slice { elem }
            }
            (ProjectionElem::Downcast { .. }, ty) => ty,
            _ => return None,
        };
    }
    Some(ty)
}

/// `Trusted.MirSemantics.opaqueOperandTyV2`.
fn operand_ty(tys: &[Ty], operand: &Operand) -> Option<Ty> {
    match operand {
        Operand::Constant { ty, .. } => (!contains_iterator(ty)).then(|| ty.clone()),
        _ => {
            let (local, projection, _) = operand.as_place()?;
            place_ty(tys, local, projection)
        }
    }
}

/// `Trusted.MirSemantics.startsAtZeroV2`.
fn starts_at_zero(fields: &[Operand]) -> bool {
    matches!(fields, [_, Operand::Constant { lit, .. }] if *lit == ConstLit::Scalar { bits: 0 })
}

/// `Trusted.MirSemantics.rvalueIteratorsOpaqueV2`.
fn rvalue_uses_valid(tys: &[Ty], rvalue: &Rvalue) -> bool {
    let place = |p: &Place| place_ty(tys, p.local, &p.projection);
    let operand = |op: &Operand| operand_ty(tys, op).is_some();
    let free = |ty: Option<Ty>| ty.is_some_and(|ty| !contains_iterator(&ty));
    match rvalue {
        Rvalue::Use { operand: op, .. }
        | Rvalue::UseRetag { operand: op }
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Repeat { operand: op, .. }
        | Rvalue::AggregateRangeTo { end: op, .. }
        | Rvalue::AggregateRangeFrom { start: op, .. } => operand(op),
        Rvalue::Binary { left, right, .. }
        | Rvalue::AggregateRange { start: left, end: right, .. } => operand(left) && operand(right),
        Rvalue::Cast { operand: op, ty, .. } | Rvalue::ReifyFnPtr { operand: op, ty, .. } => {
            free(operand_ty(tys, op)) && !contains_iterator(ty)
        }
        Rvalue::Discriminant { place: p } | Rvalue::Ref { place: p, .. } => place(p).is_some(),
        Rvalue::AddressOf { place: p, .. } | Rvalue::FakeAddressOf { place: p } => free(place(p)),
        Rvalue::AggregateStruct { ty, fields } => {
            !is_iterator_state(ty)
                && (!is_enumerate(ty) || starts_at_zero(fields))
                && fields.iter().all(operand)
        }
        Rvalue::AggregateTuple { fields }
        | Rvalue::AggregateArray { elems: fields, .. }
        | Rvalue::AggregateAdtEnum { fields, .. }
        | Rvalue::Aggregate { fields, .. } => fields.iter().all(operand),
        Rvalue::AggregateUnion { union_ty, val, .. } => {
            !contains_iterator(union_ty) && free(operand_ty(tys, val))
        }
        Rvalue::AggregateRawPtr { pointee_ty, data_ptr, meta, .. } => {
            !contains_iterator(pointee_ty)
                && free(operand_ty(tys, data_ptr))
                && free(operand_ty(tys, meta))
        }
        Rvalue::AggregateOption { payload, .. } => payload.as_deref().is_none_or(operand),
        Rvalue::AggregateOrdering { .. } => true,
        Rvalue::Unsupported => false,
    }
}

/// `Trusted.MirSemantics.stmtIteratorsOpaqueV2`.
fn statement_uses_valid(tys: &[Ty], stmt: &Statement) -> bool {
    if let Some((local, projection, value)) = stmt.as_assign() {
        return place_ty(tys, local, projection).is_some() && rvalue_uses_valid(tys, value);
    }
    let operand = |op: &Operand| operand_ty(tys, op).is_some();
    match stmt {
        Statement::PlaceMention { local, projection } => {
            place_ty(tys, *local, projection).is_some()
        }
        Statement::PlaceMentionPlace { place } | Statement::SetDiscriminant { place, .. } => {
            place_ty(tys, place.local, &place.projection).is_some()
        }
        Statement::IntrinsicAssume { cond } => operand(cond),
        Statement::IntrinsicCopyNonoverlapping { elem, src, dst, count } => {
            !contains_iterator(elem) && [src, dst, count].into_iter().all(operand)
        }
        Statement::StorageLive { .. } | Statement::StorageDead { .. } | Statement::Nop => true,
        _ => false,
    }
}

/// `Trusted.MirSemantics.coreCallTakesIteratorV2`.
const fn takes_iterator(op: &CoreCallOp) -> bool {
    matches!(
        op,
        CoreCallOp::SliceIter
            | CoreCallOp::SliceIntoIter
            | CoreCallOp::SliceEnumerate
            | CoreCallOp::SliceZip
            | CoreCallOp::SliceChunksExact
            | CoreCallOp::SliceWindows
            | CoreCallOp::SliceNext
            | CoreCallOp::SliceTake
            | CoreCallOp::SliceMap
            | CoreCallOp::IterChain
            | CoreCallOp::SliceTakeWhile
            | CoreCallOp::VecIntoIter
            | CoreCallOp::VecIntoIterRev
            | CoreCallOp::VecIntoIterNextBack
            | CoreCallOp::VecIntoIterNext
            | CoreCallOp::VecCollectOwned
            | CoreCallOp::Iterator { .. }
            | CoreCallOp::MemReplace { .. }
            | CoreCallOp::MemSwap { .. }
            | CoreCallOp::OptionTake { .. }
            | CoreCallOp::OptionUnwrap { .. }
    )
}

/// `Trusted.MirSemantics.termIteratorsOpaqueV2`.
fn terminator_uses_valid(tys: &[Ty], term: &Terminator) -> bool {
    let operands = |ops: &[Operand]| ops.iter().all(|op| operand_ty(tys, op).is_some());
    let place = |p: &Place| place_ty(tys, p.local, &p.projection);
    match term {
        Terminator::CoreCall { op, args, dst, .. } => {
            let free =
                |ty: Option<Ty>| ty.is_some_and(|ty| takes_iterator(op) || !contains_iterator(&ty));
            free(place(dst)) && args.iter().all(|arg| free(operand_ty(tys, arg)))
        }
        Terminator::Call { args, dst_local, dst_projection, .. }
        | Terminator::SysrootCall { args, dst_local, dst_projection, .. }
        | Terminator::CallNe { args, dst_local, dst_projection, .. }
        | Terminator::CallVia { args, dst_local, dst_projection, .. } => {
            place_ty(tys, *dst_local, dst_projection).is_some() && operands(args)
        }
        Terminator::VtableCall { args, dst_local, .. } => {
            place_ty(tys, *dst_local, &[]).is_some() && operands(args)
        }
        Terminator::OsSync { args, dst, .. } => place(dst).is_some() && operands(args),
        Terminator::CallIndirect { func, args, dst_local, dst_projection, .. } => {
            place_ty(tys, *dst_local, dst_projection).is_some()
                && operand_ty(tys, func).is_some()
                && operands(args)
        }
        Terminator::SwitchInt { operand, .. } | Terminator::Assert { cond: operand, .. } => {
            operand_ty(tys, operand).is_some()
        }
        Terminator::Drop { place: p, .. } => place(p).is_some(),
        Terminator::Goto { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => true,
    }
}

/// Whether a statement or terminator of `body` has a constant that holds the
/// private state of an iterator
/// (`Trusted.MirSemantics.blockHasIteratorConstV2`).
fn has_iterator_constant(body: &Body) -> bool {
    let is_state =
        |op: &Operand| matches!(op, Operand::Constant { ty, .. } if contains_iterator(ty));
    let mut intrinsics = body.blocks.iter().flat_map(|bb| &bb.statements);
    body_operands(body).any(is_state)
        || intrinsics.any(|stmt| match stmt {
            Statement::IntrinsicAssume { cond } => is_state(cond),
            Statement::IntrinsicCopyNonoverlapping { src, dst, count, .. } => {
                [src, dst, count].into_iter().any(is_state)
            }
            _ => false,
        })
}

/// `Trusted.MirSemantics.isCountingIteratorV2`.
fn is_counting_iterator(ty: &Ty) -> bool {
    is_enumerate(ty)
        || is_slice_iterator_state(ty)
            && matches!(ty, Ty::Struct(sty)
                if matches!(sty.fields.as_slice(), [_, Ty::Int(_)] | [_, Ty::Int(_), _]))
}

/// Whether `body` treats the private state of every iterator as an opaque
/// value, takes or returns no iterator that owns its items, and takes no
/// `Enumerate` or `ChunksExact`, matching
/// `Trusted.MirSemantics.bodyIteratorsOpaqueV2`.
pub(super) fn body_iterator_uses_valid_v2(body: &Body) -> bool {
    let tys = &body.local_tys;
    let signature = &tys[..tys.len().min(body.arg_count + 1)];
    let params = signature.get(1..).unwrap_or_default();
    !(tys.iter().any(contains_iterator) || has_iterator_constant(body))
        || (!body.is_external
            && !signature.iter().any(|ty| has_struct(ty, is_owning_iterator))
            && !params.iter().any(|ty| has_struct(ty, is_counting_iterator))
            && body.blocks.iter().all(|bb| {
                bb.statements.iter().all(|stmt| statement_uses_valid(tys, stmt))
                    && terminator_uses_valid(tys, &bb.terminator)
            }))
}
