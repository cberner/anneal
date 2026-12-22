// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The slice cursor in CoreContracts.lean stores the unconsumed suffix.
//! ChunksExact also stores the width and Enumerate stores the next index.

use CoreCallValue::{Panicked, Returned};

use super::*;
use crate::value::slice_iterator;

// Mirror bodyIteratorUsesValidV2. The cursor representation is private to the
// iterator contracts, even in blocks execution will never reach.
pub(super) fn uses_valid(body: &Body) -> bool {
    body.local_tys.iter().enumerate().all(|(idx, ty)| {
        if !crate::value::contains_iterator(ty) {
            return true;
        }
        let lid = idx as u32;
        idx > body.arg_count
            && iterator_local(ty)
            && body.blocks.iter().all(|bb| {
                bb.statements.iter().all(|stmt| statement_valid(&body.local_tys, lid, stmt))
                    && terminator_valid(lid, &bb.terminator)
            })
    })
}

fn iterator_local(ty: &Ty) -> bool {
    slice_iterator(ty)
        || matches!(ty,
        Ty::Ref { mutability: Mutability::Mut, pointee } if slice_iterator(pointee))
}

fn statement_valid(tys: &[Ty], lid: u32, stmt: &Statement) -> bool {
    if let Some((dst, projection, rv)) = stmt.as_assign() {
        if !place_parts_mention_local_v2(dst, projection, lid) && !rvalue_mentions_local_v2(rv, lid)
        {
            return true;
        }
        return projection.is_empty()
            && tys.get(dst as usize).is_some_and(iterator_local)
            && match rv {
                Rvalue::Use { operand, .. } | Rvalue::UseRetag { operand } => {
                    matches!(operand.as_place(), Some((_, [], true)))
                }
                Rvalue::Ref { mutability: Mutability::Mut, place } => {
                    matches!(place.projection.as_slice(), [] | [ProjectionElem::Deref])
                }
                _ => false,
            };
    }
    match stmt {
        Statement::PlaceMention { local, projection } => {
            projection.is_empty() || !place_parts_mention_local_v2(*local, projection, lid)
        }
        Statement::PlaceMentionPlace { place } => {
            place.projection.is_empty() || !place_mentions_local_v2(place, lid)
        }
        Statement::SetDiscriminant { place, .. } => !place_mentions_local_v2(place, lid),
        Statement::StorageLive { .. } | Statement::StorageDead { .. } | Statement::Nop => true,
        _ => false,
    }
}

fn terminator_valid(lid: u32, term: &Terminator) -> bool {
    !terminator_mentions_local_v2(term, lid)
        || matches!(term,
        Terminator::CoreCall {
            op: CoreCallOp::SliceIter | CoreCallOp::SliceChunksExact |
                CoreCallOp::SliceEnumerate | CoreCallOp::SliceZip |
                CoreCallOp::SliceIntoIter | CoreCallOp::SliceNext,
            args, dst, ..
        } if dst.projection.is_empty() && args.iter().all(|arg|
            arg.as_place().is_none_or(|(_, proj, _)| proj.is_empty())))
}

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
    if let (
        CoreCallOp::SliceNext,
        [(receiver @ Ty::Ref { mutability: Mutability::Mut, pointee }, pointer @ Val::Ptr(ptr))],
    ) = (op, args)
    {
        if !slice_iterator(pointee) {
            return Err(unsupported());
        }
        refs_valid_in_mem(mem, endian, receiver, pointer)?;
        let place =
            MemPlace { alloc_id: ptr.alloc_id.ok_or_else(unsupported)?, offset: ptr.offset_bytes };
        let state = load_indirect(mem, endian, pointee, place, true)?.ok_or_else(unsupported)?;
        refs_valid_in_mem(mem, endian, pointee, &state)?;
        let mut spans = ref_access_spans(receiver, pointer);
        spans.extend(ref_access_spans(pointee, &state));
        if !spans_pairwise_disjoint(&spans) {
            return Err(FaultDetail::undefined("slice iterator overlaps its referent"));
        }
        let (item, next) = advance(mem, pointee, state, dst)?;
        store_indirect_tracked(mem, moved, endian, pointee, place, &next, true)?;
        return Ok(Returned(item));
    }
    let Ty::Struct(s) = dst else { return Err(unsupported()) };
    if !slice_iterator(dst) {
        return Err(unsupported());
    }
    let mut zero = false;
    let value = match (op, args, s.fields.as_slice()) {
        (CoreCallOp::SliceIter, [(ty, val)], [field]) if ty == field => {
            Val::Tuple(vec![val.clone()])
        }
        (
            CoreCallOp::SliceChunksExact,
            [(ty, val), (w, Val::Scalar(width))],
            [field, size, Ty::Unit],
        ) if ty == field && w == size => {
            zero = width.bits == 0;
            Val::Tuple(vec![val.clone(), Val::Scalar(*width), Val::Unit])
        }
        (CoreCallOp::SliceZip, [(ty @ Ty::Struct(left), Val::Tuple(vs)), (right, r)], fields)
            if slice_iterator(ty)
                && fields.len() == left.fields.len() + 1
                && fields.iter().all(|f| matches!(f, Ty::Ref { .. }))
                && fields.starts_with(&left.fields) =>
        {
            let (last, value) = match (right, r) {
                (Ty::Struct(s), Val::Tuple(rs)) if slice_iterator(right) => {
                    let ([t], [v]) = (s.fields.as_slice(), rs.as_slice()) else {
                        return Err(unsupported());
                    };
                    (t, v)
                }
                _ => (right, r),
            };
            if fields.last() != Some(last) {
                return Err(unsupported());
            }
            let mut out = vs.clone();
            out.push(value.clone());
            Val::Tuple(out)
        }
        (CoreCallOp::SliceIntoIter, [(ty, val)], _) if ty == dst => val.clone(),
        (
            CoreCallOp::SliceEnumerate,
            [(ty @ Ty::Struct(inner), Val::Tuple(vs))],
            [field, count],
        ) if count.is_usize()
            && slice_iterator(ty)
            && inner.fields == core::slice::from_ref(field) =>
        {
            let [slice] = vs.as_slice() else { return Err(unsupported()) };
            Val::Tuple(vec![slice.clone(), Val::usize_val(0)])
        }
        _ => return Err(unsupported()),
    };
    if !check_val(&value, dst, true) {
        return Err(unsupported());
    }
    refs_valid_in_mem(mem, endian, dst, &value)?;
    if zero { Ok(Panicked("chunks_exact with zero width")) } else { Ok(Returned(value)) }
}

fn advance(
    mem: &MemoryState,
    ty: &Ty,
    mut state: Val,
    dst: &Ty,
) -> Result<(Val, Val), FaultDetail> {
    let (Ty::Struct(s), Val::Tuple(fields), Ty::Option { elem: item }) = (ty, &mut state, dst)
    else {
        return Err(unsupported());
    };
    if s.fields.len() >= 2 && s.fields.iter().all(|f| matches!(f, Ty::Ref { .. })) {
        let mut types = Vec::new();
        let mut heads = Vec::new();
        let mut tails = Vec::new();
        for (i, (source, v)) in s.fields.iter().zip(fields.iter()).enumerate() {
            let (Ty::Ref { mutability, pointee }, Val::SlicePtr { ptr, len }) = (source, v) else {
                return Err(unsupported());
            };
            let Ty::Slice { elem } = pointee.as_ref() else { return Err(unsupported()) };
            types.push(Ty::Ref { mutability: *mutability, pointee: elem.clone() });
            heads.push(Val::Ptr(*ptr));
            if *len > 0 {
                let layout = layout_of_ty(elem, true).ok_or_else(unsupported)?;
                tails.push(Val::SlicePtr {
                    ptr: ptr_add_in_mem(mem, layout.size, *ptr, 1)?,
                    len: len - 1,
                });
            }
            if i == 1 && s.fields.len() == 3 {
                types = vec![Ty::Tuple { fields: types }];
                heads = vec![Val::Tuple(heads)];
            }
        }
        if **item != (Ty::Tuple { fields: types }) {
            return Err(unsupported());
        }
        if tails.len() < fields.len() {
            return Ok((Val::OptionVal(None), state));
        }
        return Ok((Val::OptionVal(Some(Box::new(Val::Tuple(heads)))), Val::Tuple(tails)));
    }
    let Some(source @ Ty::Ref { mutability, pointee }) = s.fields.first() else {
        return Err(unsupported());
    };
    let Ty::Slice { elem } = pointee.as_ref() else { return Err(unsupported()) };
    let [Val::SlicePtr { ptr, len }, rest @ ..] = fields.as_mut_slice() else {
        return Err(unsupported());
    };
    let reference = Ty::Ref { mutability: *mutability, pointee: elem.clone() };
    let width = match (&*rest, item.as_ref()) {
        ([], t) if t == &reference => 1,
        ([Val::Scalar(_)], Ty::Tuple { fields }) if matches!(fields.as_slice(), [idx, t] if idx.is_usize() && *t == reference) => {
            1
        }
        ([Val::Scalar(w), Val::Unit], t) if t == source => w.bits as u64,
        _ => return Err(unsupported()),
    };
    if width == 0 || *len < width {
        return Ok((Val::OptionVal(None), state));
    }
    let head = match rest {
        [] => Val::Ptr(*ptr),
        [Val::Scalar(index)] => {
            let n = *index;
            index.bits = u128::from((index.bits as u64).checked_add(1).ok_or_else(unsupported)?);
            Val::Tuple(vec![Val::Scalar(n), Val::Ptr(*ptr)])
        }
        [_, Val::Unit] => Val::SlicePtr { ptr: *ptr, len: width },
        _ => return Err(unsupported()),
    };
    let layout = layout_of_ty(elem, true).ok_or_else(unsupported)?;
    *ptr = ptr_add_in_mem(mem, layout.size, *ptr, width)?;
    *len -= width;
    Ok((Val::OptionVal(Some(Box::new(head))), state))
}
