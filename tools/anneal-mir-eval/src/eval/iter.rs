// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Iterator execution corresponding to MirSemantics.CoreContracts.

use CoreCallOp::*;

use super::*;

fn bad() -> FaultDetail {
    FaultDetail::unsupported("invalid CoreCallOp arguments or signature")
}

const INDEX: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn contains_cursor(ty: &Ty) -> bool {
    match ty {
        Ty::Struct(s) => s.slice_iterator || s.fields.iter().any(contains_cursor),
        Ty::Tuple { fields } => fields.iter().any(contains_cursor),
        Ty::AdtEnum(e) => e.variants.iter().any(contains_cursor),
        Ty::Ref { pointee: t, .. }
        | Ty::RawPtr { pointee: t, .. }
        | Ty::Box { pointee: t }
        | Ty::RecAdt { defn: t, .. }
        | Ty::Array { elem: t, .. }
        | Ty::Vec { elem: t }
        | Ty::Slice { elem: t }
        | Ty::Range { elem: t }
        | Ty::RangeTo { elem: t }
        | Ty::RangeFrom { elem: t }
        | Ty::Option { elem: t } => contains_cursor(t),
        _ => false,
    }
}

fn cursor_local(ty: &Ty) -> bool {
    let cursor = match ty {
        Ty::Ref { mutability: Mutability::Mut, pointee } => pointee.as_ref(),
        _ => ty,
    };
    iterator_item(cursor).is_ok()
}

// Logical cursors are private state. Mirror iteratorUsesValidFromV2,
// including mentions inside indices and projected destinations.
pub(super) fn uses_valid(body: &Body) -> bool {
    body.local_tys.iter().enumerate().all(|(id, ty)| {
        if !contains_cursor(ty) {
            return true;
        }
        if id <= body.arg_count || !cursor_local(ty) {
            return false;
        }
        let Ok(id) = u32::try_from(id) else { return false };
        body.blocks.iter().all(|bb| {
            let statements_ok = bb.statements.iter().all(|stmt| {
                if let Some((dst, proj, rv)) = stmt.as_assign() {
                    if !place_parts_mention_local_v2(dst, proj, id) && !rvalue_mentions_local_v2(rv, id) {
                        return true;
                    }
                    return proj.is_empty() && body.local_tys.get(dst as usize).is_some_and(cursor_local)
                        && match rv {
                            Rvalue::Use { operand, .. } | Rvalue::UseRetag { operand } =>
                                matches!(operand.as_place(), Some((_, [], true))),
                            Rvalue::Ref { mutability: Mutability::Mut, place } =>
                                matches!(place.projection.as_slice(), [] | [ProjectionElem::Deref]),
                            _ => false,
                        };
                }
                match stmt {
                    Statement::PlaceMention { local, projection } =>
                        projection.is_empty() || !place_parts_mention_local_v2(*local, projection, id),
                    Statement::PlaceMentionPlace { place } =>
                        place.projection.is_empty() || !place_mentions_local_v2(place, id),
                    Statement::SetDiscriminant { place, .. } => !place_mentions_local_v2(place, id),
                    Statement::StorageLive { .. } | Statement::StorageDead { .. } | Statement::Nop => true,
                    _ => false,
                }
            });
            statements_ok && (!terminator_mentions_local_v2(&bb.terminator, id)
                || matches!(&bb.terminator, Terminator::CoreCall {
                    op: SliceIter | SliceChunksExact | SliceEnumerate | SliceZip | SliceIntoIter | SliceNext,
                    args, dst, ..
                } if dst.projection.is_empty() && args.iter().all(|arg|
                    arg.as_place().is_none_or(|(_, proj, _)| proj.is_empty()))))
        })
    })
}

fn range(ty: &Ty) -> bool {
    match ty {
        Ty::Range { elem } => elem.is_usize(),
        Ty::Struct(s) => {
            s.fields == [INDEX, INDEX, Ty::Bool] && s.layout.field_offsets == [0, 8, 16]
        }
        _ => false,
    }
}

fn range_next(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    ty: &Ty,
    val: Val,
    mut place: MemPlace,
    endian: TargetEndian,
) -> Result<Option<Val>, FaultDetail> {
    let Val::Tuple(fields) = val else { return Err(bad()) };
    let (reverse, fields, ty) = match (ty, fields.as_slice()) {
        (Ty::Struct(s), [Val::Tuple(inner)])
            if s.fields.len() == 1 && s.layout.field_offsets == [0] =>
        {
            (true, inner.as_slice(), &s.fields[0])
        }
        _ => (false, fields.as_slice(), ty),
    };
    if !range(ty) {
        return Err(bad());
    }
    let [Val::Scalar(lo), Val::Scalar(hi), rest @ ..] = fields else { return Err(bad()) };
    let (lo, hi) = (lo.bits as u64, hi.bits as u64);
    let inclusive = match rest {
        [] => false,
        [Val::Bool(false)] => true,
        [Val::Bool(true)] => return Ok(None),
        _ => return Err(bad()),
    };
    if lo > hi || lo == hi && !inclusive {
        return Ok(None);
    }
    // A step changes a single field, preserving padding and provenance.
    let (item, offset, field, value) = if lo == hi {
        (lo, 16, Ty::Bool, Val::Bool(true))
    } else if reverse {
        (if inclusive { hi } else { hi - 1 }, 8, INDEX, Val::usize_val(hi - 1))
    } else {
        (lo, 0, INDEX, Val::usize_val(lo + 1))
    };
    place.offset = place.offset.checked_add(offset).ok_or_else(bad)?;
    store_indirect_tracked(mem, moved, endian, &field, place, &value, true)?;
    Ok(Some(Val::usize_val(item)))
}

pub(super) fn execute(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
    endian: TargetEndian,
) -> Result<CoreCallValue, FaultDetail> {
    let value = match (op, args) {
        (RangeInclusiveNew, [(a, x), (b, y)]) if a.is_usize() && b.is_usize() && range(dst) => {
            Val::Tuple(vec![x.clone(), y.clone(), Val::Bool(false)])
        }
        (RangeRev, [(t, v)])
            if range(t)
                && matches!(dst,Ty::Struct(s) if s.fields.as_slice()==core::slice::from_ref(t)) =>
        {
            Val::Tuple(vec![v.clone()])
        }
        (RangeIntoIter, [(t, v)])
            if t == dst
                && (range(t)
                    || matches!(t,Ty::Struct(s) if s.fields.len()==1 && range(&s.fields[0]))) =>
        {
            v.clone()
        }
        (
            RangeNext | SliceNext,
            [(t @ Ty::Ref { mutability: Mutability::Mut, pointee }, v @ Val::Ptr(ptr))],
        ) => {
            refs_valid_in_mem(mem, endian, t, v)?;
            let place =
                MemPlace { alloc_id: ptr.alloc_id.ok_or_else(bad)?, offset: ptr.offset_bytes };
            let val = load_indirect(mem, endian, pointee, place, true)?
                .ok_or_else(|| FaultDetail::undefined("uninitialized iterator"))?;
            let item = if matches!(op, RangeNext) {
                if !matches!(dst,Ty::Option{elem} if elem.is_usize()) {
                    return Err(bad());
                }
                range_next(mem, moved, pointee, val, place, endian)?
            } else {
                if !matches!(dst,Ty::Option{elem} if **elem==iterator_item(pointee)?) {
                    return Err(bad());
                }
                refs_valid_in_mem(mem, endian, pointee, &val)?;
                let mut spans = ref_access_spans(t, v);
                spans.extend(ref_access_spans(pointee, &val));
                if !spans_pairwise_disjoint(&spans) {
                    return Err(FaultDetail::undefined("aliased iterator state"));
                }
                let mut state = val;
                let item = slice_next(mem, pointee, &mut state)?;
                if item.is_some() {
                    store_indirect_tracked(mem, moved, endian, pointee, place, &state, true)?
                }
                item
            };
            Val::OptionVal(item.map(Box::new))
        }
        (SliceIter | SliceChunksExact | SliceIntoIter | SliceEnumerate | SliceZip, _) => {
            let result = make_iterator(op, args, dst)?;
            if let CoreCallValue::Returned(value) = &result {
                if !check_val(value, dst, true) {
                    return Err(bad());
                }
                refs_valid_in_mem(mem, endian, dst, value)?;
                if !spans_pairwise_disjoint(&ref_access_spans(dst, value)) {
                    return Err(FaultDetail::undefined("aliased slice iterators"));
                }
            }
            return Ok(result);
        }
        (X86Detect { .. }, []) if *dst == Ty::Bool => Val::Bool(false),
        _ => return slices(mem, moved, op, args, dst, endian),
    };
    if !check_val(&value, dst, true) {
        return Err(bad());
    }
    Ok(CoreCallValue::Returned(value))
}

fn slice(t: &Ty) -> Result<(&Ty, Mutability), FaultDetail> {
    let Ty::Ref { mutability, pointee } = t else { return Err(bad()) };
    let Ty::Slice { elem } = pointee.as_ref() else { return Err(bad()) };
    Ok((elem, *mutability))
}

fn width(elem: &Ty) -> Result<u64, FaultDetail> {
    layout_of_ty(elem, true).map(|l| l.size).ok_or_else(bad)
}

fn slices(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
    endian: TargetEndian,
) -> Result<CoreCallValue, FaultDetail> {
    for (t, v) in args {
        refs_valid_in_mem(mem, endian, t, v)?
    }
    let value = match (op, args) {
        (
            SliceIndexRangeFrom { elem, mutability },
            [
                (Ty::Ref { mutability: m, pointee }, Val::Ptr(ptr)),
                (Ty::RangeFrom { elem: i }, Val::RangeFrom(start)),
            ],
        ) if i.is_usize() && slice(dst)? == (elem, *mutability) && m == mutability => {
            let Ty::Array { elem: e, len } = pointee.as_ref() else { return Err(bad()) };
            if e.as_ref() != elem {
                return Err(bad());
            }
            if start > len {
                return Ok(CoreCallValue::Panicked("slice start out of bounds"));
            }
            slice_get_unchecked_check(mem, *ptr, *len, *start, *len, width(elem)?)?
        }
        (
            SliceIndexRangeTo { elem, mutability },
            [(t, Val::SlicePtr { ptr, len }), (Ty::RangeTo { elem: i }, Val::RangeTo(end))],
        ) if i.is_usize() && slice(t)? == (elem, *mutability) && t == dst => {
            if end > len {
                return Ok(CoreCallValue::Panicked("range end out of bounds"));
            }
            Val::slice_ptr(*ptr, *end)
        }
        (
            SliceIndexRange { elem, mutability },
            [
                (Ty::Ref { mutability: m, pointee }, v),
                (r @ Ty::Range { .. }, range @ Val::Tuple(bounds)),
            ],
        ) if slice(dst)? == (elem, *mutability) && m == mutability && check_val(range, r, true) => {
            let (ptr, len) = match (pointee.as_ref(), v) {
                (Ty::Array { elem: e, len }, Val::Ptr(ptr)) if e.as_ref() == elem => (*ptr, *len),
                (Ty::Slice { elem: e }, Val::SlicePtr { ptr, len }) if e.as_ref() == elem => {
                    (*ptr, *len)
                }
                _ => return Err(bad()),
            };
            let [Val::Scalar(a), Val::Scalar(b)] = bounds.as_slice() else { return Err(bad()) };
            if a.bits > b.bits || b.bits > u128::from(len) {
                return Ok(CoreCallValue::Panicked("slice index out of bounds"));
            }
            slice_get_unchecked_check(mem, ptr, len, a.bits as u64, b.bits as u64, width(elem)?)?
        }
        (
            SliceCopyFromSlice { elem },
            [(a, Val::SlicePtr { ptr: x, len }), (b, Val::SlicePtr { ptr: y, len: n })],
        ) if *elem == BYTE
            && slice(a)? == (elem, Mutability::Mut)
            && slice(b)? == (elem, Mutability::Shared)
            && *dst == Ty::Unit =>
        {
            if len != n {
                return Ok(CoreCallValue::Panicked("slice length mismatch"));
            }
            exec_ptr_copy_nonoverlapping(mem, moved, elem, *y, *x, *len)?;
            Val::Unit
        }
        (
            SliceAsChunks { elem, len: n } | SliceAsChunksMut { elem, len: n },
            [(t, Val::SlicePtr { ptr, len })],
        ) => {
            let m = if matches!(op, SliceAsChunksMut { .. }) {
                Mutability::Mut
            } else {
                Mutability::Shared
            };
            let Ty::Tuple { fields } = dst else { return Err(bad()) };
            let [a, b] = fields.as_slice() else { return Err(bad()) };
            if slice(t)? != (elem, m)
                || b != t
                || slice(a)? != (&Ty::Array { elem: Box::new(elem.clone()), len: *n }, m)
            {
                return Err(bad());
            }
            if *n == 0 {
                return Ok(CoreCallValue::Panicked("zero chunk size"));
            }
            let tail = ptr_add_in_mem(mem, width(elem)?, *ptr, len - len % n)?;
            Val::Tuple(vec![Val::slice_ptr(*ptr, len / n), Val::slice_ptr(tail, len % n)])
        }
        (
            SliceSplitAt { elem, mutability },
            [(t, Val::SlicePtr { ptr, len }), (i, Val::Scalar(mid))],
        ) if i.is_usize()
            && slice(t)? == (elem, *mutability)
            && matches!(dst,Ty::Tuple{fields} if fields==&[t.clone(),t.clone()]) =>
        {
            let n = mid.bits as u64;
            if n > *len {
                return Ok(CoreCallValue::Panicked("split out of bounds"));
            }
            let tail = ptr_add_in_mem(mem, width(elem)?, *ptr, n)?;
            Val::Tuple(vec![Val::slice_ptr(*ptr, n), Val::slice_ptr(tail, len - n)])
        }
        (
            SliceFirstChunk { elem, len: n } | SliceLastChunk { elem, len: n },
            [(t, Val::SlicePtr { ptr, len })],
        ) if slice(t)? == (elem, Mutability::Shared) => {
            let expected = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Array { elem: Box::new(elem.clone()), len: *n }),
            };
            if !matches!(dst,Ty::Option{elem} if **elem==expected) {
                return Err(bad());
            }
            Val::OptionVal(if n > len {
                None
            } else {
                let offset = if matches!(op, SliceLastChunk { .. }) { len - n } else { 0 };
                Some(Box::new(Val::Ptr(ptr_add_in_mem(mem, width(elem)?, *ptr, offset)?)))
            })
        }
        _ => return Err(bad()),
    };
    if !check_val(&value, dst, true) {
        return Err(bad());
    }
    refs_valid_in_mem(mem, endian, dst, &value)?;
    Ok(CoreCallValue::Returned(value))
}

// Iterator state is an unconsumed slice, optionally accompanied by
// an enumeration index, a chunk width or one or two more zip cursors.
fn iterator_item(t: &Ty) -> Result<Ty, FaultDetail> {
    let Ty::Struct(s) = t else { return Err(bad()) };
    if !s.slice_iterator {
        return Err(bad());
    }
    let element = |ty: &Ty| -> Result<Ty, FaultDetail> {
        let (elem, mutability) = slice(ty)?;
        let mut inner = elem;
        while let Ty::Array { elem, .. } = inner {
            inner = elem;
        }
        if !matches!(inner, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Unit | Ty::Ordering) {
            return Err(bad());
        }
        Ok(Ty::Ref { mutability, pointee: Box::new(elem.clone()) })
    };
    let pair = |a, b| Ty::Tuple { fields: vec![a, b] };
    match s.fields.as_slice() {
        [a] => element(a),
        [a, i] if i.is_usize() => Ok(pair(INDEX, element(a)?)),
        [a, i, Ty::Unit] if i.is_usize() && slice(a)?.1 == Mutability::Shared => {
            element(a)?;
            Ok(a.clone())
        }
        [a, b] => Ok(pair(element(a)?, element(b)?)),
        [a, b, c] => Ok(pair(pair(element(a)?, element(b)?), element(c)?)),
        _ => Err(bad()),
    }
}

fn make_iterator(
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
) -> Result<CoreCallValue, FaultDetail> {
    iterator_item(dst)?;
    let Ty::Struct(s) = dst else { return Err(bad()) };
    let fields = match (op, args) {
        (SliceIter, [(t, v)]) if slice(t).is_ok() => vec![(t.clone(), v.clone())],
        (SliceChunksExact, [(t, v), (i, Val::Scalar(w))])
            if i.is_usize() && slice(t)?.1 == Mutability::Shared =>
        {
            if w.bits == 0 {
                return Ok(CoreCallValue::Panicked("zero chunk width"));
            }
            vec![(t.clone(), v.clone()), (INDEX, Val::Scalar(*w)), (Ty::Unit, Val::Unit)]
        }
        (SliceIntoIter, [(t, v)]) if t == dst => return Ok(CoreCallValue::Returned(v.clone())),
        (SliceEnumerate | SliceZip, [(ty @ Ty::Struct(input), Val::Tuple(v)), rest @ ..]) => {
            iterator_item(ty)?;
            let mut fields: Vec<_> = input.fields.iter().cloned().zip(v.iter().cloned()).collect();
            let extra = match (op, rest) {
                (SliceEnumerate, []) if fields.len() == 1 => (INDEX, Val::usize_val(0)),
                (SliceZip, [(Ty::Struct(s), Val::Tuple(v))])
                    if s.slice_iterator
                        && s.fields.len() == 1
                        && v.len() == 1
                        && slice(&s.fields[0]).is_ok() =>
                {
                    (s.fields[0].clone(), v[0].clone())
                }
                (SliceZip, [(t, v)]) if slice(t).is_ok() => (t.clone(), v.clone()),
                _ => return Err(bad()),
            };
            fields.push(extra);
            fields
        }
        _ => return Err(bad()),
    };
    if !fields.iter().map(|(t, _)| t).eq(s.fields.iter()) {
        return Err(bad());
    }
    Ok(CoreCallValue::Returned(Val::Tuple(fields.into_iter().map(|(_, v)| v).collect())))
}

fn slice_next(mem: &MemoryState, t: &Ty, state: &mut Val) -> Result<Option<Val>, FaultDetail> {
    let (Ty::Struct(s), Val::Tuple(fields)) = (t, state) else { return Err(bad()) };
    let mut items = Vec::new();
    let chunks = matches!(fields.as_slice(), [_, _, Val::Unit]);
    let n = match fields.as_slice() {
        [_, Val::Scalar(n), Val::Unit] => n.bits as u64,
        _ => 1,
    };
    for (field, ty) in fields.iter_mut().zip(&s.fields) {
        let Val::SlicePtr { ptr, len } = field else { continue };
        if *len < n || n == 0 {
            return Ok(None);
        }
        let head = if chunks { Val::slice_ptr(*ptr, n) } else { Val::Ptr(*ptr) };
        *ptr = ptr_add_in_mem(mem, width(slice(ty)?.0)?, *ptr, n)?;
        *len -= n;
        items.push(head);
    }
    if let [_, index @ Val::Scalar(_)] = fields.as_mut_slice() {
        let Val::Scalar(n) = index else { unreachable!() };
        let next = Val::usize_val((n.bits as u64).wrapping_add(1));
        items.insert(0, core::mem::replace(index, next));
    }
    Ok(items.into_iter().reduce(|a, b| Val::Tuple(vec![a, b])))
}
