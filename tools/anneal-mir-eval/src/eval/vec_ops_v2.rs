// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `VecOp` and `BTreeSetOp`, and the part-by-part clone of values that own
//! buffers, matching `Trusted.MirSemantics.{VecContracts, CollectionContracts}`
//! and `cloneValV2` in `Trusted.MirSemantics.StructuralContracts`.

use alloc::{boxed::Box, vec, vec::Vec};

use super::{
    CoreCallValue, MoveTracker,
    cells_v2::{load_pointee, replace_pointee},
    heap_v2::{
        VecPlace, alloc_buffer, exec_heap_op_v2, is_ref, owned_layout, read, slice_of, write,
    },
    library_ops_v2::struct_cmp,
    options_v2::is_option,
    values_v2::{OpResult, int_arg, returned, signature_mismatch},
};
use crate::{
    ir::{BTreeSetOp, CoreCallOp, IntTy, Mutability, Ty, VecOp},
    memory::{
        MemoryState, TargetEndian, check_host_val_nodes, dangling_ptr, drop_value, encode_val,
        ptr_add_in_mem, read_elems, ref_valid_in_mem, values_disjoint,
    },
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, OrderingVal, PtrVal, Val, check_val, has_heap_handle_v2,
        is_data_ty_v2, is_owned_data_ty_v2, needs_drop_v2,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

fn ok_if(ok: bool) -> Checked {
    if ok { Ok(()) } else { Err(signature_mismatch()) }
}

fn usize_arg(arg: &(Ty, Val)) -> Checked<u64> {
    int_arg(arg, IntTy::USIZE).map(|sv| sv.bits as u64)
}

/// The pointer to element `idx` of the buffer of `vec`.
fn elem_ptr(vec: &VecPlace<'_>, idx: u64) -> PtrVal {
    PtrVal { offset_bytes: vec.ptr.offset_bytes + idx * vec.lay.size, ..vec.ptr }
}

/// Element `idx` of `vec` (`readBufElemV2`).
fn read_elem(
    mem: &MemoryState,
    endian: TargetEndian,
    vec: &VecPlace<'_>,
    idx: u64,
) -> Checked<Val> {
    let mut elems = read_elems(mem, endian, vec.elem, elem_ptr(vec, idx), 1)?;
    elems.pop().ok_or_else(signature_mismatch)
}

/// The panic of a call that owns `val`, which it drops while it unwinds. If
/// that frees a buffer, the model has no such outcome (`panicOwningV2`).
pub(super) fn panic_owning(
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
    reason: &'static str,
) -> OpResult {
    match drop_value(&mut MemoryState::new(0, Vec::new()), endian, ty, val) {
        Ok(()) => Ok(CoreCallValue::Panicked(reason)),
        Err(_) => Err(FaultDetail::unsupported("library call panics while it owns a buffer")),
    }
}

/// A `Vec` of `count` elements in a buffer of exactly their size
/// (`exactVecV2`).
fn exact_vec(ptr: PtrVal, elem_size: u64, count: u64) -> Val {
    Val::Vec { ptr, cap: if elem_size == 0 { 0 } else { count }, len: count }
}

/// Clone the `count` elements at `ptr` into a buffer of their size
/// (`cloneBufV2`).
fn clone_buffer(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    copies: bool,
    elem: &Ty,
    ptr: PtrVal,
    count: u64,
) -> Checked<PtrVal> {
    let lay = owned_layout(elem)?;
    if count * lay.size == 0 {
        return Ok(dangling_ptr(lay.align_log2));
    }
    let new = alloc_buffer(mem, lay, count)?;
    // `clonesBytesV2`
    if is_bytewise(elem) || (copies && !has_heap_handle_v2(elem)) {
        let bytes = read(mem, lay, ptr, count * lay.size)?;
        write(mem, moved, lay, new, 0, &bytes)?;
    } else {
        let vals = read_elems(mem, endian, elem, ptr, count)?;
        let clones = clone_vals(mem, moved, endian, copies, elem, &vals)?;
        write_elems(mem, moved, endian, elem, new, &clones)?;
    }
    Ok(new)
}

/// Whether `ty` is a scalar or an array of scalars (`isBytewiseTyV2`).
fn is_bytewise(ty: &Ty) -> bool {
    match ty {
        Ty::Int(_) | Ty::Float { .. } | Ty::Bool | Ty::Char => true,
        Ty::Array { elem, .. } => is_bytewise(elem),
        _ => false,
    }
}

fn encode_elems(endian: TargetEndian, elem: &Ty, vals: &[Val]) -> Checked<Vec<AllocByte>> {
    let bytes: Checked<Vec<Vec<_>>> =
        vals.iter().map(|val| encode_val(endian, elem, val, true)).collect();
    bytes.map(|bytes| bytes.concat())
}

fn write_elems(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    elem: &Ty,
    ptr: PtrVal,
    vals: &[Val],
) -> Checked {
    write(mem, moved, owned_layout(elem)?, ptr, 0, &encode_elems(endian, elem, vals)?)
}

fn clone_vals(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    copies: bool,
    ty: &Ty,
    vals: &[Val],
) -> Checked<Vec<Val>> {
    vals.iter().map(|val| clone_val(mem, moved, endian, copies, ty, val)).collect()
}

/// Clone `val` part by part. A clone never shares a buffer with the original
/// (`cloneValV2`).
pub(super) fn clone_val(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    copies: bool,
    ty: &Ty,
    val: &Val,
) -> Checked<Val> {
    let mut fields = |mem: &mut MemoryState, tys: &[Ty], vals: &[Val]| {
        ok_if(tys.len() == vals.len())?;
        let clones = tys.iter().zip(vals).map(|(t, v)| clone_val(mem, moved, endian, copies, t, v));
        clones.collect::<Checked<Vec<Val>>>().map(Val::Tuple)
    };
    match (ty, val) {
        (Ty::Vec { elem }, Val::Vec { ptr, len, .. }) => {
            let new = clone_buffer(mem, moved, endian, copies, elem, *ptr, *len)?;
            Ok(exact_vec(new, owned_layout(elem)?.size, *len))
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len }) => {
            let (elem, count) = match (pointee.as_ref(), len) {
                (Ty::Slice { elem }, Some(len)) => (elem.as_ref(), *len),
                (pt, None) => (pt, 1),
                _ => return Err(signature_mismatch()),
            };
            let new = clone_buffer(mem, moved, endian, copies, elem, *ptr, count)?;
            Ok(Val::BoxPtr { ptr: new, len: *len })
        }
        (Ty::Tuple { fields: tys }, Val::Tuple(vals)) => fields(mem, tys, vals),
        (Ty::Struct(sty), Val::Tuple(vals)) => fields(mem, &sty.fields, vals),
        (Ty::Option { .. }, Val::OptionVal(None)) => Ok(Val::OptionVal(None)),
        (Ty::Option { elem }, Val::OptionVal(Some(v))) => {
            let v = clone_val(mem, moved, endian, copies, elem, v)?;
            Ok(Val::OptionVal(Some(Box::new(v))))
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
            let vty = aty.variants.get(*variant).ok_or_else(signature_mismatch)?;
            let payload = clone_val(mem, moved, endian, copies, vty, payload)?;
            Ok(Val::AdtVal { variant: *variant, payload: Box::new(payload) })
        }
        (Ty::Array { elem, len }, Val::Array(vals)) => {
            ok_if(vals.len() as u64 == *len)?;
            clone_vals(mem, moved, endian, copies, elem, vals).map(Val::Array)
        }
        _ => ok_if(is_data_ty_v2(ty)).map(|()| val.clone()),
    }
}

/// `evalVecTruncate`.
fn truncate(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    mut vec: VecPlace<'_>,
    len: u64,
) -> OpResult {
    let old = vec.len;
    if len < old {
        vec.len = len;
        vec.store(mem, moved, endian)?;
        if needs_drop_v2(vec.elem) {
            for i in len..old {
                let val = read_elem(mem, endian, &vec, i)?;
                drop_value(mem, endian, vec.elem, &val)?;
            }
        }
    }
    returned(Val::Unit)
}

/// `evalVecInsertOutcome`.
fn insert(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    mut vec: VecPlace<'_>,
    idx: u64,
    val: &Val,
) -> OpResult {
    let mut bytes = encode_val(endian, vec.elem, val, true)?;
    if idx > vec.len {
        return panic_owning(endian, vec.elem, val, "Vec insertion index out of bounds");
    }
    let len = vec.len.checked_add(1);
    let grown = len.map_or(Ok(false), |len| vec.ensure_capacity(mem, moved, len))?;
    let Some(len) = len.filter(|_| grown) else {
        return panic_owning(endian, vec.elem, val, "Vec capacity overflow");
    };
    bytes.extend(read(mem, vec.lay, elem_ptr(&vec, idx), (vec.len - idx) * vec.lay.size)?);
    write(mem, moved, vec.lay, elem_ptr(&vec, idx), 0, &bytes)?;
    vec.len = len;
    vec.store(mem, moved, endian)?;
    returned(Val::Unit)
}

/// `evalVecRemoveOutcome`: take out element `idx` and close the gap with all
/// elements after it, or only with the last one if `swap`.
fn remove(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    mut vec: VecPlace<'_>,
    idx: u64,
    swap: bool,
) -> OpResult {
    if idx >= vec.len {
        return Ok(CoreCallValue::Panicked("Vec removal index out of bounds"));
    }
    let val = read_elem(mem, endian, &vec, idx)?;
    let src = if swap { vec.len - 1 } else { idx + 1 };
    let bytes = read(mem, vec.lay, elem_ptr(&vec, src), (vec.len - src) * vec.lay.size)?;
    write(mem, moved, vec.lay, elem_ptr(&vec, idx), 0, &bytes)?;
    vec.len -= 1;
    vec.store(mem, moved, endian)?;
    returned(val)
}

/// The elements that indexing a slice of `len` elements by a range over
/// `usize` selects, or `None` if it panics (`sliceRangeBoundsV2`).
fn range_bounds(len: u64, ty: &Ty, val: &Val) -> Checked<Option<(u64, u64)>> {
    let checked = |lo: u64, hi: u64| (lo <= hi && hi <= len).then_some((lo, hi));
    let bits = |val: &Val| match val {
        Val::Scalar(sv) => Ok(sv.truncated_bits() as u64),
        _ => Err(signature_mismatch()),
    };
    let to_end = |lo: Option<u64>, hi: u64| {
        if hi < len { checked(lo.unwrap_or(hi + 1), hi + 1) } else { None }
    };
    Ok(match (ty, val) {
        (Ty::Range { elem }, Val::Range { start, end }) if elem.is_usize() => checked(*start, *end),
        (Ty::RangeFrom { elem }, Val::RangeFrom(start)) if elem.is_usize() => checked(*start, len),
        (Ty::RangeTo { elem }, Val::RangeTo(end)) if elem.is_usize() => checked(0, *end),
        (Ty::Struct(sty), Val::Tuple(vals)) => match (sty.fields.as_slice(), vals.as_slice()) {
            ([s, e, Ty::Bool], [lo, hi, Val::Bool(exhausted)]) if s.is_usize() && e.is_usize() => {
                to_end((!exhausted).then_some(bits(lo)?), bits(hi)?)
            }
            ([e], [hi]) if e.is_usize() => to_end(Some(0), bits(hi)?),
            ([], []) => Some((0, len)),
            _ => return Err(signature_mismatch()),
        },
        _ => return Err(signature_mismatch()),
    })
}

/// `<ty as Default>::default()` (`defaultOwnedValV2`).
fn default_val(ty: &Ty) -> Checked<Val> {
    Ok(match ty {
        Ty::Int(ity) => super::values_v2::scalar(*ity, 0),
        Ty::Bool => Val::Bool(false),
        Ty::Vec { elem } => exact_vec(dangling_ptr(owned_layout(elem)?.align_log2), 0, 0),
        Ty::Option { .. } => Val::OptionVal(None),
        Ty::AdtEnum(aty) => match aty.variants.as_slice() {
            [Ty::Struct(none), Ty::Struct(some)]
                if none.fields.is_empty() && some.fields.len() == 1 =>
            {
                Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(Vec::new())) }
            }
            _ => return Err(signature_mismatch()),
        },
        _ => return Err(signature_mismatch()),
    })
}

/// `execVecOpOutcome`.
pub(super) fn exec_vec_op(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &VecOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let vec_mut = |mem: &MemoryState| {
        let arg = args.first().ok_or_else(signature_mismatch)?;
        VecPlace::read(mem, endian, arg, Mutability::Mut)
    };
    let to_vec_of =
        |elem: &Ty| ok_if(matches!(dst_ty, Ty::Vec { elem: e } if e.structural_eq(elem)));
    let is_unit = *dst_ty == Ty::Unit;
    match (op, args) {
        (VecOp::IsEmpty, [arg]) => {
            ok_if(*dst_ty == Ty::Bool)?;
            let vec = VecPlace::read(mem, endian, arg, Mutability::Shared)?;
            returned(Val::Bool(vec.len == 0))
        }
        (VecOp::Clear, [_]) => {
            ok_if(is_unit)?;
            let vec = vec_mut(mem)?;
            truncate(mem, moved, endian, vec, 0)
        }
        (VecOp::Truncate, [_, len]) => {
            ok_if(is_unit)?;
            let vec = vec_mut(mem)?;
            truncate(mem, moved, endian, vec, usize_arg(len)?)
        }
        (VecOp::Pop, [_]) => {
            let mut vec = vec_mut(mem)?;
            ok_if(is_option(dst_ty, vec.elem))?;
            let val = match vec.len.checked_sub(1) {
                None => None,
                Some(last) => {
                    let val = read_elem(mem, endian, &vec, last)?;
                    vec.len = last;
                    vec.store(mem, moved, endian)?;
                    Some(val)
                }
            };
            returned(match dst_ty {
                Ty::Option { .. } => Val::OptionVal(val.map(Box::new)),
                _ => Val::AdtVal {
                    variant: usize::from(val.is_some()),
                    payload: Box::new(Val::Tuple(val.into_iter().collect())),
                },
            })
        }
        (VecOp::Insert, [_, idx, (val_ty, val)]) => {
            let vec = vec_mut(mem)?;
            ok_if(is_unit && val_ty.structural_eq(vec.elem) && check_val(val, val_ty, true))?;
            insert(mem, moved, endian, vec, usize_arg(idx)?, val)
        }
        (VecOp::PushDrop, [arg, (val_ty, _)]) => {
            ok_if(val_ty.structural_eq(VecPlace::read(mem, endian, arg, Mutability::Mut)?.elem))?;
            // The panic drops the value (`evalVecPushDropOutcome`).
            match exec_heap_op_v2(mem, moved, &CoreCallOp::VecPush, args, dst_ty, endian)? {
                CoreCallValue::Panicked(_) => Err(FaultDetail::unsupported(
                    "Vec::push panics while it owns a value whose drop glue is not modeled",
                )),
                done => Ok(done),
            }
        }
        (VecOp::Remove | VecOp::SwapRemove, [_, idx]) => {
            let vec = vec_mut(mem)?;
            ok_if(dst_ty.structural_eq(vec.elem))?;
            remove(mem, moved, endian, vec, usize_arg(idx)?, matches!(op, VecOp::SwapRemove))
        }
        (VecOp::ExtendVec, [arg, src_arg]) => {
            let (tys, vals) =
                ([arg.0.clone(), src_arg.0.clone()], [arg.1.clone(), src_arg.1.clone()]);
            let [Ty::Ref { pointee: to, .. }, from] = &tys else {
                return Err(signature_mismatch());
            };
            ok_if(is_ref(from, Mutability::Shared, to))?;
            if !values_disjoint(mem, endian, &tys, &vals) {
                return Err(FaultDetail::unsupported("Vec extended by itself"));
            }
            let src = VecPlace::read(mem, endian, src_arg, Mutability::Shared)?;
            let slice =
                Ty::Ref { mutability: Mutability::Shared, pointee: slice_of(src.elem).into() };
            let args = [arg.clone(), (slice, Val::SlicePtr { ptr: src.ptr, len: src.len })];
            exec_heap_op_v2(mem, moved, &CoreCallOp::VecExtendFromSlice, &args, dst_ty, endian)
        }
        (VecOp::IndexRange { mutability }, [arg, (range_ty, range)]) => {
            let vec = VecPlace::read(mem, endian, arg, *mutability)?;
            let slice = slice_of(vec.elem);
            ok_if(is_ref(dst_ty, *mutability, &slice))?;
            ok_if(matches!(&arg.0, Ty::Ref { mutability: m, .. } if m == mutability))?;
            let Some((lo, hi)) = range_bounds(vec.len, range_ty, range)? else {
                return Ok(CoreCallValue::Panicked("range index out of bounds of a Vec"));
            };
            let ptr = if vec.lay.size == 0 {
                vec.ptr
            } else {
                ptr_add_in_mem(mem, vec.lay.size, vec.ptr, lo)?
            };
            let val = Val::SlicePtr { ptr, len: hi - lo };
            ref_valid_in_mem(mem, endian, *mutability, &slice, &val)?;
            returned(val)
        }
        (VecOp::FromElem { elem, copies, zeroes }, [(val_ty, val), count]) => {
            to_vec_of(elem)?;
            let lay = owned_layout(elem)?;
            ok_if(val_ty.structural_eq(elem) && check_val(val, elem, true))?;
            let count = usize_arg(count)?;
            let limit = TargetLayout::current().isize_max_bytes();
            if count.checked_mul(lay.size).is_none_or(|bytes| bytes >= limit) {
                return panic_owning(endian, elem, val, "Vec capacity overflow");
            }
            if count == 0 {
                drop_value(mem, endian, elem, val)?;
            }
            let ptr = alloc_buffer(mem, lay, count)?;
            if count * lay.size != 0 {
                check_host_val_nodes(count)?;
                let last = core::slice::from_ref(val);
                let clones = vec![val.clone(); count as usize - 1];
                let mut vals = clone_vals(mem, moved, endian, *copies, elem, &clones)?;
                vals.extend_from_slice(last);
                let mut bytes = encode_elems(endian, elem, &vals)?;
                let zero = AllocByte::Init { byte: 0, prov: None };
                if *zeroes && bytes.iter().all(|b| [zero, AllocByte::Uninit].contains(b)) {
                    bytes.fill(zero);
                }
                write(mem, moved, lay, ptr, 0, &bytes)?;
            }
            returned(exact_vec(ptr, lay.size, count))
        }
        (VecOp::FromSlice { elem, copies }, [(ty, val)]) => {
            to_vec_of(elem)?;
            let Val::SlicePtr { ptr, len } = val else { return Err(signature_mismatch()) };
            ok_if(is_ref(ty, Mutability::Shared, &slice_of(elem)) && is_owned_data_ty_v2(elem))?;
            ref_valid_in_mem(mem, endian, Mutability::Shared, &slice_of(elem), val)?;
            let new = clone_buffer(mem, moved, endian, *copies, elem, *ptr, *len)?;
            returned(exact_vec(new, owned_layout(elem)?.size, *len))
        }
        (VecOp::MemTake { ty }, [(arg_ty, dst)]) => {
            ok_if(is_ref(arg_ty, Mutability::Mut, ty) && dst_ty.structural_eq(ty))?;
            returned(replace_pointee(mem, moved, endian, ty, dst, &default_val(ty)?)?)
        }
        _ => Err(signature_mismatch()),
    }
}

/// Whether `ty` stands for `BTreeSet<elem>` (`isBTreeSetTyV2`).
fn is_set(ty: &Ty, elem: &Ty) -> bool {
    matches!(ty, Ty::Struct(sty)
        if matches!(sty.fields.as_slice(), [Ty::Vec { elem: e }] if e.structural_eq(elem))
            && sty.layout.field_offsets == [0])
}

/// Where `val` is or belongs among the ascending `elems`, and whether it is
/// there (`searchSetV2`).
fn search_set(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    elems: &[Val],
    val: &Val,
) -> Checked<(u64, bool)> {
    for (i, e) in elems.iter().enumerate() {
        match struct_cmp(mem, endian, elem, val, e)? {
            OrderingVal::Greater => {}
            ordering => return Ok((i as u64, ordering == OrderingVal::Equal)),
        }
    }
    Ok((elems.len() as u64, false))
}

/// `execBTreeSetOpOutcome`.
pub(super) fn exec_btree_set_op(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &BTreeSetOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    // With narrower pointers a set can hold more than its representation.
    ok_if(TargetLayout::current().pointer_bits == 64)?;
    let vec_of = |elem: &Ty| Ty::Vec { elem: Box::new(elem.clone()) };
    // A reference to the set is one to its only field.
    let set_arg = |wanted: Mutability, elem: &Ty| match args.first() {
        Some((Ty::Ref { mutability, pointee }, val))
            if *mutability == wanted && is_set(pointee, elem) =>
        {
            Ok((Ty::Ref { mutability: wanted, pointee: vec_of(elem).into() }, val.clone()))
        }
        _ => Err(signature_mismatch()),
    };
    match (op, args) {
        (BTreeSetOp::New { elem }, []) => {
            ok_if(is_set(dst_ty, elem))?;
            returned(Val::Tuple(vec![default_val(&vec_of(elem))?]))
        }
        (BTreeSetOp::Len { elem }, [_]) => {
            ok_if(dst_ty.is_usize())?;
            let set = set_arg(Mutability::Shared, elem)?;
            let vec = VecPlace::read(mem, endian, &set, Mutability::Shared)?;
            returned(Val::usize_val(vec.len))
        }
        (
            BTreeSetOp::Contains { elem },
            [_, (Ty::Ref { mutability: Mutability::Shared, pointee }, val)],
        ) => {
            ok_if(*dst_ty == Ty::Bool && pointee.structural_eq(elem))?;
            let set = set_arg(Mutability::Shared, elem)?;
            let vec = VecPlace::read(mem, endian, &set, Mutability::Shared)?;
            let val = load_pointee(mem, endian, Mutability::Shared, elem, val)?;
            let elems = read_elems(mem, endian, elem, vec.ptr, vec.len)?;
            returned(Val::Bool(search_set(mem, endian, elem, &elems, &val)?.1))
        }
        (BTreeSetOp::Insert { elem }, [_, (val_ty, val)]) => {
            ok_if(*dst_ty == Ty::Bool && val_ty.structural_eq(elem) && check_val(val, elem, true))?;
            let set = set_arg(Mutability::Mut, elem)?;
            let vec = VecPlace::read(mem, endian, &set, Mutability::Mut)?;
            let elems = read_elems(mem, endian, elem, vec.ptr, vec.len)?;
            let (idx, found) = search_set(mem, endian, elem, &elems, val)?;
            if found {
                drop_value(mem, endian, elem, val)?;
                return returned(Val::Bool(false));
            }
            Ok(match insert(mem, moved, endian, vec, idx, val)? {
                CoreCallValue::Returned(_) => CoreCallValue::Returned(Val::Bool(true)),
                panicked => panicked,
            })
        }
        _ => Err(signature_mismatch()),
    }
}
