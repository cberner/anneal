// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Operations of `Vec` and `Box` in Profile v2, matching
//! `Trusted.MirSemantics.AllocContracts`.

use alloc::{boxed::Box, vec::Vec};

use super::{
    CoreCallValue, MoveTracker, store_indirect_tracked,
    values_v2::{OpResult, int_arg, returned, signature_mismatch},
    vec_ops_v2::panic_owning,
};
use crate::{
    ir::{CoreCallOp, IntTy, IntWidth, Mutability, Ty},
    memory::{
        LayoutData, MemPlace, MemoryState, TargetEndian, buffer_readable, dangling_ptr, encode_val,
        free_buffer, layout_of_ty, load_indirect, owned_buffer_valid, ptr_add_in_mem,
        ref_valid_in_mem, slice_from_raw_parts_check,
    },
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, PtrVal, UbClass, Val, check_val, has_provenance,
        is_copied_data_ty_v2, is_owned_data_ty_v2,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

const CAPACITY_OVERFLOW: CoreCallValue = CoreCallValue::Panicked("Vec capacity overflow");

pub(super) fn owned_layout(elem: &Ty) -> Checked<LayoutData> {
    layout_of_ty(elem, true)
        .filter(|_| is_owned_data_ty_v2(elem) && !elem.is_unsized())
        .ok_or_else(signature_mismatch)
}

pub(super) fn empty_vec(elem: &Ty) -> Checked<Val> {
    let ptr = dangling_ptr(owned_layout(elem)?.align_log2);
    Ok(Val::Vec { ptr, cap: 0, len: 0 })
}

/// The place that `ptr` points to, moved by `offset` bytes.
pub(super) fn place(ptr: PtrVal, offset: u64) -> Checked<MemPlace> {
    match (ptr.alloc_id, ptr.offset_bytes.checked_add(offset)) {
        (Some(alloc_id), Some(offset)) => Ok(MemPlace { alloc_id, offset }),
        _ => Err(FaultDetail::undefined_classified(
            UbClass::NullOrNoProvPtrAccess,
            "access through the pointer of an empty buffer",
        )),
    }
}

pub(super) fn read(
    mem: &MemoryState,
    lay: LayoutData,
    ptr: PtrVal,
    size: u64,
) -> Checked<Vec<AllocByte>> {
    if size == 0 { Ok(Vec::new()) } else { mem.read_bytes(place(ptr, 0)?, size, lay.align_log2) }
}

pub(super) fn write(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    lay: LayoutData,
    ptr: PtrVal,
    offset: u64,
    bytes: &[AllocByte],
) -> Checked {
    if bytes.is_empty() {
        return Ok(());
    }
    let place = place(ptr, offset)?;
    mem.write_bytes(place, lay.align_log2, bytes)?;
    moved.clear_bytes_span(place, bytes.len() as u64);
    Ok(())
}

/// Allocate a buffer for `count` elements (`allocHeapBuffer`). A buffer
/// without memory has a dangling pointer.
pub(super) fn alloc_buffer(mem: &mut MemoryState, lay: LayoutData, count: u64) -> Checked<PtrVal> {
    let size = count * lay.size;
    if size == 0 {
        return Ok(dangling_ptr(lay.align_log2));
    }
    let place = mem.try_allocate_stack(LayoutData { size, align_log2: lay.align_log2 })?;
    Ok(PtrVal {
        alloc_id: Some(place.alloc_id),
        offset_bytes: place.offset,
        width: IntWidth::Isize,
    })
}

/// Capacity of a `Vec` that has to grow to at least `min` elements, or `None`
/// if the buffer would exceed `isize::MAX` bytes (`vecGrowCap`).
fn grown_capacity(elem_size: u64, cur: u64, min: u64) -> Option<u64> {
    let limit = TargetLayout::current().isize_max_bytes();
    let fits = |count: u64| {
        count.checked_mul(elem_size).is_some_and(|bytes| bytes < limit).then_some(count)
    };
    let min_non_zero = match elem_size {
        1 => 8,
        2..=1024 => 4,
        _ => 1,
    };
    fits(min)?;
    fits(cur.checked_mul(2)?.max(min).max(min_non_zero))
}

/// A `Vec` in memory (`VecModel`).
pub(super) struct VecPlace<'a> {
    vec_ty: &'a Ty,
    pub(super) elem: &'a Ty,
    pub(super) lay: LayoutData,
    place: MemPlace,
    pub(super) ptr: PtrVal,
    cap: u64,
    pub(super) len: u64,
}

impl<'a> VecPlace<'a> {
    /// Read the `Vec` behind the reference `arg` (`readVecFromRef`).
    pub(super) fn read(
        mem: &MemoryState,
        endian: TargetEndian,
        arg: &'a (Ty, Val),
        mutability: Mutability,
    ) -> Checked<Self> {
        let (Ty::Ref { mutability: arg_mut, pointee }, val @ Val::Ptr(self_ptr)) = arg else {
            return Err(signature_mismatch());
        };
        let vec_ty = pointee.as_ref();
        let Ty::Vec { elem } = vec_ty else { return Err(signature_mismatch()) };
        if mutability == Mutability::Mut && *arg_mut != Mutability::Mut {
            return Err(signature_mismatch());
        }
        let lay = if crate::value::is_borrowing_vec(vec_ty) {
            layout_of_ty(elem, true).ok_or_else(signature_mismatch)?
        } else {
            owned_layout(elem)?
        };
        ref_valid_in_mem(mem, endian, mutability, vec_ty, val)?;
        let place = place(*self_ptr, 0)?;
        match load_indirect(mem, endian, vec_ty, place, true)? {
            Some(Val::Vec { ptr, cap, len }) => {
                Ok(Self { vec_ty, elem, lay, place, ptr, cap, len })
            }
            _ => Err(FaultDetail::undefined("reference to an invalid Vec")),
        }
    }

    pub(super) fn store(
        &self,
        mem: &mut MemoryState,
        moved: &mut MoveTracker<'_>,
        endian: TargetEndian,
    ) -> Checked {
        let val = Val::Vec { ptr: self.ptr, cap: self.cap, len: self.len };
        store_indirect_tracked(mem, moved, endian, self.vec_ty, self.place, &val, true)
    }

    /// Make room for `min` elements in total, moving the buffer if it is too
    /// small (`ensureVecCapacityOutcome`). `false` means that the capacity
    /// overflows, which panics. Elements without a size need no buffer, but
    /// the target's `usize` has to hold their number.
    pub(super) fn ensure_capacity(
        &mut self,
        mem: &mut MemoryState,
        moved: &mut MoveTracker<'_>,
        min: u64,
    ) -> Checked<bool> {
        if self.lay.size == 0 {
            return Ok(min <= TargetLayout::current().usize_max());
        }
        if min <= self.cap {
            return Ok(true);
        }
        let Some(cap) = grown_capacity(self.lay.size, self.cap, min) else { return Ok(false) };
        let contents = read(mem, self.lay, self.ptr, self.len * self.lay.size)?;
        if self.cap != 0 {
            free_buffer(mem, self.ptr)?;
        }
        self.ptr = alloc_buffer(mem, self.lay, cap)?;
        self.cap = cap;
        write(mem, moved, self.lay, self.ptr, 0, &contents)?;
        Ok(true)
    }

    /// Append `count` elements, given their bytes.
    fn append(
        mut self,
        mem: &mut MemoryState,
        moved: &mut MoveTracker<'_>,
        endian: TargetEndian,
        count: u64,
        bytes: &[AllocByte],
    ) -> OpResult {
        let Some(len) = self.len.checked_add(count) else { return Ok(CAPACITY_OVERFLOW) };
        if !self.ensure_capacity(mem, moved, len)? {
            return Ok(CAPACITY_OVERFLOW);
        }
        write(mem, moved, self.lay, self.ptr, self.len * self.lay.size, bytes)?;
        self.len = len;
        self.store(mem, moved, endian)?;
        returned(Val::Unit)
    }

    /// `&vec[index]` or `&mut vec[index]` (`evalVecIndexOutcome`).
    fn index(
        &self,
        mem: &MemoryState,
        endian: TargetEndian,
        mutability: Mutability,
        index: u64,
    ) -> OpResult {
        if index >= self.len {
            return Ok(CoreCallValue::Panicked("Vec index out of bounds"));
        }
        let ptr = if self.lay.size == 0 {
            self.ptr
        } else {
            ptr_add_in_mem(mem, self.lay.size, self.ptr, index)?
        };
        let elem = Val::Ptr(ptr);
        ref_valid_in_mem(mem, endian, mutability, self.elem, &elem)?;
        returned(elem)
    }
}

fn mut_or_shared(is_mut: bool) -> Mutability {
    if is_mut { Mutability::Mut } else { Mutability::Shared }
}

pub(super) fn is_ref(ty: &Ty, mutability: Mutability, pointee: &Ty) -> bool {
    matches!(ty, Ty::Ref { mutability: m, pointee: p }
        if *m == mutability && p.structural_eq(pointee))
}

pub(super) fn slice_of(elem: &Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem.clone()) }
}

/// The bytes of `count` elements that a `Clone` copies. Only plain data is
/// cloned this way.
fn clone_bytes(
    mem: &MemoryState,
    elem: &Ty,
    lay: LayoutData,
    ptr: PtrVal,
    count: u64,
) -> Checked<Vec<AllocByte>> {
    if !is_copied_data_ty_v2(elem) {
        return Err(signature_mismatch());
    }
    read(mem, lay, ptr, count * lay.size)
}

/// `Box<[T]>` from a `Vec<T>`: spare capacity is given back by moving the
/// elements to a buffer of their size (`evalBoxFromVec`).
fn box_from_vec(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    elem: &Ty,
    (ptr, cap, len): (PtrVal, u64, u64),
) -> OpResult {
    let lay = owned_layout(elem)?;
    owned_buffer_valid(mem, endian, true, elem, ptr, cap, len)?;
    if lay.size == 0 || cap == len {
        return returned(Val::BoxPtr { ptr, len: Some(len) });
    }
    let contents = read(mem, lay, ptr, len * lay.size)?;
    free_buffer(mem, ptr)?;
    let ptr = alloc_buffer(mem, lay, len)?;
    write(mem, moved, lay, ptr, 0, &contents)?;
    returned(Val::BoxPtr { ptr, len: Some(len) })
}

/// See readDequeV2, growDequeV2 and writeRingV2 in AllocContracts.
fn deque_op(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst: &Ty,
) -> OpResult {
    let [(recv @ Ty::Ref { mutability, pointee }, p @ Val::Ptr(at)), rest @ ..] = args else {
        return Err(signature_mismatch());
    };
    let (vec_ty, elem) = crate::value::ring_storage(pointee).ok_or_else(signature_mismatch)?;
    let iter = matches!(op, CoreCallOp::SliceIter);
    let query = matches!(op, CoreCallOp::DequeLen) || iter;
    if query != (*mutability == Mutability::Shared)
        || (iter && !crate::value::is_ring_cursor(dst))
        || (query && !iter && !dst.is_usize())
        || (!query && *dst != Ty::Unit)
    {
        return Err(signature_mismatch());
    }
    ref_valid_in_mem(mem, endian, *mutability, pointee, p)?;
    let header = place(*at, 0)?;
    let Some(Val::Tuple(parts)) = load_indirect(mem, endian, pointee, header, true)? else {
        return Err(FaultDetail::undefined("invalid deque reference"));
    };
    let [Val::Vec { ptr, cap, len: head }, Val::Scalar(n)] = parts.as_slice() else {
        return Err(signature_mismatch());
    };
    let len = n.bits as u64;
    if len > *cap || (*head != 0 && head >= cap) {
        return Err(FaultDetail::undefined("invalid deque bounds"));
    }
    let mut head = *head;
    // Preserve the complete old allocation, including any wrapped part.
    let lay = owned_layout(elem)?;
    let mut buf = VecPlace { vec_ty, elem, lay, place: header, ptr: *ptr, cap: *cap, len: *cap };
    let mut retire = None;
    let (extra, data) = match (op, rest) {
        (CoreCallOp::SliceIter, []) => {
            let start = if len == 0 { 0 } else { head };
            let first = len.min(cap - start);
            let q = ptr_add_in_mem(mem, 32, *ptr, start)?;
            let v = Val::Tuple(alloc::vec![
                Val::SlicePtr { ptr: q, len: first },
                Val::SlicePtr { ptr: *ptr, len: len - first },
            ]);
            super::slices_v2::check_payload_valid(mem, endian, dst, &v)?;
            return returned(v);
        }
        (CoreCallOp::DequeLen, []) => return returned(Val::usize_val(len)),
        (CoreCallOp::DequeReserve, [arg]) => (int_arg(arg, IntTy::USIZE)?.bits as u64, Vec::new()),
        (CoreCallOp::DequePushFront, [(ty, val)])
            if crate::value::is_range_pair(ty) && check_val(val, ty, true) =>
        {
            (1, encode_val(endian, ty, val, true)?)
        }
        (
            CoreCallOp::DequeExtend,
            [(ty @ Ty::Vec { elem }, v @ Val::Vec { ptr: q, cap: c, len: n })],
        ) if crate::value::is_range_pair(elem) => {
            crate::memory::owned_valid(mem, endian, true, ty, v)?;
            if !crate::memory::values_disjoint(
                mem,
                endian,
                &[recv.clone(), ty.clone()],
                &[p.clone(), v.clone()],
            ) || (*c != 0 && q.alloc_id == ptr.alloc_id)
            {
                return Err(FaultDetail::undefined("overlapping deque and vector"));
            }
            if *c != 0 {
                retire = Some(*q);
            }
            let bytes = read(mem, lay, *q, n * 32)?;
            if has_provenance(&bytes) {
                return Err(signature_mismatch());
            }
            (*n, bytes)
        }
        _ => return Err(signature_mismatch()),
    };
    let need = len.checked_add(extra);
    let grown = need.map_or(Ok(false), |need| buf.ensure_capacity(mem, moved, need))?;
    let Some(need) = need.filter(|_| grown) else {
        // An extension drops its source (`panicOwningV2`).
        return match (op, rest) {
            (CoreCallOp::DequeExtend, [(ty, v)]) => {
                panic_owning(endian, ty, v, "deque capacity overflow")
            }
            _ => Ok(CAPACITY_OVERFLOW),
        };
    };
    if buf.cap != *cap && head + len > *cap {
        let first = cap - head;
        let last = len - first;
        let (src, dst, count) = if first > last && buf.cap - cap >= last {
            (0, *cap, last)
        } else {
            let old = head;
            head = buf.cap - first;
            (old, head, first)
        };
        let bytes = mem.read_bytes(place(buf.ptr, src * 32)?, count * 32, 3)?;
        write(mem, moved, lay, buf.ptr, dst * 32, &bytes)?;
    }
    let count = if data.is_empty() { len } else { need };
    if !data.is_empty() {
        let start = if matches!(op, CoreCallOp::DequePushFront) {
            head = (head + buf.cap - 1) % buf.cap;
            head
        } else {
            (head + len) % buf.cap
        };
        let room = ((buf.cap - start) * 32).min(data.len() as u64);
        let (first, last) = data.split_at(room as usize);
        write(mem, moved, lay, buf.ptr, start * 32, first)?;
        write(mem, moved, lay, buf.ptr, 0, last)?;
    }
    buf.len = head;
    buf.store(mem, moved, endian)?;
    store_indirect_tracked(
        mem,
        moved,
        endian,
        &Ty::Int(IntTy::USIZE),
        place(*at, 24)?,
        &Val::usize_val(count),
        true,
    )?;
    if let Some(q) = retire {
        free_buffer(mem, q)?;
    }
    returned(Val::Unit)
}

/// Evaluate one of the operations of this module.
pub(super) fn exec_heap_op_v2(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let ok_if = |ok: bool| if ok { Ok(()) } else { Err(signature_mismatch()) };
    let usize_arg = |arg: &(Ty, Val)| int_arg(arg, IntTy::USIZE).map(|sv| sv.bits as u64);
    let is_unit = *dst_ty == Ty::Unit;
    match (op, args) {
        (
            CoreCallOp::SliceIter
            | CoreCallOp::DequeLen
            | CoreCallOp::DequeReserve
            | CoreCallOp::DequePushFront
            | CoreCallOp::DequeExtend,
            _,
        ) => deque_op(mem, moved, endian, op, args, dst_ty),
        (CoreCallOp::VecNew { elem }, []) => {
            ok_if(matches!(dst_ty, Ty::Vec { elem: e } if e.structural_eq(elem)))?;
            returned(empty_vec(elem)?)
        }
        (CoreCallOp::VecWithCapacity { elem }, [cap]) => {
            ok_if(matches!(dst_ty, Ty::Vec { elem: e } if e.structural_eq(elem)))?;
            let lay = if crate::value::is_stored_pair(elem) || crate::value::is_byte_cow(elem) {
                layout_of_ty(elem, true).ok_or_else(signature_mismatch)?
            } else {
                owned_layout(elem)?
            };
            let cap = usize_arg(cap)?;
            let limit = TargetLayout::current().isize_max_bytes();
            if cap.checked_mul(lay.size).is_none_or(|bytes| bytes >= limit) {
                return Ok(CAPACITY_OVERFLOW);
            }
            let ptr = alloc_buffer(mem, lay, cap)?;
            returned(Val::Vec { ptr, cap: if lay.size == 0 { 0 } else { cap }, len: 0 })
        }
        (CoreCallOp::VecLen, [arg]) => {
            ok_if(dst_ty.is_usize())?;
            returned(Val::usize_val(VecPlace::read(mem, endian, arg, Mutability::Shared)?.len))
        }
        (
            CoreCallOp::VecIsEmpty,
            [arg @ (Ty::Ref { mutability: Mutability::Shared, pointee }, _)],
        ) => {
            ok_if(
                *dst_ty == Ty::Bool
                    && matches!(&**pointee, Ty::Vec { elem }
                if elem.is_usize() || crate::value::is_path_element(elem)),
            )?;
            let vec = VecPlace::read(mem, endian, arg, Mutability::Shared)?;
            returned(Val::Bool(vec.len == 0))
        }
        (CoreCallOp::VecClearWord, [arg]) => {
            ok_if(
                is_unit
                    && matches!(crate::value::mut_pointee(&arg.0),
                Some(Ty::Vec { elem }) if elem.is_usize()),
            )?;
            let mut vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            // Words need no drop glue. Keep the buffer and its capacity.
            vec.len = 0;
            vec.store(mem, moved, endian)?;
            returned(Val::Unit)
        }
        (CoreCallOp::VecTakeWord, [(ty, dst)]) => {
            let Ty::Vec { elem } = dst_ty else { return Err(signature_mismatch()) };
            ok_if(elem.is_usize() && is_ref(ty, Mutability::Mut, dst_ty))?;
            let empty = empty_vec(elem)?;
            returned(super::cells_v2::replace_pointee(mem, moved, endian, dst_ty, dst, &empty)?)
        }
        (CoreCallOp::VecPop, [arg]) => {
            let mut vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            ok_if(
                (crate::value::is_path_element(vec.elem)
                    || crate::value::is_storage_record(vec.elem)
                    || crate::value::is_spliced_child(vec.elem))
                    && super::options_v2::is_option_enum(dst_ty, vec.elem),
            )?;
            let value = if vec.len == 0 {
                Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(Vec::new())) }
            } else {
                vec.len -= 1;
                vec.store(mem, moved, endian)?;
                let last = ptr_add_in_mem(mem, vec.lay.size, vec.ptr, vec.len)?;
                let item = load_indirect(mem, endian, vec.elem, place(last, 0)?, true)?
                    .ok_or_else(|| FaultDetail::undefined("uninitialized Vec::pop element"))?;
                Val::AdtVal { variant: 1, payload: Box::new(Val::Tuple(alloc::vec![item])) }
            };
            returned(value)
        }
        (CoreCallOp::VecPush | CoreCallOp::VecPushPath, [arg, (val_ty, val)]) => {
            let vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            ok_if(
                crate::value::is_path_element(vec.elem) == matches!(op, CoreCallOp::VecPushPath),
            )?;
            let immediate = crate::value::is_stored_pair(vec.elem)
                && matches!(val_ty, Ty::Tuple { fields }
                    if fields.len() == 2 && fields.iter().all(crate::value::is_shared_bytes));
            ok_if(
                is_unit
                    && (val_ty.structural_eq(vec.elem) || immediate)
                    && check_val(val, vec.elem, true),
            )?;
            if crate::value::is_borrowing_vec(vec.vec_ty) {
                let tys = [arg.0.clone(), vec.elem.clone()];
                let vals = [arg.1.clone(), val.clone()];
                let loans_ok = || {
                    crate::memory::entry_ownership_ok(mem, endian, &tys, &vals)
                        && crate::memory::values_disjoint(mem, endian, &tys, &vals)
                };
                crate::memory::refs_valid_in_mem(mem, endian, vec.elem, val)
                    .and_then(|()| match loans_ok() {
                        true => Ok(()),
                        false => Err(FaultDetail::undefined("overlapping Vec::push loans")),
                    })
                    .map_err(|err| {
                        let held = crate::memory::Held { mem, endian, tys: &tys, vals: &vals };
                        crate::memory::values_fault(held, err)
                    })?;
            }
            let bytes = encode_val(endian, vec.elem, val, true)?;
            let elem = vec.elem;
            match vec.append(mem, moved, endian, 1, &bytes)? {
                CoreCallValue::Panicked(reason) => panic_owning(endian, elem, val, reason),
                done => Ok(done),
            }
        }
        (CoreCallOp::VecResize, [arg, len, (val_ty, val)]) => {
            let mut vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            ok_if(
                is_unit
                    && is_copied_data_ty_v2(vec.elem)
                    && val_ty.structural_eq(vec.elem)
                    && check_val(val, val_ty, true),
            )?;
            let len = usize_arg(len)?;
            let Some(count) = len.checked_sub(vec.len).filter(|count| *count != 0) else {
                vec.len = len;
                vec.store(mem, moved, endian)?;
                return returned(Val::Unit);
            };
            if !vec.ensure_capacity(mem, moved, len)? {
                return Ok(CAPACITY_OVERFLOW);
            }
            // The allocation has bounded the number of bytes to fill.
            let copies = if vec.lay.size == 0 { 0 } else { count as usize };
            let bytes = encode_val(endian, vec.elem, val, true)?.repeat(copies);
            vec.append(mem, moved, endian, count, &bytes)
        }
        (CoreCallOp::VecExtendMove, [arg, (src, v @ Val::Vec { ptr, cap, len })]) => {
            let dest = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            ok_if(
                is_unit
                    && dest.vec_ty.structural_eq(src)
                    && crate::value::is_spliced_child(dest.elem),
            )?;
            crate::memory::owned_valid(mem, endian, true, src, v)?;
            if !crate::memory::values_disjoint(
                mem,
                endian,
                &[arg.0.clone(), src.clone()],
                &[arg.1.clone(), v.clone()],
            ) || (*cap != 0 && ptr.alloc_id == dest.ptr.alloc_id)
            {
                return Err(FaultDetail::undefined("overlapping Vec::extend owners"));
            }
            let bytes = read(mem, dest.lay, *ptr, len * dest.lay.size)?;
            let result = dest.append(mem, moved, endian, *len, &bytes)?;
            if let CoreCallValue::Panicked(reason) = result {
                return panic_owning(endian, src, v, reason);
            }
            if *cap != 0 {
                free_buffer(mem, *ptr)?;
            }
            Ok(result)
        }
        (
            CoreCallOp::VecExtendFromSlice,
            [arg, (Ty::Ref { pointee, .. }, Val::SlicePtr { ptr: src, len: count })],
        ) => {
            let mut vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            ok_if(is_unit && pointee.structural_eq(&slice_of(vec.elem)))?;
            buffer_readable(mem, endian, false, vec.elem, *src, *count, *count)?;
            let Some(len) = vec.len.checked_add(*count) else { return Ok(CAPACITY_OVERFLOW) };
            if !vec.ensure_capacity(mem, moved, len)? {
                return Ok(CAPACITY_OVERFLOW);
            }
            // The source is read after the buffer has moved, so a slice of the
            // old buffer dangles.
            let bytes = clone_bytes(mem, vec.elem, vec.lay, *src, *count)?;
            let (size, end) = (bytes.len() as u64, vec.ptr.offset_bytes + vec.len * vec.lay.size);
            let same_buffer = src.alloc_id.is_some() && src.alloc_id == vec.ptr.alloc_id;
            if same_buffer && src.offset_bytes < end + size && end < src.offset_bytes + size {
                return Err(FaultDetail::undefined_classified(
                    UbClass::OverlappingMemoryCopy,
                    "Vec extended from the end of its own buffer",
                ));
            }
            vec.append(mem, moved, endian, *count, &bytes)
        }
        (CoreCallOp::VecIndexRange, [arg, (idx, val)])
            if matches!(idx, Ty::Range { .. } | Ty::RangeFrom { .. } | Ty::RangeTo { .. }) =>
        {
            let vec = VecPlace::read(mem, endian, arg, Mutability::Shared)?;
            let slice = slice_of(vec.elem);
            ok_if(
                is_ref(dst_ty, Mutability::Shared, &slice)
                    && (*vec.elem == Ty::Int(IntTy::U8) || crate::value::is_stored_pair(vec.elem)),
            )?;
            ref_valid_in_mem(
                mem,
                endian,
                Mutability::Shared,
                &slice,
                &Val::SlicePtr { ptr: vec.ptr, len: vec.len },
            )?;
            let (elem, start, end) = match (idx, val) {
                (Ty::Range { elem }, Val::Range { start, end }) => (elem, *start, *end),
                (Ty::RangeFrom { elem }, Val::RangeFrom(start)) => (elem, *start, vec.len),
                (Ty::RangeTo { elem }, Val::RangeTo(end)) => (elem, 0, *end),
                _ => return Err(signature_mismatch()),
            };
            ok_if(elem.is_usize())?;
            if start > end || end > vec.len {
                return Ok(CoreCallValue::Panicked("Vec range out of bounds"));
            }
            let ptr = ptr_add_in_mem(mem, vec.lay.size, vec.ptr, start)?;
            returned(Val::SlicePtr { ptr, len: end - start })
        }
        (CoreCallOp::VecIndex | CoreCallOp::VecIndexMut, [arg, index]) => {
            let mutability = mut_or_shared(matches!(op, CoreCallOp::VecIndexMut));
            let vec = VecPlace::read(mem, endian, arg, mutability)?;
            ok_if(is_ref(dst_ty, mutability, vec.elem))?;
            vec.index(mem, endian, mutability, usize_arg(index)?)
        }
        (CoreCallOp::VecDeref | CoreCallOp::VecDerefMut, [arg]) => {
            let mutability = mut_or_shared(matches!(op, CoreCallOp::VecDerefMut));
            let vec = VecPlace::read(mem, endian, arg, mutability)?;
            let slice = slice_of(vec.elem);
            ok_if(is_ref(dst_ty, mutability, &slice))?;
            let val = Val::SlicePtr { ptr: vec.ptr, len: vec.len };
            ref_valid_in_mem(mem, endian, mutability, &slice, &val)?;
            returned(val)
        }
        (CoreCallOp::VecReserve, [arg, additional]) => {
            let mut vec = VecPlace::read(mem, endian, arg, Mutability::Mut)?;
            ok_if(is_unit)?;
            let Some(min) = vec.len.checked_add(usize_arg(additional)?) else {
                return Ok(CAPACITY_OVERFLOW);
            };
            if !vec.ensure_capacity(mem, moved, min)? {
                return Ok(CAPACITY_OVERFLOW);
            }
            vec.store(mem, moved, endian)?;
            returned(Val::Unit)
        }
        (CoreCallOp::BoxFromVec, [(Ty::Vec { elem }, Val::Vec { ptr, cap, len })]) => {
            ok_if(matches!(dst_ty, Ty::Box { pointee } if pointee.structural_eq(&slice_of(elem))))?;
            box_from_vec(mem, moved, endian, elem, (*ptr, *cap, *len))
        }
        (CoreCallOp::BoxNew { pointee }, [(val_ty, val)]) => {
            ok_if(
                val_ty.structural_eq(pointee)
                    && matches!(dst_ty, Ty::Box { pointee: p } if p.structural_eq(pointee)),
            )?;
            let lay = owned_layout(pointee)?;
            let bytes = encode_val(endian, pointee, val, true)?;
            let ptr = alloc_buffer(mem, lay, 1)?;
            write(mem, moved, lay, ptr, 0, &bytes)?;
            returned(Val::BoxPtr { ptr, len: None })
        }
        (
            CoreCallOp::BoxDeref | CoreCallOp::BoxDerefMut | CoreCallOp::BoxClone,
            [(Ty::Ref { mutability: arg_mut, pointee: box_ty }, val @ Val::Ptr(self_ptr))],
        ) => {
            let Ty::Box { pointee } = box_ty.as_ref() else { return Err(signature_mismatch()) };
            let mutability = mut_or_shared(matches!(op, CoreCallOp::BoxDerefMut));
            ok_if(mutability == Mutability::Shared || *arg_mut == Mutability::Mut)?;
            let is_clone = matches!(op, CoreCallOp::BoxClone);
            ok_if(if is_clone {
                dst_ty.structural_eq(box_ty)
            } else {
                is_ref(dst_ty, mutability, pointee)
            })?;
            ref_valid_in_mem(mem, endian, mutability, box_ty, val)?;
            let loaded = load_indirect(mem, endian, box_ty, place(*self_ptr, 0)?, true)?;
            let Some(Val::BoxPtr { ptr, len }) = loaded else {
                return Err(FaultDetail::undefined("reference to an invalid Box"));
            };
            if !is_clone {
                let target = match len {
                    Some(len) => Val::SlicePtr { ptr, len },
                    None => Val::Ptr(ptr),
                };
                ref_valid_in_mem(mem, endian, mutability, pointee, &target)?;
                return returned(target);
            }
            let (elem, count) = match (pointee.as_ref(), len) {
                (Ty::Slice { elem }, Some(len)) => (elem.as_ref(), len),
                (pt, _) => (pt, 1),
            };
            let lay = owned_layout(elem)?;
            let bytes = clone_bytes(mem, elem, lay, ptr, count)?;
            let ptr = alloc_buffer(mem, lay, count)?;
            write(mem, moved, lay, ptr, 0, &bytes)?;
            returned(Val::BoxPtr { ptr, len })
        }
        _ => Err(signature_mismatch()),
    }
}

/// A new `Vec<u8>` with the `len` bytes at `src` (`copyByteVecV2`).
pub(super) fn copy_byte_vec(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    src: PtrVal,
    len: u64,
) -> OpResult {
    copy_scalar_vec(mem, moved, src, len, false)
}

/// Copy the initialized prefix using the element stride, preserving
/// neither spare capacity nor the source's allocation identity.
pub(super) fn copy_scalar_vec(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    src: PtrVal,
    len: u64,
    words: bool,
) -> OpResult {
    let lay = if words {
        owned_layout(&Ty::Int(IntTy::USIZE))?
    } else {
        LayoutData { size: 1, align_log2: 0 }
    };
    slice_from_raw_parts_check(mem, false, lay.size, lay.align_log2, src, len)?;
    let bytes = read(mem, lay, src, len * lay.size)?;
    if has_provenance(&bytes) {
        return Err(FaultDetail::unsupported("copy of bytes that belong to a pointer"));
    }
    let ptr = alloc_buffer(mem, lay, len)?;
    write(mem, moved, lay, ptr, 0, &bytes)?;
    returned(Val::Vec { ptr, cap: len, len })
}

/// Free the unfinished buffer of a `Box` whose clone unwinds
/// (`cleanupBoxCloneOnUnwindV2`).
pub(super) fn free_box(mem: &mut MemoryState, pointee: &Ty, ptr: PtrVal) -> Checked {
    if owned_layout(pointee)?.size == 0 { Ok(()) } else { free_buffer(mem, ptr) }
}

/// Allocate the buffer of a `Box<pointee>` without initializing it.
pub(super) fn alloc_box(mem: &mut MemoryState, pointee: &Ty) -> Checked<PtrVal> {
    alloc_buffer(mem, owned_layout(pointee)?, 1)
}

/// Initialize the buffer of a `Box<pointee>`.
pub(super) fn fill_box(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    pointee: &Ty,
    ptr: PtrVal,
    val: &Val,
) -> Checked {
    let bytes = encode_val(endian, pointee, val, true)?;
    write(mem, moved, owned_layout(pointee)?, ptr, 0, &bytes)
}
