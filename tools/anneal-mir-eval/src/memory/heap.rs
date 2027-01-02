// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Heap buffers that a value owns through `Vec` and `Box`: when they are
//! valid, which memory a value gives access to, and what dropping a value
//! frees. Matches `Trusted.MirSemantics.{Bytes, AllocContracts}`.
//!
//! A buffer is an allocation of its own whose size is exactly the capacity
//! times the element size. No two values own the same buffer.

use alloc::vec::Vec;
use core::ops::Range;

use super::{
    AllocByte, LayoutData, MemPlace, MemoryState, NO_POINTEE_LAYOUT_MSG, RefAccessSpan,
    TargetEndian, check_host_val_nodes, collect_ref_access_spans, decode_val, layout_of_ty,
    load_indirect, offset_is_aligned, pointee_bytes_valid, ref_holders::load_ref_holder,
    spans_pairwise_disjoint, str_slice_utf8_in_mem,
};
use crate::{
    ir::{IntWidth, Mutability, StructTy, Ty},
    target::TargetLayout,
    value::{
        FaultDetail, PtrVal, RecScope, UbClass, Val, drain_item, has_heap_handle_v2,
        has_nested_heap_handle_v2, is_borrowed_key, is_byte_cow, is_cursor_option,
        is_key_enum_receiver, is_loan_record, is_opaque_val, is_owned_data_ty_v2,
        is_ref_holder_ty_v2, is_ref_place_ty_v2, is_slice_iterator_state, is_string,
        is_table_owner, needs_drop_v2, resolve_rec, vec_iter_item,
    },
};

type Checked<T = ()> = Result<T, FaultDetail>;

fn invalid(reason: &'static str) -> FaultDetail {
    FaultDetail::undefined_classified(UbClass::RefPointeeUninitOrInvalid, reason)
}

fn sized_layout(ty: &Ty) -> Checked<LayoutData> {
    layout_of_ty(ty, true).ok_or_else(|| FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG))
}

/// The pointer of an empty buffer (`danglingAligned`).
pub(crate) const fn dangling_ptr(align_log2: u32) -> PtrVal {
    PtrVal { alloc_id: None, offset_bytes: 1u64 << align_log2, width: IntWidth::Isize }
}

/// The pointer of a buffer without memory must be aligned, non-null, and in
/// bounds of a live allocation if it has one (`zeroCapPtrValidInMem`).
fn empty_buffer_valid(mem: &MemoryState, align_log2: u32, ptr: PtrVal) -> Checked {
    let ok = match ptr.alloc_id {
        None => ptr.offset_bytes != 0 && offset_is_aligned(ptr.offset_bytes, align_log2),
        Some(aid) => mem.find(aid).is_some_and(|a| {
            a.live
                && MemoryState::is_in_bounds(a, ptr.offset_bytes, 0)
                && MemoryState::is_aligned(a, ptr.offset_bytes, align_log2)
        }),
    };
    if ok { Ok(()) } else { Err(invalid("pointer of an empty buffer is null or misaligned")) }
}

/// Check that `ptr` points to `cap` elements of type `elem`, of which the
/// first `len` hold valid values (`heapBufValidInMem`).
pub(crate) fn buffer_readable(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    elem: &Ty,
    ptr: PtrVal,
    cap: u64,
    len: u64,
) -> Checked {
    let lay = sized_layout(elem)?;
    if lay.size != 0 && len > cap {
        return Err(invalid("buffer length exceeds its capacity"));
    }
    let cap_bytes = u128::from(cap) * u128::from(lay.size);
    if cap_bytes >= u128::from(TargetLayout::current().isize_max_bytes()) {
        return Err(invalid("buffer size exceeds isize::MAX"));
    }
    if lay.size == 0 || cap == 0 {
        empty_buffer_valid(mem, lay.align_log2, ptr)?;
        let has_values = lay.size == 0 && len != 0;
        return if has_values { pointee_bytes_valid(endian, elem, &[]) } else { Ok(()) };
    }
    let alloc = ptr
        .alloc_id
        .and_then(|aid| mem.find(aid))
        .filter(|a| {
            a.live
                && MemoryState::is_in_bounds(a, ptr.offset_bytes, cap_bytes as u64)
                && MemoryState::is_aligned(a, ptr.offset_bytes, lay.align_log2)
        })
        .ok_or_else(|| invalid("buffer is dangling, too small or misaligned"))?;
    if is_mut && alloc.mutability != Mutability::Mut {
        return Err(invalid("mutable buffer in read-only memory"));
    }
    let start = ptr.offset_bytes as usize;
    let bytes = &alloc.bytes[start..start + len as usize * lay.size as usize];
    super::elems_valid(endian, elem, lay.size, bytes)
}

/// Check a buffer that a `Vec` or `Box` owns. It is a whole allocation, made
/// for `cap` elements (`ownedHeapBufValidInMem`).
pub(crate) fn owned_buffer_valid(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    elem: &Ty,
    ptr: PtrVal,
    cap: u64,
    len: u64,
) -> Checked {
    buffer_readable(mem, endian, is_mut, elem, ptr, cap, len)?;
    let lay = sized_layout(elem)?;
    if lay.size == 0 || cap == 0 {
        return Ok(());
    }
    let whole = ptr.offset_bytes == 0
        && ptr.alloc_id.and_then(|aid| mem.find(aid)).is_some_and(|a| {
            a.bytes.len() as u64 == cap * lay.size && a.align_log2 == lay.align_log2
        });
    if whole { Ok(()) } else { Err(invalid("owned buffer is not a whole allocation")) }
}

/// The first `count` elements at `ptr` (`heapElemsOfV2`).
pub(crate) fn read_elems(
    mem: &MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    ptr: PtrVal,
    count: u64,
) -> Checked<Vec<Val>> {
    check_host_val_nodes(count)?;
    let lay = sized_layout(elem)?;
    let bytes: &[AllocByte] = match ptr.alloc_id {
        None => &[],
        Some(aid) => &mem.find(aid).ok_or_else(|| invalid("buffer is dangling"))?.bytes,
    };
    let size = lay.size as usize;
    (0..count as usize)
        .map(|i| {
            let start = (ptr.offset_bytes as usize).saturating_add(i.saturating_mul(size));
            let elem_bytes = if size == 0 {
                &[][..]
            } else {
                bytes
                    .get(start..start.saturating_add(size))
                    .ok_or_else(|| invalid("buffer element is out of bounds"))?
            };
            decode_val(endian, elem, elem_bytes, true)?
                .ok_or_else(|| invalid("buffer element is uninitialized"))
        })
        .collect()
}

/// What only one value may own: an allocation, or whatever a boxed error with
/// this name stands for (`opaqueBoxFootprintV2`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Owned {
    Alloc(u64),
    Error(u64),
}

/// Walk over the buffers that a value owns, at every depth. It fails when one
/// is invalid or has a second owner (`recOwnedWalkV2`).
pub(crate) struct OwnedBuffers<'a> {
    pub(crate) mem: &'a MemoryState,
    pub(crate) endian: TargetEndian,
    pub(crate) is_mut: bool,
    /// What already has an owner.
    pub(crate) owned: Vec<Owned>,
}

impl OwnedBuffers<'_> {
    pub(crate) fn check(&mut self, ty: &Ty, val: &Val) -> Checked {
        self.value(None, ty, val)
    }

    fn value(&mut self, scope: RecScope<'_>, ty: &Ty, val: &Val) -> Checked {
        if let Ty::RecAdt { id, defn } = ty {
            return self.value(Some((*id, defn)), defn, val);
        }
        if !has_heap_handle_v2(ty) {
            return Ok(());
        }
        let close = |t: &Ty| {
            resolve_rec(scope, t)
                .ok_or_else(|| FaultDetail::unsupported("malformed recursive type"))
        };
        match (ty, val) {
            (Ty::Vec { elem }, Val::Vec { ptr, cap, len })
                if *cap < TargetLayout::current().isize_max_bytes() =>
            {
                self.buffer(&close(elem)?, *ptr, *cap, *len)
            }
            (Ty::Box { pointee }, Val::BoxPtr { ptr, len }) => match (pointee.as_ref(), len) {
                (Ty::Slice { elem }, Some(len)) => self.buffer(&close(elem)?, *ptr, *len, *len),
                (Ty::Slice { .. }, None) | (_, Some(_)) => Err(invalid("malformed Box")),
                (pt, None) => self.buffer(&close(pt)?, *ptr, 1, 1),
            },
            (Ty::Struct(sty), Val::Tuple(vals))
                if sty.lean_id == Some(StructTy::STRING_ID) && !self.is_text(ty, vals) =>
            {
                Err(invalid("malformed String"))
            }
            (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals))
                if fields.len() == vals.len() =>
            {
                fields.iter().zip(vals).try_for_each(|(t, v)| self.value(scope, t, v))
            }
            (Ty::OpaqueBoxedError, Val::DynPtr { ptr, .. }) if is_opaque_val(val, ty) => {
                self.own(Owned::Error(ptr.offset_bytes))
            }
            (Ty::OpaqueHandle(_), v) if is_opaque_val(v, ty) => Ok(()),
            (Ty::Option { .. }, Val::OptionVal(None)) => Ok(()),
            (Ty::Option { elem }, Val::OptionVal(Some(v))) => self.value(scope, elem, v),
            (Ty::Array { elem, .. }, Val::Array(vals)) => {
                vals.iter().try_for_each(|v| self.value(scope, elem, v))
            }
            (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
                match aty.variants.get(*variant) {
                    Some(vty) => self.value(scope, vty, payload),
                    None => Err(invalid("enum variant index out of bounds")),
                }
            }
            (Ty::UnsafeCell { inner } | Ty::Atomic { inner }, v) => self.value(scope, inner, v),
            _ => Err(invalid("malformed owned value")),
        }
    }

    /// Whether the fields of a `String` hold UTF-8 text
    /// (`stringFieldsValidV2`).
    fn is_text(&self, ty: &Ty, fields: &[Val]) -> bool {
        matches!(fields, [Val::Vec { ptr, len, .. }]
            if is_string(ty) && str_slice_utf8_in_mem(self.mem, *ptr, *len))
    }

    fn own(&mut self, what: Owned) -> Checked {
        if self.owned.contains(&what) {
            return Err(invalid("two values own one heap buffer or boxed error"));
        }
        self.owned.push(what);
        Ok(())
    }

    fn buffer(&mut self, elem: &Ty, ptr: PtrVal, cap: u64, len: u64) -> Checked {
        if let Some(aid) = ptr.alloc_id {
            self.own(Owned::Alloc(aid))?;
        }
        owned_buffer_valid(self.mem, self.endian, self.is_mut, elem, ptr, cap, len)?;
        if !has_heap_handle_v2(elem) {
            return Ok(());
        }
        let elems = read_elems(self.mem, self.endian, elem, ptr, len)?;
        for v in &elems {
            if crate::value::is_stored_pair(elem)
                || (is_byte_cow(elem) && matches!(v, Val::AdtVal { variant: 0, .. }))
            {
                super::refs_valid_in_mem(self.mem, self.endian, elem, v)?;
            }
            self.value(None, elem, v)?;
        }
        Ok(())
    }
}

/// Check every buffer that `val` owns (`ownedValidInMem`).
pub(crate) fn owned_valid(
    mem: &MemoryState,
    endian: TargetEndian,
    is_mut: bool,
    ty: &Ty,
    val: &Val,
) -> Checked {
    OwnedBuffers { mem, endian, is_mut, owned: Vec::new() }.check(ty, val)
}

/// The memory of an owned buffer (`ownedBufAccessSpansWithMut`).
pub(super) fn buffer_span(is_mut: bool, elem: &Ty, ptr: PtrVal, cap: u64) -> Option<RefAccessSpan> {
    let size = u128::from(cap) * u128::from(layout_of_ty(elem, true)?.size);
    let span = RefAccessSpan { is_mut, alloc_id: ptr.alloc_id?, offset: ptr.offset_bytes, size };
    (size != 0).then_some(span)
}

/// Collects the buffers that are reached only through another buffer or a
/// reference, and the memory of the references that are stored behind another
/// one (`nestedOwnedAccessSpans`).
struct NestedSpans<'a, 'o> {
    mem: &'a MemoryState,
    endian: TargetEndian,
    /// Whether to follow references to slice iterators too.
    iterators: bool,
    out: &'o mut Vec<RefAccessSpan>,
}

impl NestedSpans<'_, '_> {
    fn value(&mut self, in_heap: bool, is_mut: bool, scope: RecScope<'_>, ty: &Ty, val: &Val) {
        match (ty, val) {
            (Ty::RecAdt { id, defn }, v) => {
                self.value(in_heap, is_mut, Some((*id, defn)), defn, v);
            }
            (Ty::Vec { elem }, Val::Vec { ptr, cap, len }) => {
                if let Some(elem) = resolve_rec(scope, elem) {
                    self.buffer(in_heap, is_mut, &elem, *ptr, *cap, *len);
                }
            }
            (Ty::Box { pointee }, Val::BoxPtr { ptr, len }) => {
                let (elem, count) = match (pointee.as_ref(), len) {
                    (Ty::Slice { elem }, Some(len)) => (elem.as_ref(), *len),
                    (pt, _) => (pt, 1),
                };
                if let Some(elem) = resolve_rec(scope, elem) {
                    self.buffer(in_heap, is_mut, &elem, *ptr, count, count);
                }
            }
            (Ty::Ref { mutability, pointee }, v) => {
                let is_mut = is_mut && *mutability == Mutability::Mut;
                if in_heap {
                    let own = self.out.len();
                    collect_ref_access_spans(self.mem.vtables(), ty, v, self.out);
                    self.out[own..].iter_mut().for_each(|span| span.is_mut = is_mut);
                }
                self.reference(is_mut, pointee, v);
            }
            (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals)) => {
                for (t, v) in fields.iter().zip(vals) {
                    self.value(in_heap, is_mut, scope, t, v);
                }
            }
            (Ty::Option { elem }, Val::OptionVal(Some(v))) => {
                self.value(in_heap, is_mut, scope, elem, v);
            }
            (Ty::Array { elem, .. }, Val::Array(vals)) => {
                for v in vals {
                    self.value(in_heap, is_mut, scope, elem, v);
                }
            }
            (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
                if let Some(vty) = aty.variants.get(*variant) {
                    self.value(in_heap, is_mut, scope, vty, payload);
                }
            }
            _ => {}
        }
    }

    fn buffer(&mut self, in_heap: bool, is_mut: bool, elem: &Ty, ptr: PtrVal, cap: u64, len: u64) {
        if in_heap {
            self.out.extend(buffer_span(is_mut, elem, ptr, cap));
        }
        self.elems(is_mut, elem, ptr, len);
    }

    fn elems(&mut self, is_mut: bool, elem: &Ty, ptr: PtrVal, len: u64) {
        if has_heap_handle_v2(elem)
            && let Ok(vals) = read_elems(self.mem, self.endian, elem, ptr, len)
        {
            for v in &vals {
                // The same slot can be reached through a moved owner, a
                // vector reference, a slice or a single shared element.
                // An owned Cow contributes its buffer in value() below.
                if crate::value::is_stored_pair(elem)
                    || (is_byte_cow(elem) && matches!(v, Val::AdtVal { variant: 0, .. }))
                {
                    collect_ref_access_spans(self.mem.vtables(), elem, v, self.out);
                } else if crate::value::is_service_buffer(elem)
                    && let (Ty::Struct(s), Val::Tuple(fields)) = (elem, v)
                {
                    for (t, x) in s.fields.iter().zip(fields) {
                        if crate::value::is_service_field(t) {
                            collect_ref_access_spans(self.mem.vtables(), t, x, self.out);
                        }
                    }
                }
                self.value(true, is_mut, None, elem, v);
            }
        }
    }

    /// The borrow of a key that is in memory at `ptr`, by itself or in a `Cow`
    /// or `Bound`, and the buffer below it.
    fn key(&mut self, is_mut: bool, slot: &Ty, ptr: PtrVal) {
        for v in read_elems(self.mem, self.endian, slot, ptr, 1).iter().flatten() {
            let owned = is_byte_cow(slot) && matches!(v, Val::AdtVal { variant: 1, .. });
            if !owned {
                collect_ref_access_spans(self.mem.vtables(), slot, v, self.out);
            }
            self.value(true, is_mut, None, slot, v);
        }
    }

    fn service(&mut self, inner: PtrVal) {
        if let Some(id) = inner.alloc_id
            && let Some(a) = self.mem.find(id)
        {
            self.out.push(RefAccessSpan {
                is_mut: false,
                alloc_id: id,
                offset: 0,
                size: a.bytes.len() as u128,
            });
        }
    }

    fn reference(&mut self, is_mut: bool, pointee: &Ty, val: &Val) {
        match (pointee, val) {
            (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => {
                self.elems(is_mut, elem, *ptr, *len)
            }
            (Ty::DynTrait { .. }, Val::DynPtr { ptr, vtable }) => {
                if let Some(vt) = self.mem.vtable(*vtable) {
                    let concrete = vt.concrete_ty.clone();
                    self.elems(is_mut, &concrete, *ptr, 1);
                }
            }
            (pt, Val::Ptr(ptr)) if is_table_owner(pt) => {
                for v in read_elems(self.mem, self.endian, pt, *ptr, 1).iter().flatten() {
                    self.value(true, is_mut, None, pt, v);
                    for inner in super::table_arcs(self.mem, pt, v).iter().flatten() {
                        self.service(*inner);
                    }
                }
            }
            (pt, Val::Ptr(ptr)) if crate::value::is_byte_view(pt) => {
                // A shared reborrow of a writer exposes a shared slice.
                // The remaining fields are counters, with no further loans.
                if let Ok(vals) = read_elems(self.mem, self.endian, pt, *ptr, 1) {
                    let start = self.out.len();
                    for v in &vals {
                        collect_ref_access_spans(self.mem.vtables(), pt, v, self.out);
                    }
                    for span in &mut self.out[start..] {
                        span.is_mut &= is_mut;
                    }
                }
            }
            (pt, Val::Ptr(ptr)) if is_loan_record(pt, is_mut) => {
                if let Ok(vals) = read_elems(self.mem, self.endian, pt, *ptr, 1) {
                    for v in &vals {
                        collect_ref_access_spans(self.mem.vtables(), pt, v, self.out);
                        // Even a shared transaction receiver still carries
                        // exclusive loans on the root and release queue.
                        self.value(false, true, None, pt, v);
                    }
                }
            }
            (pt, Val::Ptr(ptr)) if crate::value::arc_service_layout(pt).is_some() => {
                if let Ok(inner) = super::read_service_arc(self.mem, self.endian, pt, *ptr) {
                    self.service(inner);
                }
            }
            (pt, Val::Ptr(ptr))
                if is_borrowed_key(pt) || is_key_enum_receiver(pt) || is_cursor_option(pt) =>
            {
                self.key(is_mut, pt, *ptr);
            }
            (pt, Val::Ptr(ptr))
                if is_ref_holder_ty_v2(pt) || self.iterators && is_slice_iterator_state(pt) =>
            {
                if let Ok(held) = load_ref_holder(self.mem, self.endian, pt, *ptr) {
                    self.value(true, is_mut, None, pt, &held);
                }
            }
            (pt, Val::Ptr(ptr)) => self.elems(is_mut, pt, *ptr, 1),
            _ => {}
        }
    }
}

/// Memory that the holder of `val` may read or write through its references
/// and owned buffers, at every depth (`valueAccessSpans`). The slices of an
/// iterator behind a reference are left out unless `iterators` is set.
fn value_access_spans(
    mem: &MemoryState,
    endian: TargetEndian,
    iterators: bool,
    ty: &Ty,
    val: &Val,
) -> Vec<RefAccessSpan> {
    let mut out = Vec::new();
    // A trait object may hide a heap handle behind its reference.
    if ty.has_ref_v2()
        || iterators
        || has_nested_heap_handle_v2(ty)
        || !mem.vtables().is_empty()
        || crate::value::is_service_arc_ref(ty)
        || matches!(ty, Ty::Ref { pointee, .. } if crate::value::is_txn_record(pointee))
    {
        NestedSpans { mem, endian, iterators, out: &mut out }.value(false, true, None, ty, val);
    }
    if let (Ty::Ref { mutability: Mutability::Shared, pointee }, Val::Ptr(p)) = (ty, val)
        && let Ty::Option { elem } = &**pointee
        && crate::value::shared_niche(elem)
        && let Some(alloc_id) = p.alloc_id
        && let Ok(Some(v)) =
            load_indirect(mem, endian, pointee, MemPlace { alloc_id, offset: p.offset_bytes }, true)
    {
        collect_ref_access_spans(mem.vtables(), pointee, &v, &mut out);
    }
    collect_ref_access_spans(mem.vtables(), ty, val, &mut out);
    out
}

/// Whether the values may be held together: no two of them give access to the
/// same memory unless both only read it.
pub(crate) fn values_disjoint(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
) -> bool {
    all_disjoint(mem, endian, false, tys, vals)
}

/// [`values_disjoint`] of the entry arguments, which counts the slices of an
/// iterator behind a reference as well (`iteratorSlicesOkV2`).
pub(crate) fn entry_args_disjoint(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
) -> bool {
    all_disjoint(mem, endian, true, tys, vals)
}

fn all_disjoint(
    mem: &MemoryState,
    endian: TargetEndian,
    iterators: bool,
    tys: &[Ty],
    vals: &[Val],
) -> bool {
    spans_pairwise_disjoint(&all_spans(mem, endian, iterators, tys, vals))
}

fn all_spans(
    mem: &MemoryState,
    endian: TargetEndian,
    iterators: bool,
    tys: &[Ty],
    vals: &[Val],
) -> Vec<RefAccessSpan> {
    tys.iter()
        .zip(vals)
        .flat_map(|(ty, val)| value_access_spans(mem, endian, iterators, ty, val))
        .collect()
}

/// Memory that the holder of the values may read or write through them
/// (`valueAccessSpansListWithVTables`).
pub(super) fn held_spans(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
) -> Vec<RefAccessSpan> {
    all_spans(mem, endian, false, tys, vals)
}

/// One owner among the entry arguments: a reference with its allocation, or an
/// owned value, and what is below it (`OwnedRootV2`).
struct EntryOwner {
    is_mut: bool,
    alloc: Option<u64>,
    below: Vec<Owned>,
}

impl EntryOwner {
    fn is_above(&self, alloc: Option<u64>) -> bool {
        alloc.is_some_and(|aid| self.below.contains(&Owned::Alloc(aid)))
    }

    fn conflicts_with(&self, other: &Self) -> bool {
        (self.is_mut || other.is_mut)
            && (self.below.iter().any(|what| other.below.contains(what))
                || self.is_above(other.alloc)
                || other.is_above(self.alloc))
    }
}

/// The borrowed key that `slot`, a value of type `ty`, is or holds.
fn borrowed_key_in<'a>(ty: &'a Ty, slot: &'a Val) -> Option<(&'a Ty, &'a Val)> {
    if is_borrowed_key(ty) {
        return Some((ty, slot));
    }
    let (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) = (ty, slot) else { return None };
    match (aty.variants.get(*variant)?, payload.as_ref()) {
        (Ty::Struct(sty), Val::Tuple(vals)) => match (sty.fields.as_slice(), vals.as_slice()) {
            ([key_ty], [key]) if is_borrowed_key(key_ty) => Some((key_ty, key)),
            _ => None,
        },
        _ => None,
    }
}

// Embedded shared roots still matter when their byte spans are empty.
// Restrict the walk to initialized slots, skipping owned Cow buffers.
fn embedded_roots(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
    out: &mut Vec<EntryOwner>,
) -> Checked {
    use crate::value::{is_borrowing_vec, is_read_view, is_shared_bytes, is_stored_pair};
    if let (Ty::Vec { elem }, Val::Vec { ptr, len, .. }) = (ty, val)
        && is_borrowing_vec(ty)
    {
        for v in read_elems(mem, endian, elem, *ptr, *len)? {
            embedded_roots(mem, endian, elem, &v, out)?;
        }
    } else if is_stored_pair(ty)
        || is_read_view(ty)
        || matches!(ty, Ty::Struct(s) if s.fields.len() == 2 && s.fields.iter().all(is_shared_bytes))
        || (is_byte_cow(ty) && matches!(val, Val::AdtVal { variant: 0, .. }))
    {
        let mut spans = Vec::new();
        collect_ref_access_spans(mem.vtables(), ty, val, &mut spans);
        out.extend(spans.into_iter().map(|span| EntryOwner {
            is_mut: false,
            alloc: Some(span.alloc_id),
            below: Vec::new(),
        }));
    } else if let (Ty::Struct(s), Val::Tuple(fields)) = (ty, val) {
        for (t, v) in s.fields.iter().zip(fields) {
            if is_borrowing_vec(t) {
                embedded_roots(mem, endian, t, v, out)?;
            }
        }
    }
    Ok(())
}

fn collect_entry_owners(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
    out: &mut Vec<EntryOwner>,
) -> Checked {
    let below = |is_mut: bool, elem: &Ty, vals: &[Val]| {
        let mut walk = OwnedBuffers { mem, endian, is_mut, owned: Vec::new() };
        vals.iter().try_for_each(|v| walk.check(elem, v))?;
        Ok::<_, FaultDetail>(walk.owned)
    };
    if has_heap_handle_v2(ty)
        && (is_owned_data_ty_v2(ty) || matches!(ty, Ty::Vec { .. } | Ty::Box { .. }))
    {
        embedded_roots(mem, endian, ty, val, out)?;
        let below = below(true, ty, core::slice::from_ref(val))?;
        out.push(EntryOwner { is_mut: true, alloc: None, below });
        return Ok(());
    }
    match (ty, val) {
        (Ty::Ref { mutability, pointee }, Val::Ptr(ptr))
            if is_ref_place_ty_v2(pointee) && !is_borrowed_key(pointee) =>
        {
            let held = load_ref_holder(mem, endian, pointee, *ptr)?;
            let is_mut = *mutability == Mutability::Mut;
            out.push(EntryOwner { is_mut, alloc: ptr.alloc_id, below: Vec::new() });
            let stored = out.len();
            collect_entry_owners(mem, endian, pointee, &held, out)?;
            out[stored..].iter_mut().for_each(|owner| owner.is_mut &= is_mut);
            Ok(())
        }
        (Ty::Ref { mutability, pointee }, val) => {
            let (ptr, elem, count) = match (pointee.as_ref(), val) {
                (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => (*ptr, elem.as_ref(), *len),
                (Ty::DynTrait { .. }, Val::DynPtr { ptr, vtable }) => match mem.vtable(*vtable) {
                    Some(vt) => (*ptr, &vt.concrete_ty, 1),
                    None => return Err(invalid("unknown vtable")),
                },
                (pt, Val::SlicePtr { ptr, .. } | Val::Ptr(ptr)) => (*ptr, pt, 1),
                _ => return Ok(()),
            };
            if ptr.alloc_id.is_none() {
                return Ok(());
            }
            let is_mut = *mutability == Mutability::Mut;
            if matches!(val, Val::Ptr(_))
                && (is_loan_record(elem, is_mut) || is_cursor_option(elem))
            {
                out.push(EntryOwner { is_mut, alloc: ptr.alloc_id, below: Vec::new() });
                for v in &read_elems(mem, endian, elem, ptr, 1)? {
                    collect_entry_owners(mem, endian, elem, v, out)?;
                }
                return Ok(());
            }
            if crate::value::arc_service_layout(elem).is_some() {
                let inner = super::read_service_arc(mem, endian, elem, ptr)?;
                out.push(EntryOwner { is_mut: false, alloc: inner.alloc_id, below: Vec::new() });
            }
            let is_key =
                matches!(val, Val::Ptr(_)) && (is_borrowed_key(elem) || is_key_enum_receiver(elem));
            let view = crate::value::is_read_view(elem)
                || matches!(elem, Ty::Struct(s)
                    if s.fields.len() == 2 && s.fields.iter().all(crate::value::is_shared_bytes));
            let vals = if is_key || has_heap_handle_v2(elem) || view {
                read_elems(mem, endian, elem, ptr, count)?
            } else {
                Vec::new()
            };
            if is_table_owner(elem) {
                for v in &vals {
                    for inner in super::table_arcs(mem, elem, v)? {
                        out.push(EntryOwner {
                            is_mut: false,
                            alloc: inner.alloc_id,
                            below: Vec::new(),
                        });
                    }
                }
            }
            // A borrowed key keeps its own memory apart, even if it is empty
            // (`keySlotRootsV2`).
            if let (true, [slot]) = (is_key, vals.as_slice())
                && let Some((key_ty, key)) = borrowed_key_in(elem, slot)
            {
                out.push(EntryOwner { is_mut, alloc: ptr.alloc_id, below: Vec::new() });
                return collect_entry_owners(mem, endian, key_ty, key, out);
            }
            for v in &vals {
                embedded_roots(mem, endian, elem, v, out)?;
            }
            let below = below(is_mut, elem, &vals)?;
            out.push(EntryOwner { is_mut, alloc: ptr.alloc_id, below });
            Ok(())
        }
        (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals)) => fields
            .iter()
            .zip(vals)
            .try_for_each(|(t, v)| collect_entry_owners(mem, endian, t, v, out)),
        (Ty::Option { elem }, Val::OptionVal(Some(v))) => {
            collect_entry_owners(mem, endian, elem, v, out)
        }
        (Ty::Array { elem, .. }, Val::Array(vals)) => {
            vals.iter().try_for_each(|v| collect_entry_owners(mem, endian, elem, v, out))
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => match aty.variants.get(*variant) {
            Some(vty) => collect_entry_owners(mem, endian, vty, payload, out),
            None => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Whether each heap buffer below the entry arguments has one owner and no
/// other argument refers to it (`ownedTreeOkV2`).
pub(crate) fn entry_ownership_ok(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
) -> bool {
    let mut owners = Vec::new();
    let collected = tys
        .iter()
        .zip(vals)
        .try_for_each(|(t, v)| collect_entry_owners(mem, endian, t, v, &mut owners));
    collected.is_ok()
        && owners.iter().enumerate().all(|(i, a)| {
            !a.is_above(a.alloc) && !owners[i + 1..].iter().any(|b| a.conflicts_with(b))
        })
}

/// Free the buffer at `ptr`, if it has one (`retireHeapBuffer`).
pub(crate) fn free_buffer(mem: &mut MemoryState, ptr: PtrVal) -> Checked {
    match ptr.alloc_id {
        None => Ok(()),
        Some(alloc_id) => mem.deallocate_stack(MemPlace { alloc_id, offset: ptr.offset_bytes }),
    }
}

/// Drop `val`: the elements of each buffer that it owns, then the buffer
/// (`dropGlueV2`).
pub(crate) fn drop_value(
    mem: &mut MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Checked {
    drop_in_scope(mem, endian, None, ty, val)
}

fn drop_in_scope(
    mem: &mut MemoryState,
    endian: TargetEndian,
    scope: RecScope<'_>,
    ty: &Ty,
    val: &Val,
) -> Checked {
    if let Ty::RecAdt { id, defn } = ty {
        return drop_in_scope(mem, endian, Some((*id, defn)), defn, val);
    }
    if !needs_drop_v2(ty) {
        return Ok(());
    }
    let unsupported = || FaultDetail::unsupported("drop of a value without drop glue");
    match (ty, val) {
        (Ty::Vec { elem }, Val::Vec { ptr, cap, len }) => {
            let elem = resolve_rec(scope, elem).ok_or_else(unsupported)?;
            drop_buffer(mem, endian, &elem, *ptr, *cap, *len)
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len }) => {
            let (elem, count) = match (pointee.as_ref(), len) {
                (Ty::Slice { elem }, Some(len)) => (elem.as_ref(), *len),
                (pt, None) if !pt.is_unsized() => (pt, 1),
                _ => return Err(unsupported()),
            };
            let elem = resolve_rec(scope, elem).ok_or_else(unsupported)?;
            drop_buffer(mem, endian, &elem, *ptr, count, count)
        }
        (Ty::Struct(it), Val::Tuple(fields)) if crate::value::is_path_cursor(ty) => {
            let [v @ Val::Vec { ptr, cap, len }, Val::Scalar(first)] = fields.as_slice() else {
                return Err(unsupported());
            };
            if !crate::value::check_val(&fields[1], &it.fields[1], true)
                || first.bits != u128::from(*len)
            {
                return Err(unsupported());
            }
            owned_valid(mem, endian, true, &it.fields[0], v)?;
            if *cap != 0 {
                free_buffer(mem, *ptr)?;
            }
            Ok(())
        }
        (Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals))
            if fields.len() == vals.len() =>
        {
            if drain_item(ty).is_some() {
                return Err(unsupported());
            }
            if let Some(item) = vec_iter_item(ty) {
                drop_items_left(mem, endian, item, vals)?;
            }
            fields.iter().zip(vals).try_for_each(|(t, v)| drop_in_scope(mem, endian, scope, t, v))
        }
        (Ty::Option { .. }, Val::OptionVal(None)) => Ok(()),
        (Ty::Option { elem }, Val::OptionVal(Some(v))) => {
            drop_in_scope(mem, endian, scope, elem, v)
        }
        (Ty::Array { elem, len }, Val::Array(vals)) if vals.len() as u64 == *len => {
            vals.iter().try_for_each(|v| drop_in_scope(mem, endian, scope, elem, v))
        }
        (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => match aty.variants.get(*variant) {
            Some(vty) => drop_in_scope(mem, endian, scope, vty, payload),
            None => Err(unsupported()),
        },
        (Ty::UnsafeCell { inner }, v) => drop_in_scope(mem, endian, scope, inner, v),
        _ => Err(unsupported()),
    }
}

fn drop_buffer(
    mem: &mut MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    ptr: PtrVal,
    cap: u64,
    len: u64,
) -> Checked {
    if !is_owned_data_ty_v2(elem) && !is_byte_cow(elem) && !crate::value::is_stored_pair(elem) {
        return Err(FaultDetail::unsupported("drop of a buffer whose elements are not owned data"));
    }
    if cap >= TargetLayout::current().isize_max_bytes() {
        return Err(invalid("buffer capacity exceeds isize::MAX"));
    }
    owned_buffer_valid(mem, endian, true, elem, ptr, cap, len)?;
    drop_elems(mem, endian, elem, ptr, 0..len)?;
    if sized_layout(elem)?.size == 0 || cap == 0 { Ok(()) } else { free_buffer(mem, ptr) }
}

/// Drop the elements `range` of the buffer at `ptr` (`dropOwnedElemsV2`).
pub(crate) fn drop_elems(
    mem: &mut MemoryState,
    endian: TargetEndian,
    elem: &Ty,
    ptr: PtrVal,
    range: Range<u64>,
) -> Checked {
    if !needs_drop_v2(elem) || range.is_empty() {
        return Ok(());
    }
    let size = sized_layout(elem)?.size;
    if size == 0 {
        return Err(FaultDetail::unsupported("drop of zero-sized buffer elements"));
    }
    let alloc_id = ptr.alloc_id.ok_or_else(|| invalid("dropped buffer has no allocation"))?;
    let outside = || {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "dropped element past the end of memory",
        )
    };
    for i in range {
        let offset = i.checked_mul(size).and_then(|offset| ptr.offset_bytes.checked_add(offset));
        let offset = offset.ok_or_else(outside)?;
        let place = MemPlace { alloc_id, offset };
        let val = load_indirect(mem, endian, elem, place, true)?
            .ok_or_else(|| invalid("dropped buffer element is uninitialized"))?;
        drop_value(mem, endian, elem, &val)?;
    }
    Ok(())
}

/// Drop the items that a `vec::IntoIter` with the fields `state` has left
/// (`dropGlueItemsV2`).
fn drop_items_left(
    mem: &mut MemoryState,
    endian: TargetEndian,
    item: &Ty,
    state: &[Val],
) -> Checked {
    let [Val::Vec { ptr, len: stop, .. }, Val::Scalar(next), _] = state else {
        return Err(FaultDetail::unsupported("malformed state of a Vec iterator"));
    };
    drop_elems(mem, endian, item, *ptr, next.truncated_bits() as u64..*stop)
}

#[test]
fn pair_and_service_borrows_conflict_only_with_writers() {
    use alloc::{boxed::Box, vec};

    use crate::{
        ir::{IntTy, StructLayout},
        memory::{Allocation, encode_val},
    };

    let endian = TargetEndian::Little;
    let ptr = |id| PtrVal { alloc_id: Some(id), offset_bytes: 0, width: IntWidth::Isize };
    let reference = |mutability, ty| Ty::Ref { mutability, pointee: Box::new(ty) };
    let shared = |ty| reference(Mutability::Shared, ty);
    let slice = |ty| shared(Ty::Slice { elem: Box::new(ty) });
    let byte = Ty::Int(IntTy::U8);
    let layout = |id, size, field_offsets| StructLayout { id, size, align_log2: 3, field_offsets };
    let pair = Ty::Struct(StructTy {
        layout: layout(1, 32, vec![16, 0]),
        fields: vec![slice(byte.clone()), slice(byte.clone())],
        lean_id: Some(7 << 32),
    });
    let service = shared(Ty::OpaqueHandle(layout(2, 8, vec![])));
    let vector = Ty::Vec { elem: Box::new(pair.clone()) };
    let builder = Ty::Struct(StructTy {
        layout: layout(3, 40, vec![0, 24, 32]),
        fields: vec![vector.clone(), service.clone(), service],
        lean_id: None,
    });
    let view = |id| Val::SlicePtr { ptr: ptr(id), len: 1 };
    let keys = Val::Vec { ptr: ptr(5), cap: 1, len: 1 };
    let owner = Val::Tuple(vec![keys, Val::Ptr(ptr(3)), Val::Ptr(ptr(4))]);
    let allocation = |alloc_id, bytes| Allocation {
        alloc_id,
        align_log2: 3,
        mutability: Mutability::Mut,
        bytes,
        live: true,
    };
    let mut allocs = Vec::new();
    for id in 1..=4 {
        let data = encode_val(endian, &byte, &Val::u8(7), true).unwrap();
        allocs.push(allocation(id, data.repeat(8)));
    }
    let item = Val::Tuple(vec![view(1), view(2)]);
    allocs.push(allocation(5, encode_val(endian, &pair, &item, true).unwrap()));
    allocs.push(allocation(6, encode_val(endian, &builder, &owner, true).unwrap()));
    let mem = MemoryState::new(7, allocs.clone());
    let empty = Val::SlicePtr { ptr: ptr(2), len: 0 };
    let fields = Val::Tuple(vec![view(1), empty]);
    // A Vec<u8> owns a byte-aligned buffer, even for eight bytes.
    allocs[1].align_log2 = 0;
    allocs[4].bytes = encode_val(endian, &pair, &fields, true).unwrap();
    let zero = MemoryState::new(7, allocs);
    let unique = |ty, value| {
        entry_ownership_ok(
            &zero,
            endian,
            &[ty, Ty::Vec { elem: Box::new(byte.clone()) }],
            &[value, Val::Vec { ptr: ptr(2), cap: 8, len: 1 }],
        )
    };
    assert!(!unique(vector.clone(), Val::Vec { ptr: ptr(5), cap: 1, len: 1 }));
    assert!(unique(vector.clone(), Val::Vec { ptr: ptr(5), cap: 1, len: 0 }));
    assert!(!unique(shared(vector.clone()), Val::Ptr(ptr(6))));
    assert!(!unique(slice(pair.clone()), view(5)));
    assert!(unique(slice(pair.clone()), Val::SlicePtr { ptr: ptr(5), len: 0 }));
    for (ty, value, last) in [
        (shared(pair.clone()), Val::Ptr(ptr(5)), 2),
        (slice(pair), view(5), 2),
        (shared(vector), Val::Ptr(ptr(6)), 2),
        (shared(builder), Val::Ptr(ptr(6)), 4),
    ] {
        let spans = value_access_spans(&mem, endian, false, &ty, &value);
        assert!(spans_pairwise_disjoint(&spans));
        for id in 1..=last {
            let values = [value.clone(), Val::Ptr(ptr(id))];
            let compatible = |access| {
                let types = [ty.clone(), reference(access, byte.clone())];
                values_disjoint(&mem, endian, &types, &values)
            };
            assert!(compatible(Mutability::Shared));
            assert!(!compatible(Mutability::Mut), "{ty:?}, allocation {id}");
        }
    }
}
