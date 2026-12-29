// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Byte strings of the standard library: `String`, `Cow<[u8]>`, and the
//! `Bound`s of a range of borrowed keys.
//!
//! Capture checks that an enum is the one of the standard library, so its
//! fields are enough to recognize it here, as in
//! `Trusted.MirSemantics.{Enum, Bytes}`.

use alloc::vec::Vec;

use crate::{
    ir::{AdtTagEncoding, IntTy, IntWidth, Mutability, StructTy, Ty},
    target::TargetLayout,
};

pub(crate) fn shared_pointee(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Ref { mutability: Mutability::Shared, pointee } => Some(pointee),
        _ => None,
    }
}

/// The complete unadvanced owning key iterator and its Map by the
/// function item for Cow::into_owned (`isOwnedKeyCursor` in Lean).
pub(crate) fn is_owned_key_cursor(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [Ty::Vec { elem }, rest @ ..] = s.fields.as_slice() else { return false };
    s.lean_id.is_some_and(|id| (1 << 32..2 << 32).contains(&id))
        && TargetLayout::current().pointer_bytes() == 8
        && s.layout.size == 32
        && s.layout.align_log2 == 3
        && matches!(
            (rest, s.layout.field_offsets.as_slice()),
            ([], [0]) | ([Ty::FnDef { .. }], [0, 24])
        )
        && is_byte_cow(elem)
        && matches!(elem.as_ref(), Ty::AdtEnum(e)
            if e.layout.size == 24 && e.layout.align_log2 == 3)
}

/// A pair stored in a Vec uses the compiler's actual tuple layout.
/// Its immediate counterpart uses Ty::Tuple.
pub(crate) fn is_stored_pair(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s)
        if s.lean_id.is_some_and(|id| (7 << 32..8 << 32).contains(&id))
            && TargetLayout::current().pointer_bytes() == 8
            && s.layout.size == 32 && s.layout.align_log2 == 3
            && matches!(s.layout.field_offsets.as_slice(), [0, 16] | [16, 0])
            && s.fields.len() == 2 && s.fields.iter().all(is_shared_bytes))
}

pub(crate) fn is_path_element(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && matches!(s.fields.as_slice(), [Ty::OpaqueHandle(h), Ty::Int(IntTy::USIZE)]
            if super::is_opaque_handle_admitted(h)))
}

fn vec_cursor(ty: &Ty, accepts: fn(&Ty) -> bool) -> bool {
    matches!(ty, Ty::Struct(s)
        if s.lean_id.is_some_and(|id| (1 << 32..2 << 32).contains(&id))
            && s.layout.size == 32 && s.layout.align_log2 == 3
            && s.layout.field_offsets == [0, 24]
            && matches!(s.fields.as_slice(), [Ty::Vec { elem }, Ty::Int(IntTy::USIZE)]
                if TargetLayout::current().pointer_bytes() == 8 && accepts(elem)))
}

pub(crate) fn is_pair_cursor(ty: &Ty) -> bool {
    vec_cursor(ty, is_stored_pair)
}

pub(crate) fn is_path_cursor(ty: &Ty) -> bool {
    vec_cursor(ty, is_path_element)
}

pub(crate) fn is_record_into_iter(ty: &Ty) -> bool {
    vec_cursor(ty, is_storage_record)
}

pub(crate) fn is_vec_cursor(ty: &Ty) -> bool {
    is_pair_cursor(ty) || is_path_cursor(ty) || is_record_into_iter(ty)
}

pub(crate) fn is_borrowing_vec(ty: &Ty) -> bool {
    matches!(ty, Ty::Vec { elem } if is_stored_pair(elem) || is_byte_cow(elem))
}

pub(crate) fn is_service_field(ty: &Ty) -> bool {
    matches!(shared_pointee(ty), Some(Ty::OpaqueHandle(l)) if super::is_opaque_handle_admitted(l))
}

pub(crate) fn is_service_buffer(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [data @ .., a, b] = s.fields.as_slice() else { return false };
    s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && is_service_field(a)
        && is_service_field(b)
        && data.iter().filter(|t| is_borrowing_vec(t)).count() == 1
        && data.iter().all(|t| is_borrowing_vec(t) || super::is_owned_data_ty_v2(t))
}

/// Whether `ty` is `&[u8]`.
pub fn is_shared_bytes(ty: &Ty) -> bool {
    matches!(shared_pointee(ty), Some(Ty::Slice { elem }) if **elem == Ty::Int(IntTy::U8))
}

/// Whether `ty` is `Vec<u8>`.
pub fn is_byte_vec(ty: &Ty) -> bool {
    matches!(ty, Ty::Vec { elem } if **elem == Ty::Int(IntTy::U8))
}

pub(crate) fn shared_niche(ty: &Ty) -> bool {
    is_shared_bytes(ty) || matches!(shared_pointee(ty), Some(t) if t.is_usize())
}

pub(crate) fn is_range_pair(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if TargetLayout::current().pointer_bytes() == 8
        && s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && s.layout.size == 32 && s.layout.align_log2 == 3
        && s.layout.field_offsets == [0, 16]
        && s.fields.len() == 2 && s.fields.iter()
            .all(|t| matches!(t, Ty::Range { elem } if elem.is_usize())))
}

pub(crate) fn is_reversible_cursor(ty: &Ty) -> bool {
    is_path_cursor(ty) || vec_cursor(ty, is_range_pair)
}

pub(crate) fn is_storage_record(ty: &Ty) -> bool {
    if is_range_pair(ty) {
        return true;
    }
    let int = |t: &Ty| matches!(t, Ty::Int(_));
    match ty {
        Ty::Range { elem } => elem.is_usize(),
        Ty::Struct(s) => !s.fields.is_empty() && s.fields.iter().all(|f| {
            int(f) || matches!(f, Ty::Struct(t) if !t.fields.is_empty() && t.fields.iter().all(int))
        }),
        _ => false,
    }
}

/// Decode the four-word header checked by capture. The vector prefix
/// uses uninitialized slots so the head is independent of the count.
pub(crate) fn ring_storage(ty: &Ty) -> Option<(&Ty, &Ty)> {
    let Ty::Struct(s) = ty else { return None };
    let [v @ Ty::Vec { elem }, Ty::Int(IntTy::USIZE)] = s.fields.as_slice() else {
        return None;
    };
    let Ty::Union(slot) = &**elem else { return None };
    if s.lean_id != Some((2 << 32) + 2)
        || TargetLayout::current().pointer_bytes() != 8
        || s.layout.size != 32
        || s.layout.align_log2 != 3
        || s.layout.field_offsets != [0, 24]
        || slot.layout.size != 32
        || slot.layout.align_log2 != 3
        || slot.layout.field_offsets != [0, 0]
        || !matches!(slot.fields.as_slice(), [Ty::Unit, Ty::Array { elem, len: 4 }] if elem.is_usize())
    {
        return None;
    }
    Some((v, elem))
}

pub(crate) fn is_entry_buffer_ref(ty: &Ty) -> bool {
    matches!(shared_pointee(ty), Some(Ty::Struct(s)) if s.layout.size == 56
        && s.layout.align_log2 == 3 && s.layout.field_offsets == [0, 32]
        && matches!(s.fields.as_slice(), [ring, v] if ring_storage(ring).is_some() && is_byte_vec(v)))
}

/// The only nonempty closure accepted by bool::then owns a range and
/// borrows an opaque service. Neither field has drop glue.
pub(crate) fn is_guard_env(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [a, b] = s.fields.as_slice() else { return false };
    let lease = |t| matches!(shared_pointee(t), Some(Ty::OpaqueHandle(_)));
    s.lean_id.is_none_or(|id| u32::try_from(id).is_ok())
        && ((lease(a) && range_word(b)) || (range_word(a) && lease(b)))
}

pub(crate) fn is_entry_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && s.layout.size == 8 && s.layout.align_log2 == 3 && s.layout.field_offsets == [0]
        && matches!(s.fields.as_slice(), [owner] if is_entry_buffer_ref(owner)))
}

fn ring_slices(first: &Ty, second: &Ty) -> bool {
    first.structural_eq(second)
        && matches!(shared_pointee(first), Some(Ty::Slice { elem }) if is_range_pair(elem))
}

pub(crate) fn is_ring_cursor(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 32, &[0,16])
        && matches!(s.fields.as_slice(), [a,b] if ring_slices(a,b)))
}

pub(crate) fn is_entry_map(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 40, &[0,16,32])
        && matches!(s.fields.as_slice(), [a,b,f] if ring_slices(a,b) && is_entry_env(f)))
}

pub(crate) fn is_bound_cursor(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(), [Ty::Vec{ elem }, rest @ ..]
    if is_page_bound(elem) && match rest {
        [] => cursor(s, 32, &[0]),
        [env] => cursor(s, 32, &[0,24]) && empty_env(env),
        _ => false,
    }))
}

pub(crate) fn is_integer_record(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(_)) && !is_range_pair(ty) && is_storage_record(ty)
}

pub(crate) fn is_child_view(ty: &Ty) -> bool {
    matches!(ty, Ty::Tuple { fields } if matches!(fields.as_slice(),
        [page, Ty::Int(IntTy { width: IntWidth::I128, signed: false }), key]
        if is_integer_record(page) && (matches!(key, Ty::Option { elem } if is_shared_bytes(elem))
        || matches!(variant_fields(key).as_deref(), Some([[],[k]]) if is_shared_bytes(k)))))
}

pub(crate) fn is_spliced_child(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && matches!(s.fields.as_slice(), [page,
            Ty::Int(IntTy { width: IntWidth::I128, signed: false }), Ty::Option { elem }]
                if is_storage_record(page) && is_byte_vec(elem)))
}

pub(crate) fn is_plan_or_child(ty: &Ty) -> bool {
    is_spliced_child(ty) || matches!(ty, Ty::Range { elem } if elem.is_usize())
}

pub(crate) fn is_shared_record(ty: &Ty) -> bool {
    is_storage_record(ty) || is_spliced_child(ty) || is_byte_vec(ty) || is_page_bound(ty)
}

// The logical fields of the two private Map forms and their nested
// Chain. Only the iterator namespace may have this representation.
// See Trusted.MirSemantics.isChildMapV2 and isChildChainV2.
pub(crate) fn is_page_bound(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| u32::try_from(id).is_ok())
        && s.layout.size == 40 && s.layout.align_log2 == 3 && s.layout.field_offsets == [0, 16]
        && matches!(s.fields.as_slice(), [page @ Ty::Struct(_), k]
            if is_storage_record(page) && !is_range_pair(page) && is_byte_vec(k)))
}

pub(crate) fn is_reader(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(), [service, n, Ty::Option { elem }]
        if is_service_field(service) && n.is_usize() && elem.is_usize()))
}

pub(crate) fn is_branch_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| u32::try_from(id).is_ok())
        && s.layout.size == 8 && s.layout.align_log2 == 3 && s.layout.field_offsets == [0]
        && matches!(s.fields.as_slice(), [view] if shared_pointee(view).is_some_and(is_reader)))
}

pub(crate) fn is_range_map(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 24, &[0,16])
        && matches!(s.fields.as_slice(), [r, f] if range_word(r) && is_branch_env(f)))
}

fn range_word(ty: &Ty) -> bool {
    matches!(ty, Ty::Range { elem } if elem.is_usize())
}

fn cursor(s: &StructTy, size: usize, offsets: &[usize]) -> bool {
    s.lean_id.is_some_and(|id| (1 << 32..2 << 32).contains(&id))
        && TargetLayout::current().pointer_bytes() == 8
        && s.layout.size == size
        && s.layout.align_log2 == 3
        && s.layout.field_offsets == offsets
}

/// A private cursor borrows the remaining slice of the builder. Only
/// Cow cursors with a limit and pair cursors without one have a mapper.
pub(crate) fn is_buffer_cursor(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [view, rest @ ..] = s.fields.as_slice() else { return false };
    let Some(Ty::Slice { elem }) = shared_pointee(view) else { return false };
    match rest {
        [] => cursor(s, 16, &[0]) && (is_byte_cow(elem) || is_stored_pair(elem)),
        [Ty::Int(IntTy::USIZE)] => {
            cursor(s, 24, &[0, 16]) && (is_byte_cow(elem) || is_stored_pair(elem))
        }
        [Ty::Int(IntTy::USIZE), f] => {
            cursor(s, 24, &[0, 16, 24]) && is_byte_cow(elem) && empty_env(f)
        }
        [f] => cursor(s, 16, &[0, 16]) && is_stored_pair(elem) && empty_env(f),
        _ => false,
    }
}

/// Slice and item references private to a splitting builder.
pub(crate) fn is_split_loan(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { mutability: Mutability::Mut, pointee } => is_buffer_cursor(pointee),
        Ty::Ref { mutability: Mutability::Shared, pointee } => match pointee.as_ref() {
            Ty::Slice { elem } => is_stored_pair(elem) || is_byte_cow(elem),
            _ => is_stored_pair(pointee),
        },
        Ty::Option { elem } => shared_pointee(elem).is_some_and(is_stored_pair),
        _ => is_buffer_cursor(ty),
    }
}

pub(crate) fn is_pair_map(ty: &Ty) -> bool {
    is_buffer_cursor(ty)
        && matches!(ty, Ty::Struct(s) if s.fields.len() == 2 && empty_env(&s.fields[1]))
}

/// An index callback captures a shared reader with in-line metadata.
pub(crate) fn is_read_view(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && matches!(s.fields.as_slice(), [view, rest @ ..] if is_shared_bytes(view)
            && rest.iter().all(|f| f.is_usize() || matches!(f, Ty::Option { elem } if elem.is_usize()))))
}

pub(crate) fn is_index_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && s.layout.size == 8 && s.layout.align_log2 == 3 && s.layout.field_offsets == [0]
        && matches!(s.fields.as_slice(), [view] if shared_pointee(view).is_some_and(is_read_view)))
}

pub(crate) fn is_index_cursor(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 24, &[0,16])
        && matches!(s.fields.as_slice(), [view, f] if is_index_env(f)
            && matches!(shared_pointee(view), Some(Ty::Slice { elem }) if elem.is_usize())))
}

pub(crate) fn is_byte_zip(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 48, &[0, 16]) && s.fields.iter().all(is_shared_bytes)
        && s.fields.len() == 2)
}

/// The tuple passed by shared reference to the prefix predicate.
pub(crate) fn is_prefix_pair(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.lean_id.is_none_or(|id| id <= u64::from(u32::MAX))
        && TargetLayout::current().pointer_bytes() == 8
        && s.layout.size == 16 && s.layout.align_log2 == 3
        && matches!(s.layout.field_offsets.as_slice(), [0, 8] | [8, 0])
        && s.fields.len() == 2 && s.fields.iter().all(|f|
            matches!(shared_pointee(f), Some(Ty::Int(IntTy::U8)))))
}

pub(crate) fn is_prefix_temp(ty: &Ty) -> bool {
    matches!(
        shared_pointee(ty).and_then(shared_pointee).and_then(shared_pointee),
        Some(Ty::Int(IntTy::U8))
    )
}

pub(crate) fn is_prefix_cursor(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 56, &[0, 16, 32])
        && matches!(s.fields.as_slice(), [a, b, f] if is_shared_bytes(a) && is_shared_bytes(b) && empty_env(f)))
}

fn range_callback(range: &Ty, f: &Ty) -> bool {
    range_word(range) && shared_pointee(f).is_some_and(is_branch_env)
}

pub(crate) fn empty_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if s.fields.is_empty() && s.layout.size == 0
        && s.layout.align_log2 == 0 && s.layout.field_offsets.is_empty())
}

fn inserted_callback(view: &Ty, g: &Ty) -> bool {
    matches!(shared_pointee(view), Some(Ty::Slice { elem }) if is_page_bound(elem)) && empty_env(g)
}

pub(crate) fn is_child_map(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(), [src, f]
        if (cursor(s, 24, &[0,16]) && range_callback(src, f))
            || (cursor(s, 16, &[0,16]) && inserted_callback(src, f))))
}

pub(crate) fn is_child_chain(ty: &Ty, complete: bool) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [r, f, view, g, tail @ ..] = s.fields.as_slice() else { return false };
    range_callback(r, f)
        && inserted_callback(view, g)
        && if complete {
            cursor(s, 72, &[0, 16, 24, 40, 40, 56])
                && matches!(tail, [last, h] if r.structural_eq(last) && f.structural_eq(h))
        } else {
            cursor(s, 40, &[0, 16, 24, 40]) && tail.is_empty()
        }
}

/// Only PathCollect consumes these private, unadvanced iterators.
pub(crate) fn is_frame_cursor(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [Ty::Vec { elem }, tail @ ..] = s.fields.as_slice() else { return false };
    is_path_element(elem)
        && match tail {
            [] => cursor(s, 32, &[0]),
            [Ty::FnDef { .. }] => cursor(s, 32, &[0, 24]),
            _ => false,
        }
}

pub(crate) fn is_path_zip(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if cursor(s, 48, &[0, 16, 32, 40])
        && matches!(s.fields.as_slice(), [a, b, Ty::Int(IntTy::USIZE), Ty::Int(IntTy::USIZE)]
            if a.structural_eq(b) && matches!(shared_pointee(a),
                Some(Ty::Slice { elem }) if is_path_element(elem))))
}

pub(crate) fn is_record_cursor(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    match s.fields.as_slice() {
        [view] => {
            cursor(s, 16, &[0])
                && matches!(shared_pointee(view), Some(Ty::Slice { elem }) if is_shared_record(elem) || is_path_element(elem))
        }
        [view, count] => {
            cursor(s, 24, &[0, 16])
                && count.is_usize()
                && matches!(shared_pointee(view), Some(Ty::Slice { elem }) if range_word(elem))
        }
        _ => false,
    }
}

pub(crate) fn is_child_iter(ty: &Ty) -> bool {
    is_child_map(ty)
        || is_ring_cursor(ty)
        || is_entry_map(ty)
        || is_bound_cursor(ty)
        || is_child_chain(ty, false)
        || is_child_chain(ty, true)
        || is_record_cursor(ty)
        || is_range_map(ty)
}

/// The field types of each variant of an enum whose variants are structs.
pub fn variant_fields(ty: &Ty) -> Option<Vec<&[Ty]>> {
    let Ty::AdtEnum(aty) = ty else { return None };
    aty.variants
        .iter()
        .map(|v| match v {
            Ty::Struct(sty) => Some(sty.fields.as_slice()),
            _ => None,
        })
        .collect()
}

/// Whether `ty` is `Cow<[u8]>` (`Trusted.MirSemantics.isByteCow`).
pub fn is_byte_cow(ty: &Ty) -> bool {
    matches!(variant_fields(ty).as_deref(), Some([[borrowed], [owned]])
        if is_shared_bytes(borrowed) && is_byte_vec(owned))
}

/// `T` if `ty` is `Bound<T>` (`Trusted.MirSemantics.boundPayload`).
pub fn bound_payload(ty: &Ty) -> Option<&Ty> {
    let Ty::AdtEnum(aty) = ty else { return None };
    match variant_fields(ty)?.as_slice() {
        [[included], [excluded], []]
            if included.structural_eq(excluded) && aty.layout.discriminants == [0, 1, 2] =>
        {
            Some(included)
        }
        _ => None,
    }
}

/// Check all three physical variants of an endpoint, including
/// inactive payloads (`Trusted.MirSemantics.endpointPayloadV2`).
pub(crate) fn endpoint_payload(ty: &Ty) -> Option<&Ty> {
    let Ty::AdtEnum(e) = ty else { return None };
    crate::memory::layout_of_ty(ty, true)?;
    // The supported endpoints use direct tags. All three discriminants
    // must decode, even when the current arm has no payload.
    if e.layout.encoding != AdtTagEncoding::Direct
        || !e.layout.discriminants.iter().all(|&tag| e.layout.tag_in_range(tag))
    {
        return None;
    }
    bound_payload(ty)
}

/// Keys used by the RangeBounds and Borrow contracts.
pub(crate) fn is_bound_key_ref(ty: &Ty) -> bool {
    shared_pointee(ty).is_some_and(|k| {
        matches!(k, Ty::Int(IntTy { width: IntWidth::I64, signed: false })) || is_shared_bytes(k)
    })
}

/// Whether `ty` borrows a byte string: `&[u8]` or `&Vec<u8>`
/// (`Trusted.MirSemantics.isBorrowedKey`).
pub fn is_borrowed_key(ty: &Ty) -> bool {
    is_shared_bytes(ty) || shared_pointee(ty).is_some_and(is_byte_vec)
}

/// Whether the model has `Bound::<ty>::as_ref`
/// (`Trusted.MirSemantics.isBoundInput`).
pub fn is_bound_input(ty: &Ty) -> bool {
    ty.is_usize() || is_byte_vec(ty) || is_borrowed_key(ty)
}

/// Whether `ty` is a `Bound` of a borrowed key
/// (`Trusted.MirSemantics.isBorrowedBound`).
pub fn is_borrowed_bound(ty: &Ty) -> bool {
    bound_payload(ty).is_some_and(is_borrowed_key)
}

/// Whether `ty` is the borrow of a `Bound` of a borrowed key, such a `Bound`
/// itself, or the position of a cursor over keys: the start, the end, before a
/// key, or after one (`Trusted.MirSemantics.isBorrowedRangeEnum`).
pub fn is_borrowed_range_enum(ty: &Ty) -> bool {
    let is_position = matches!(variant_fields(ty).as_deref(), Some([[], [], [before], [after]])
        if is_shared_bytes(before) && is_shared_bytes(after));
    is_position
        || bound_payload(ty).is_some_and(|payload| {
            is_borrowed_key(payload) || shared_pointee(payload).is_some_and(is_borrowed_key)
        })
}

/// Whether a body may take `&ty` although `ty` holds a reference: its active
/// key is all that the reference gives access to
/// (`Trusted.MirSemantics.isKeyEnumReceiverV2`).
pub fn is_key_enum_receiver(ty: &Ty) -> bool {
    is_byte_cow(ty) || is_borrowed_bound(ty) || super::is_cursor_position(ty)
}

/// Whether `ty` is `String` (`Trusted.MirSemantics.isOwnedStringV2`).
pub fn is_string(ty: &Ty) -> bool {
    let words = TargetLayout::current().words(3);
    matches!(ty, Ty::Struct(sty) if sty.lean_id == Some(StructTy::STRING_ID)
        && sty.layout.size as u64 == words.size
        && sty.layout.align_log2 == words.align_log2
        && sty.layout.field_offsets == [0]
        && matches!(sty.fields.as_slice(), [bytes] if is_byte_vec(bytes)))
}
