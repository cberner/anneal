// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Structural predicates for cursor and transaction contracts. These match
//! the corresponding shapes in `Trusted.MirSemantics.Enum`. A matching shape
//! still needs layout and live-reference checks when it is used.

use super::{
    arc_service_layout, enum_admitted, has_heap_handle_v2, is_borrowed_range_enum, is_byte_vec,
    is_data_ty_v2, is_opaque_handle_admitted, is_opaque_storage_ok, is_owned_data_ty_v2,
    is_path_element, is_read_view, is_service_field, is_shared_bytes, is_storage_record,
    is_txn_record, ring_storage, shared_pointee, variant_fields,
};
use crate::ir::{IntTy, IntWidth, Mutability, StructTy, Ty};

const WORD: Ty = Ty::Int(IntTy::USIZE);
const U64: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });

fn ordinary(s: &StructTy) -> bool {
    s.lean_id.is_none_or(|id| u32::try_from(id).is_ok())
}

pub(crate) fn mut_pointee(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Ref { mutability: Mutability::Mut, pointee } => Some(pointee),
        _ => None,
    }
}

pub(crate) fn is_handle(ty: &Ty) -> bool {
    matches!(ty, Ty::OpaqueHandle(h) if is_opaque_handle_admitted(h))
}

pub(crate) fn is_hint(ty: &Ty) -> bool {
    matches!(ty, Ty::Enum(e) if enum_admitted(e))
}

/// Recognize the fields alone. Operations that construct an enum also
/// check its discriminants and layout.
pub(crate) fn option_field(ty: &Ty) -> Option<&Ty> {
    match variant_fields(ty).as_deref()? {
        [[], [inner]] => Some(inner),
        _ => None,
    }
}

pub(crate) fn result_fields(ty: &Ty) -> Option<(&Ty, &Ty)> {
    match variant_fields(ty).as_deref()? {
        [[ok], [err]] => Some((ok, err)),
        _ => None,
    }
}

pub(crate) fn is_leaf_cursor(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if ordinary(s)
        && matches!(s.fields.as_slice(), [page, WORD, WORD] if is_handle(page)))
}

pub(crate) fn is_path_position(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [Ty::Vec { elem }, leaf] if is_path_element(elem) && is_leaf_cursor(leaf)))
}

fn is_batch_buffer(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if ordinary(s) && matches!(s.fields.as_slice(),
        [ring, bytes] if ring_storage(ring).is_some() && is_byte_vec(bytes)))
}

pub(crate) fn is_leaf_run(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [root, hint, Ty::Range { elem }, entries, U64]
            if is_storage_record(root) && is_hint(hint) && elem.is_usize() && is_batch_buffer(entries)))
}

pub(crate) fn is_pending_insert(ty: &Ty) -> bool {
    let Ty::Box { pointee } = ty else { return false };
    matches!(&**pointee, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [hint, Ty::Option { elem: a }, Ty::Option { elem: b }, entries, U64]
            if is_hint(hint) && is_byte_vec(a) && is_byte_vec(b) && is_batch_buffer(entries)))
}

pub(crate) fn is_edit_state(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [pos, Ty::Vec { elem }, Ty::Bool, Ty::Bool, run, Ty::Option { elem: pending }]
            if option_field(pos).is_some_and(is_path_position) && elem.is_usize()
                && option_field(run).is_some_and(is_leaf_run) && is_pending_insert(pending)))
        && is_owned_data_ty_v2(ty)
}

pub(crate) fn is_read_cursor(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [root, Ty::Vec { elem }, opt, resolver, hint, Ty::Bool, Ty::Unit, Ty::Unit]
            if is_storage_record(root) && is_path_element(elem)
                && option_field(opt).is_some_and(is_leaf_cursor) && is_handle(resolver) && is_hint(hint)))
}

pub(crate) fn is_cursor_option(ty: &Ty) -> bool {
    option_field(ty).and_then(shared_pointee).is_some_and(is_read_cursor)
}

pub(crate) fn is_cursor_position(ty: &Ty) -> bool {
    matches!(ty, Ty::AdtEnum(a) if a.variants.len() == 4 && is_borrowed_range_enum(ty))
}

pub(crate) fn is_storage_failure(ty: &Ty) -> bool {
    let Ty::AdtEnum(a) = ty else { return false };
    let has = |field: Ty| {
        a.variants.iter().any(
            |v| matches!(v, Ty::Struct(s) if matches!(s.fields.as_slice(), [t] if *t == field)),
        )
    };
    has(Ty::OpaqueBoxedError)
        && has(Ty::OpaquePanicLocation)
        && is_owned_data_ty_v2(ty)
        && is_opaque_storage_ok(false, ty)
}

pub(crate) fn is_status_ref(ty: &Ty) -> bool {
    shared_pointee(ty).and_then(result_fields).is_some_and(|(ok, err)| {
        (matches!(ok, Ty::Bool | Ty::Unit) || option_field(ok).is_some_and(is_leaf_cursor))
            && is_storage_failure(err)
    })
}

pub(crate) fn is_failure_ref(ty: &Ty) -> bool {
    shared_pointee(ty).is_some_and(is_storage_failure)
}

pub(crate) fn is_fetch_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if match s.fields.as_slice() {
        [lease] => is_service_field(lease),
        [lease, hint] => is_service_field(lease) && shared_pointee(hint).is_some_and(is_hint),
        _ => false,
    })
}

pub(crate) fn is_seek_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [root, path, leaf, page, hint, pos]
            if shared_pointee(root).is_some_and(is_storage_record)
                && matches!(mut_pointee(path), Some(Ty::Vec { elem }) if is_path_element(elem))
                && mut_pointee(leaf).and_then(option_field).is_some_and(is_leaf_cursor)
                && mut_pointee(page).is_some_and(is_handle)
                && mut_pointee(hint).is_some_and(is_hint)
                && shared_pointee(pos).is_some_and(is_cursor_position)))
}

pub(crate) fn is_edit_receiver(ty: &Ty) -> bool {
    matches!(ty, Ty::Ref { pointee, .. } if matches!(&**pointee, Ty::Struct(s)
        if s.fields.len() == 8 && is_txn_record(pointee)))
}

pub(crate) fn is_edit_loan(ty: &Ty) -> bool {
    mut_pointee(ty).is_some() && is_edit_receiver(ty)
}

fn single_loan_env(ty: &Ty) -> Option<&Ty> {
    let Ty::Struct(s) = ty else { return None };
    let [field] = s.fields.as_slice() else { return None };
    (ordinary(s) && s.layout.size == 8 && s.layout.align_log2 == 3 && s.layout.field_offsets == [0])
        .then_some(field)
}

pub(crate) fn is_edit_env(ty: &Ty) -> bool {
    single_loan_env(ty).is_some_and(is_edit_loan)
}

pub(crate) fn is_run_env(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if ordinary(s) && matches!(s.fields.as_slice(),
        [page, index, hint] if shared_pointee(page).is_some_and(is_storage_record)
            && shared_pointee(index).is_some_and(Ty::is_usize)
            && shared_pointee(hint).is_some_and(is_hint)))
}

pub(crate) fn is_gap_env(ty: &Ty) -> bool {
    single_loan_env(ty).and_then(shared_pointee).is_some_and(Ty::is_usize)
}

pub(crate) fn is_table_owner(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [a, b, root, queue, Ty::Vec { elem }, tracker, Ty::Unit, Ty::Unit] = s.fields.as_slice()
    else {
        return false;
    };
    let plain =
        |t| is_data_ty_v2(t) && !has_heap_handle_v2(t) && !super::has_interior_mutability_v2(t);
    is_handle(a)
        && is_handle(b)
        && plain(root)
        && plain(elem)
        && (arc_service_layout(queue).is_some()
            || matches!(queue, Ty::OpaqueHandle(h) if h.size == 8 && h.align_log2 == 3
                && h.field_offsets.is_empty()))
        && arc_service_layout(tracker).is_some()
}

pub(crate) fn is_table_ref(ty: &Ty) -> bool {
    matches!(ty, Ty::Ref { pointee, .. } if is_table_owner(pointee))
}

pub(crate) fn is_txn_ref(ty: &Ty) -> bool {
    matches!(ty, Ty::Ref { pointee, .. } if is_txn_record(pointee) || is_table_owner(pointee))
}

pub(crate) fn is_cached_reader(ty: &Ty) -> bool {
    matches!(shared_pointee(ty), Some(Ty::Struct(s)) if matches!(s.fields.as_slice(),
        [a, b, slot, rest @ ..] if is_handle(a) && is_handle(b)
            && option_field(slot).is_some_and(is_handle) && rest.iter().all(is_data_ty_v2)))
}

pub(crate) fn is_entry_view(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if ordinary(s) && s.layout.size == 32
        && s.layout.align_log2 == 3 && matches!(s.layout.field_offsets.as_slice(), [0, 16] | [16, 0])
        && s.fields.len() == 2 && s.fields.iter().all(is_shared_bytes))
}

pub(crate) fn is_byte_view(ty: &Ty) -> bool {
    let Ty::Struct(s) = ty else { return false };
    let [Ty::Ref { pointee, .. }, rest @ ..] = s.fields.as_slice() else { return false };
    ordinary(s)
        && matches!(&**pointee, Ty::Slice { elem } if **elem == Ty::Int(IntTy::U8))
        && rest.iter().all(|t| t.is_usize() || matches!(t, Ty::Option { elem } if elem.is_usize()))
}

/// These slots contain further loans. Validate the decoded fields and
/// include their referents when checking for overlap at a call boundary.
pub(crate) fn is_loan_record(ty: &Ty, is_mut: bool) -> bool {
    is_txn_record(ty)
        || super::is_branch_env(ty)
        || super::is_entry_env(ty)
        || is_mut && is_seek_env(ty)
        || is_fetch_env(ty)
        || is_byte_view(ty)
        || !is_mut && (super::is_reader(ty) || is_entry_view(ty))
}

pub(crate) fn is_lease_mapper(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if ordinary(s) && s.layout.size == 16
        && s.layout.align_log2 == 3 && s.layout.field_offsets == [0, 8]
        && matches!(s.fields.as_slice(), [view, lease]
            if shared_pointee(view).is_some_and(is_read_view) && is_service_field(lease)))
}

pub(crate) fn is_lease_guard(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(), [owner, WORD, WORD, Ty::AdtEnum(_), Ty::Unit]
        if matches!(variant_fields(owner).as_deref(),
            Some([[Ty::OpaqueHandle(_)], [Ty::OpaqueHandle(_)], [bytes], [Ty::OpaqueHandle(_)]])
                if is_byte_vec(bytes))))
        && is_owned_data_ty_v2(ty)
}

pub(crate) fn is_edit_result(ty: &Ty) -> bool {
    matches!(result_fields(ty), Some((ok, err)) if is_storage_failure(err)
        && matches!(option_field(ok), Some(Ty::Struct(s)) if matches!(s.fields.as_slice(),
            [key, value] if is_lease_guard(key) && is_lease_guard(value))))
}
