// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Restrictions on the extra locals admitted by cursor signatures. These
//! follow the priority of `byteViewLocalsV2` in `Trusted.MirSemantics.Enum`.
//! A callback environment is private to its mapper and the lookup using it.

use crate::{
    ir::{Body, Mutability, Ty},
    value::{
        is_cached_reader, is_cursor_position, is_data_ty_v2, is_edit_env, is_edit_loan,
        is_edit_receiver, is_edit_result, is_failure_ref, is_fetch_env, is_frame_cursor, is_handle,
        is_hint, is_leaf_cursor, is_lease_guard, is_lease_mapper, is_owned_data_ty_v2,
        is_path_element, is_read_view, is_reader, is_record_cursor, is_seek_env,
        is_service_arc_ref, is_service_buffer, is_service_field, is_shared_bytes,
        is_storage_record, is_supported_v2_local_ty, is_txn_record, is_txn_ref, is_vec_cursor,
        mut_pointee, shared_pointee,
    },
};

fn is_view_ref(t: &Ty) -> bool {
    super::views::view_ref(t)
        && matches!(t, Ty::Ref { pointee, .. } if crate::value::is_byte_view(pointee)
            || crate::value::is_entry_view(pointee))
}

fn reader_ref(t: &Ty) -> bool {
    shared_pointee(t).is_some_and(is_reader)
}

fn map_local(t: &Ty) -> bool {
    is_supported_v2_local_ty(t) || shared_pointee(t).is_some_and(is_read_view)
}

fn word_option(t: &Ty) -> bool {
    matches!(t, Ty::Option { elem } if elem.is_usize())
}

fn word_slice(t: &Ty) -> bool {
    matches!(shared_pointee(t), Some(Ty::Slice { elem }) if elem.is_usize())
}

fn transaction_local(t: &Ty) -> bool {
    is_txn_ref(t)
        || is_txn_record(t)
        || is_edit_env(t)
        || is_service_arc_ref(t)
        || crate::value::is_status_ref(t)
        || is_failure_ref(t)
        || super::views::factory_local(t)
}

fn edit_local(t: &Ty) -> bool {
    is_supported_v2_local_ty(t)
        || (transaction_local(t) && !is_failure_ref(t))
        || super::views::view_ref(t)
        || reader_ref(t)
        || is_service_buffer(t)
        || is_fetch_env(t)
        || is_seek_env(t)
        || is_record_cursor(t)
        || is_vec_cursor(t)
        || is_frame_cursor(t)
        || mut_pointee(t).is_some_and(|c| is_vec_cursor(c) || is_record_cursor(c))
}

fn transaction_locals(body: &Body, ret: &Ty, first: &Ty, rest: &[Ty]) -> bool {
    let count = body.arg_count;
    if count == 0 || count > rest.len() + 1 {
        return false;
    }
    if let [arg, Ty::Unit, Ty::Bool, status @ Ty::Ref { mutability: Mutability::Shared, pointee }] =
        rest
        && let Some(cursor) = mut_pointee(first)
        && crate::value::is_read_cursor(cursor)
        && crate::value::is_status_ref(status)
    {
        return count == 2 && pointee.structural_eq(arg) && arg.structural_eq(ret);
    }
    let (args, temps) = rest.split_at(count - 1);
    if is_edit_env(first) {
        return matches!(args, [arg] if *arg == Ty::Unit && is_edit_result(ret)
                || *ret == Ty::Unit && is_failure_ref(arg))
            && temps.iter().all(|t| is_supported_v2_local_ty(t) || is_edit_loan(t));
    }
    if is_edit_receiver(first) {
        let output = is_owned_data_ty_v2(ret)
            || shared_pointee(ret).is_some_and(is_path_element)
            || count == 1
                && is_txn_record(ret)
                && matches!(ret, Ty::Struct(s) if s.fields.len() == 7);
        return output
            && args.iter().all(|t| {
                is_supported_v2_local_ty(t)
                    && (is_owned_data_ty_v2(t)
                        || is_cursor_position(t)
                        || word_slice(t)
                        || is_shared_bytes(t))
            })
            && temps.iter().all(edit_local);
    }
    if is_txn_record(ret)
        && let Ty::Struct(record) = ret
    {
        return (count == 4 || count == 5 && record.fields.len() == 8)
            && record.fields[..count]
                .iter()
                .zip(&body.local_tys[1..])
                .all(|(a, b)| a.structural_eq(b))
            && temps
                .iter()
                .all(|t| is_supported_v2_local_ty(t) || t.structural_eq(&record.fields[3]));
    }
    super::views::transaction_method(body, ret, first, rest)
}

/// A scan may use a shared accessor as a temporary. Restrict both the
/// receiver and the other parameters before admitting any such loans.
fn reader_locals(count: usize, ret: &Ty, first: &Ty, rest: &[Ty]) -> bool {
    let scan = match (count, mut_pointee(first), rest) {
        (1, Some(Ty::Struct(s)), _) => matches!(s.fields.as_slice(),
            [Ty::Vec { elem }, pos, resolver, hint] if is_storage_record(elem) &&
                word_option(pos) && is_handle(resolver) && is_hint(hint)),
        (3, Some(Ty::Struct(s)), [key, index, ..]) => matches!(s.fields.as_slice(),
            [a, root, q, i, j] if is_handle(a) && is_data_ty_v2(root) && is_handle(q)
                && word_option(i) && word_option(j) && is_storage_record(key) && is_service_field(index)),
        (3, None, [data, pos, ..]) => {
            shared_pointee(first).is_some_and(is_path_element)
                && is_data_ty_v2(data)
                && word_option(pos)
        }
        (4, None, [pos, path, fetch, ..]) => {
            is_handle(first)
                && is_cursor_position(pos)
                && matches!(mut_pointee(path), Some(Ty::Vec { elem }) if is_path_element(elem))
                && mut_pointee(fetch).is_some_and(is_fetch_env)
        }
        _ => false,
    };
    if scan {
        let writer = count == 3 && mut_pointee(first).is_some();
        return is_owned_data_ty_v2(ret)
            && rest.iter().all(|t| {
                map_local(t)
                    || reader_ref(t)
                    || is_cursor_position(t)
                    || writer
                        && matches!(mut_pointee(t), Some(view @ Ty::Struct(s))
                    if crate::value::is_byte_view(view) && matches!(s.fields.as_slice(),
                        [bytes] if mut_pointee(bytes).is_some()))
            });
    }
    if count == 3 && is_cached_reader(first) {
        return matches!(rest, [lease, depth, temps @ ..] if is_handle(lease) && depth.is_usize()
            && is_owned_data_ty_v2(ret) && temps.iter().all(|t| map_local(t) || reader_ref(t)));
    }
    if reader_ref(first) {
        return (count == 1
            || count == 2
                && rest.first().is_some_and(|arg| {
                    arg.is_usize() || is_shared_bytes(arg) || is_cursor_position(arg)
                }))
            && is_supported_v2_local_ty(ret)
            && rest.iter().all(|t| is_supported_v2_local_ty(t) || reader_ref(t));
    }
    // Cursor lookups call the accessor again for the count and key.
    // Each accessor may borrow a view, but no parameter can own a buffer.
    if !is_supported_v2_local_ty(ret)
        || !rest.iter().all(|t| is_supported_v2_local_ty(t) || is_view_ref(t))
    {
        return false;
    }
    if shared_pointee(first).is_some_and(is_leaf_cursor) {
        return count == 2 && rest.first().is_some_and(Ty::is_usize) && is_owned_data_ty_v2(ret);
    }
    count > 0
        && is_view_ref(first)
        && rest.iter().take(count - 1).all(|t| {
            is_data_ty_v2(t) || is_shared_bytes(t) || is_view_ref(t) || is_cursor_position(t)
        })
}

/// Match the priority of lease and transaction signatures in
/// `byteViewLocalsV2` before considering ordinary views or readers.
pub(super) fn byte_view_locals(body: &Body) -> bool {
    let [ret, first, rest @ ..] = body.local_tys.as_slice() else {
        return super::views::ordinary_locals(body);
    };
    if body.local_tys[1..].iter().any(is_lease_mapper) {
        return match (body.arg_count, rest) {
            (2, [index, temps @ ..]) => {
                is_lease_mapper(first)
                    && index.is_usize()
                    && is_lease_guard(ret)
                    && temps.iter().all(map_local)
            }
            (3, [lease, key, temps @ ..]) => {
                is_cached_reader(first)
                    && is_service_field(lease)
                    && is_shared_bytes(key)
                    && is_owned_data_ty_v2(ret)
                    && temps.iter().all(|t| map_local(t) || reader_ref(t) || is_lease_mapper(t))
            }
            _ => false,
        };
    }
    if body.local_tys.iter().any(transaction_local) {
        return transaction_locals(body, ret, first, rest);
    }
    super::views::ordinary_locals(body) || reader_locals(body.arg_count, ret, first, rest)
}
