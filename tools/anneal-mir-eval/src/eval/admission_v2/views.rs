// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shape checks for `byteViewLocalsV2`. Check the complete signature
//! before admitting the local types used by each group of operations.

use crate::{
    ir::{Body, IntTy, Mutability, Ty},
    value::{
        has_heap_handle_v2, is_borrowing_vec, is_branch_env, is_byte_cow, is_byte_vec,
        is_data_ty_v2, is_owned_data_ty_v2, is_pair_map, is_read_view, is_reader,
        is_service_buffer, is_service_field, is_shared_bytes, is_stored_pair,
        is_supported_v2_local_ty as local, is_txn_record, ring_storage, shared_pointee,
    },
};

fn word_option(t: &Ty) -> bool {
    matches!(t, Ty::Option { elem } if elem.is_usize())
}

fn word_slice(t: &Ty) -> bool {
    matches!(shared_pointee(t), Some(Ty::Slice { elem }) if elem.is_usize())
}

fn range(t: &Ty) -> bool {
    matches!(t, Ty::Range { elem } if elem.is_usize())
}

fn has_source_id(t: &Ty) -> bool {
    matches!(t, Ty::Struct(s) if s.lean_id.is_none_or(|id| u32::try_from(id).is_ok()))
}

fn byte_view(t: &Ty) -> bool {
    has_source_id(t)
        && matches!(t, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [Ty::Ref { pointee, .. }, counters @ ..]
            if matches!(&**pointee, Ty::Slice { elem } if **elem == Ty::Int(IntTy::U8))
                && counters.iter().all(|n| n.is_usize() || word_option(n))))
}

fn borrowing_buffer(t: &Ty) -> bool {
    let Ty::Struct(s) = t else { return is_borrowing_vec(t) };
    s.fields.iter().filter(|f| is_borrowing_vec(f)).count() == 1
        && s.fields.iter().all(|f| is_borrowing_vec(f) || is_owned_data_ty_v2(f))
}

fn builder(t: &Ty) -> bool {
    borrowing_buffer(t) || is_service_buffer(t)
}

fn query(t: &Ty) -> bool {
    has_source_id(t)
        && matches!(t, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [flag, page, index, key, value]
            if shared_pointee(flag) == Some(&Ty::Bool) && is_service_field(page)
                && shared_pointee(index).is_some_and(Ty::is_usize)
                && is_shared_bytes(key) && is_shared_bytes(value)))
}

fn removal(t: &Ty) -> bool {
    let ranges = |v| matches!(shared_pointee(v), Some(Ty::Slice { elem }) if range(elem));
    has_source_id(t)
        && matches!(t, Ty::Struct(s) if matches!(s.fields.as_slice(),
        [positions, keys, values, counters @ ..] if word_slice(positions)
            && ranges(keys) && ranges(values)
            && counters.len() == 4 && counters.iter().all(Ty::is_usize)))
}

fn service_ref(t: &Ty) -> bool {
    let Some(Ty::Struct(s)) = shared_pointee(t) else { return false };
    s.fields.iter().filter(|f| is_service_field(f)).count() == 1
        && s.fields.iter().filter(|f| is_borrowing_vec(f)).count() <= 1
        && s.fields
            .iter()
            .all(|f| is_service_field(f) || is_borrowing_vec(f) || is_owned_data_ty_v2(f))
}

fn entry_view(t: &Ty) -> bool {
    has_source_id(t)
        && matches!(t, Ty::Struct(s) if s.layout.size == 32
        && s.layout.align_log2 == 3 && matches!(s.layout.field_offsets.as_slice(), [0, 16] | [16, 0])
        && s.fields.len() == 2 && s.fields.iter().all(is_shared_bytes))
}

pub(super) fn view_ref(t: &Ty) -> bool {
    let Ty::Ref { mutability, pointee: p } = t else { return false };
    if *mutability == Mutability::Mut
        && matches!(&**p, Ty::Struct(s) if s.fields.first().is_some_and(is_shared_bytes))
    {
        return false;
    }
    byte_view(p)
        || builder(p)
        || service_ref(t)
        || is_branch_env(p)
        || (*mutability == Mutability::Shared && (entry_view(p) || removal(p) || query(p)))
        || is_txn_record(p)
        || crate::value::is_service_arc_ref(t)
}

pub(super) fn planner(b: &Body) -> bool {
    let [Ty::Vec { elem }, it, k, v, n, rest @ ..] = b.local_tys.as_slice() else { return false };
    b.arg_count == 4 && range(elem) && is_pair_map(it) && word_option(k) && word_option(v)
        && n.is_usize() && rest.iter().all(|t| local(t) || it.structural_eq(t)
            || matches!(t, Ty::Ref { mutability: Mutability::Mut, pointee } if it.structural_eq(pointee)))
}

fn page_space(args: &[Ty]) -> bool {
    match args {
        [q] => shared_pointee(q).is_some_and(query),
        [page, n, k, v, x, extra @ ..] => {
            is_service_field(page)
                && n.is_usize()
                && word_option(k)
                && word_option(v)
                && is_shared_bytes(x)
                && extra.len() <= 1
                && extra.iter().all(is_shared_bytes)
        }
        _ => false,
    }
}

fn forwarding(args: &[Ty]) -> bool {
    let [Ty::Ref { mutability: Mutability::Mut, pointee }, args @ ..] = args else { return false };
    let Ty::Struct(s) = &**pointee else { return false };
    let contains = |pred: fn(&Ty) -> bool| {
        builder(pointee) && s.fields.iter().any(|t| matches!(t, Ty::Vec { elem } if pred(elem)))
    };
    match args {
        [k] if is_byte_cow(k) => {
            contains(is_byte_cow)
                && s.fields.iter().any(|t| matches!(t, Ty::Vec { elem } if elem.structural_eq(k)))
        }
        [v] => shared_pointee(v).is_some_and(is_byte_vec) && contains(is_byte_cow),
        [view, ix, Ty::Bool] => {
            matches!(s.fields.as_slice(), [ring, bytes]
            if ring_storage(ring).is_some() && is_byte_vec(bytes))
                && shared_pointee(view).is_some_and(is_read_view)
                && word_slice(ix)
        }
        [view, last] => {
            contains(is_stored_pair)
                && shared_pointee(view).is_some_and(is_read_view)
                && (word_slice(last)
                    || word_option(last)
                    || matches!(shared_pointee(last), Some(t @ Ty::AdtEnum(_))
                        if is_owned_data_ty_v2(t)))
        }
        _ => false,
    }
}

fn fresh_builder(b: &Body) -> bool {
    let [owner @ Ty::Struct(s), x, y, n, rest @ ..] = b.local_tys.as_slice() else { return false };
    let [data @ .., a, z] = s.fields.as_slice() else { return false };
    let service = |t| {
        matches!(shared_pointee(t), Some(Ty::Struct(s)) if
        s.lean_id.is_some_and(|id| (3 << 32..4 << 32).contains(&id)) && s.layout.size != 0
            && s.fields.is_empty() && s.layout.field_offsets.is_empty())
    };
    matches!(b.arg_count, 4 | 5)
        && n.is_usize()
        && rest.len() >= b.arg_count - 3
        && ((service(x) && service(y)) || is_service_buffer(owner))
        && a.structural_eq(x)
        && z.structural_eq(y)
        && data.iter().filter(|t| is_borrowing_vec(t)).count() == 1
        && data.iter().all(|t| is_borrowing_vec(t) || is_owned_data_ty_v2(t))
        && rest[..b.arg_count - 3].iter().all(word_option)
        && rest[b.arg_count - 3..].iter().all(|t| local(t) || is_borrowing_vec(t))
}

fn reader_ref(t: &Ty) -> bool {
    shared_pointee(t).is_some_and(is_reader)
}

fn service(b: &Body) -> bool {
    let [ret, first, rest @ ..] = b.local_tys.as_slice() else { return false };
    let ordinary = |t: &Ty| local(t) || reader_ref(t);
    if reader_ref(first)
        && local(ret)
        && (b.arg_count == 1
            || (b.arg_count == 2
                && rest.first().is_some_and(|t| t.is_usize() || is_shared_bytes(t))))
        && rest.iter().all(ordinary)
    {
        return true;
    }
    if let Ty::Ref { mutability: Mutability::Mut, pointee } = first
        && let Ty::Struct(s) = &**pointee
        && let [view, temps @ ..] = rest
    {
        return b.arg_count == 2
            && *ret == Ty::Unit
            && reader_ref(view)
            && builder(pointee)
            && s.fields.iter().any(|f| matches!(f, Ty::Vec { elem } if is_byte_cow(elem)))
            && temps.iter().all(|t| ordinary(t) || t.structural_eq(first));
    }
    if !service_ref(first) && !shared_pointee(first).is_some_and(is_txn_record) {
        return false;
    }
    is_data_ty_v2(ret)
        && match (b.arg_count, rest) {
            (1, _) => {
                *ret == Ty::Bool
                    && rest
                        .iter()
                        .all(|t| local(t) || shared_pointee(t).is_some_and(is_borrowing_vec))
            }
            (3, [view, indices, ..]) => {
                word_slice(indices)
                    && shared_pointee(view).is_some_and(is_read_view)
                    && rest.iter().all(|t| local(t) || shared_pointee(t).is_some_and(is_read_view))
            }
            _ => false,
        }
}

fn metadata(t: &Ty) -> bool {
    matches!(t, Ty::RawPtr { mutability: Mutability::Shared, pointee }
        if matches!(&**pointee, Ty::Slice { elem } if range(elem)))
}

fn ordinary_view(b: &Body) -> bool {
    let [ret, rest @ ..] = b.local_tys.as_slice() else { return false };
    let Some(args) = rest.get(..b.arg_count) else { return false };
    if !local(ret)
        || !rest.iter().all(|t| local(t) || view_ref(t) || metadata(t))
        || (!rest.iter().any(view_ref) && rest.iter().any(metadata))
    {
        return false;
    }
    if *ret == Ty::Bool && page_space(args) {
        return true;
    }
    if *ret == Ty::Unit
        && (forwarding(args)
            || match args {
                [r @ Ty::Ref { mutability: Mutability::Mut, .. }, plan] => {
                    view_ref(r) && (word_slice(plan) || removal(plan))
                }
                [Ty::Ref { mutability: Mutability::Mut, pointee }] => {
                    matches!(&**pointee, Ty::Struct(_))
                        && is_owned_data_ty_v2(pointee)
                        && has_heap_handle_v2(pointee)
                }
                _ => false,
            })
    {
        return true;
    }
    args.iter().all(|t| match t {
        Ty::Ref { pointee, .. } if matches!(&**pointee, Ty::Vec { .. }) => false,
        Ty::Ref { pointee, .. }
            if matches!(&**pointee, Ty::Slice { elem }
            if **elem == Ty::Int(IntTy::U8)) =>
        {
            true
        }
        _ => view_ref(t) || is_data_ty_v2(t),
    })
}

pub(super) fn split_tuple(t: &Ty) -> bool {
    has_source_id(t)
        && matches!(t, Ty::Struct(s)
        if matches!(s.fields.as_slice(), [left @ Ty::OpaqueHandle(a), key, right]
            if crate::value::is_opaque_handle_admitted(a)
                && left.structural_eq(right) && is_byte_cow(key)))
}

pub(super) fn split_result(t: &Ty) -> bool {
    matches!(crate::value::variant_fields(t).as_deref(), Some([[ok], [err]])
        if split_tuple(ok) && is_owned_data_ty_v2(err))
}

fn entry_loan(t: &Ty) -> bool {
    matches!(shared_pointee(t), Some(Ty::Vec { elem }) if is_stored_pair(elem))
}

fn factory(t: &Ty) -> bool {
    has_source_id(t)
        && matches!(t, Ty::Struct(s) if s.layout.size == 40
        && s.layout.align_log2 == 3 && s.layout.field_offsets == [0, 8, 16, 24, 32]
        && matches!(s.fields.as_slice(), [alloc, arc, k, v, entries] if
            is_service_field(alloc) && crate::value::is_service_arc_ref(arc)
            && shared_pointee(k).is_some_and(word_option)
            && shared_pointee(v).is_some_and(word_option) && entry_loan(entries)))
}

fn txn_local(t: &Ty) -> bool {
    is_txn_record(t)
        || matches!(t, Ty::Ref { pointee, .. } if is_txn_record(pointee))
        || crate::value::is_service_arc_ref(t)
        || factory(t)
        || shared_pointee(t).is_some_and(factory)
}

fn txn_input(t: &Ty) -> bool {
    match shared_pointee(t) {
        Some(Ty::Slice { elem }) => {
            elem.is_usize() || **elem == Ty::Int(IntTy::U8) || crate::value::is_spliced_child(elem)
        }
        Some(Ty::OpaqueHandle(l)) => crate::value::is_opaque_handle_admitted(l),
        Some(p) => {
            is_shared_bytes(p)
                || crate::value::is_entry_buffer_ref(t)
                || is_read_view(p)
                || is_data_ty_v2(p)
        }
        None => is_owned_data_ty_v2(t),
    }
}

fn optional_bytes(t: &Ty) -> bool {
    matches!(crate::value::variant_fields(t).as_deref(), Some([[], [a]]) if is_shared_bytes(a))
}

fn bound_comparison(t: &Ty) -> bool {
    matches!(t, Ty::Tuple { fields }
        if matches!(fields.as_slice(), [a, b] if a.structural_eq(b) && optional_bytes(a)))
}

/// Mirror `unsupportedLocalReadV2`. Admission of a private temporary
/// does not let a Copy operand duplicate its buffer or closure.
pub(in crate::eval) fn readable(t: &Ty, is_move: bool) -> bool {
    use crate::value::{
        is_buffer_cursor, is_child_chain, is_child_iter, is_child_view, is_entry_env, is_guard_env,
        is_index_cursor, is_index_env, is_owned_key_cursor, is_prefix_pair, is_prefix_temp,
        is_record_cursor, is_split_loan, is_vec_cursor,
    };

    if local(t)
        || view_ref(t)
        || is_prefix_temp(t)
        || shared_pointee(t).is_some_and(is_prefix_pair)
        || is_index_env(t)
        || is_index_cursor(t)
        || metadata(t)
        || is_branch_env(t)
        || is_child_view(t)
        || bound_comparison(t)
        || factory(t)
        || shared_pointee(t).is_some_and(factory)
        || (is_split_loan(t) && !is_buffer_cursor(t))
    {
        return true;
    }
    match t {
        Ty::Ref { mutability: Mutability::Mut, pointee } => {
            is_index_env(pointee)
                || is_vec_cursor(pointee)
                || is_record_cursor(pointee)
                || (is_move && is_child_chain(pointee, true))
        }
        Ty::Option { elem } => is_child_view(elem),
        _ => {
            is_move
                && (is_child_iter(t)
                    || is_entry_env(t)
                    || query(t)
                    || is_guard_env(t)
                    || is_borrowing_vec(t)
                    || is_owned_key_cursor(t)
                    || is_vec_cursor(t)
                    || is_service_buffer(t)
                    || is_buffer_cursor(t)
                    || split_tuple(t)
                    || split_result(t))
        }
    }
}

fn txn_temp(t: &Ty, first: &Ty) -> bool {
    use crate::value::{
        is_child_chain, is_child_view, is_entry_map, is_path_cursor, is_record_cursor,
        is_record_into_iter, is_shared_record, is_split_loan, variant_fields,
    };
    let record_cursor = |ty| is_record_cursor(ty) || is_record_into_iter(ty) || is_path_cursor(ty);
    if local(t)
        || first.structural_eq(t)
        || view_ref(t)
        || is_service_buffer(t)
        || split_tuple(t)
        || split_result(t)
        || factory(t)
        || shared_pointee(t).is_some_and(factory)
        || entry_loan(t)
        || is_entry_map(t)
        || is_split_loan(t)
        || is_branch_env(t)
        || crate::value::is_range_map(t)
        || crate::value::is_bound_cursor(t)
        || crate::value::is_child_map(t)
        || is_child_chain(t, false)
        || is_child_chain(t, true)
        || is_child_view(t)
        || record_cursor(t)
        || query(t)
    {
        return true;
    }
    match t {
        Ty::Vec { elem } => is_stored_pair(elem),
        Ty::Tuple { .. } => bound_comparison(t),
        Ty::Ref { mutability: Mutability::Mut, pointee } => {
            is_child_chain(pointee, true) || record_cursor(pointee)
        }
        Ty::Ref { mutability: Mutability::Shared, pointee } => optional_bytes(pointee),
        Ty::Option { elem } => is_child_view(elem),
        Ty::Struct(_) => crate::value::is_guard_env(t),
        Ty::AdtEnum(_) => match variant_fields(t).as_deref() {
            Some([[], [r @ Ty::Ref { mutability: Mutability::Shared, pointee }]]) => {
                is_shared_bytes(r) || is_shared_record(pointee)
            }
            Some([[], [Ty::Ref { mutability: Mutability::Mut, pointee }]]) => {
                crate::value::is_plan_or_child(pointee)
            }
            Some([[], [e]]) => entry_view(e),
            _ => false,
        },
        _ => false,
    }
}

/// A constructor takes exactly its four loans. Methods can reborrow
/// them, but the result must be owned. The page constructor borrows
/// services and the entry vector through a shared closure environment.
fn transaction(b: &Body) -> bool {
    let [ret, first, rest @ ..] = b.local_tys.as_slice() else { return false };
    if is_txn_record(ret)
        && let Ty::Struct(record) = ret
    {
        return b.arg_count == 4
            && rest.len() >= 3
            && record.fields[..4] == b.local_tys[1..5]
            && rest[3..].iter().all(|t| local(t) || t.structural_eq(&record.fields[3]));
    }
    if shared_pointee(first).is_some_and(factory) {
        return b.arg_count == 2
            && is_service_buffer(ret)
            && rest.first().and_then(shared_pointee).is_some_and(range)
            && rest.iter().all(|t| {
                local(t)
                    || crate::value::is_service_arc_ref(t)
                    || entry_loan(t)
                    || crate::value::is_split_loan(t)
                    || is_service_buffer(t)
                    || matches!(t, Ty::Ref { pointee, .. } if is_service_buffer(pointee))
            });
    }
    let Ty::Ref { mutability, pointee } = first else { return false };
    if !is_txn_record(pointee) {
        return false;
    }
    if *mutability == Mutability::Shared
        && !(b.arg_count == 2
            && rest.iter().any(factory)
            && rest.first().is_some_and(crate::value::is_entry_buffer_ref))
    {
        return b.arg_count == 3 && service(b);
    }
    let Some(n) = b.arg_count.checked_sub(1) else { return false };
    n <= rest.len()
        && is_owned_data_ty_v2(ret)
        && rest[..n].iter().all(txn_input)
        && rest[n..].iter().all(|t| txn_temp(t, first))
}

pub(super) fn byte_view_locals(b: &Body) -> bool {
    if b.local_tys.iter().any(txn_local) {
        return transaction(b);
    }
    if b.local_tys.iter().skip(1).any(service_ref) {
        return service(b) || super::child_callback(b);
    }
    planner(b)
        || fresh_builder(b)
        || super::mapper_locals(b)
        || super::child_callback(b)
        || super::takes_key_buffer(b)
        || super::builds_page(b)
        || ordinary_view(b)
}
