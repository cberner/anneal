// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use serde::Serialize;

use super::{
    addresses,
    library_ops::{BTreeSetOp, VecOp},
    rvalues::{
        AliasingMode, BinOp, CastKind, Operand, Place, PlaceElem, Rvalue, Statement, UnOp,
        check_binary_types, check_cast_types_for_mode, check_unary_types,
        refuse_overflow_pair_pointee,
    },
    target_layout::TargetLayout,
    terminators::{
        AbiKind, AssertKind, CallVia, CoreCallOp, Terminator, UnwindAction, VTableDesc,
        check_move_definitely_disjoint, check_move_disjoint, check_switch_targets,
    },
    types::{
        AdtTagEncoding, IntTy, IntWidth, KeyedEnum, Mutability, StructTy, TbLocalFacts, Ty,
        check_place_mention, check_use_retag, niche_field_only_sequential, niche_field_untagged,
        validate_constant,
    },
    x86::X86Requirement,
};

/// Match the two representations in `execCoreContractOpOutcome`.
/// The layout-carrying enum is only valid for a payload without
/// a dedicated `MirTy.option` layout.
fn option_unwrap_input(input: &Ty, inner: &Ty) -> bool {
    match input {
        Ty::Option { elem } => **elem == *inner,
        _ => {
            input.adt_option_payload() == Some(inner)
                && (inner.shared_niche()
                    || (Ty::Option { elem: Box::new(inner.clone()) }).v2_layout().is_none())
        }
    }
}

/// The payload addressed by Option::as_ref/as_mut, or moved by expect.
/// Require a nonempty frozen value with no embedded borrows, pointers or
/// owned allocations. In particular no inactive payload word carries a
/// second mutable loan and an unused fallback cannot require drop glue.
pub(super) fn tb_option_data(ty: &Ty) -> bool {
    match ty {
        Ty::Int(_) | Ty::Bool | Ty::NonZero(_) => true,
        Ty::Range { .. } => ty.is_owned_data(),
        Ty::Struct(st) => !st.fields().is_empty() && st.fields().iter().all(tb_option_data)
            && ty.v2_layout().is_some_and(|(size, _)| size != 0),
        _ => false,
    }
}

/// The compact Option layout or rustc's checked None/Some payload enum.
/// Require logical discriminants separately from the tag bit pattern.
pub(super) fn tb_option_input(opt: &Ty, inner: &Ty) -> bool {
    option_unwrap_input(opt, inner)
        && match opt {
            Ty::Option { elem } => elem.is_option_payload_supported_v2(),
            Ty::AdtEnum(adt) => {
                let l = adt.layout();
                l.discriminants() == [0, 1]
                    && l.tag_span().1 != 0
                    && match inner {
                        Ty::Ref { .. } => {
                            // Thin reference with a null pointer niche.
                            l.encoding() == AdtTagEncoding::Niche {
                                untagged: 1,
                                first: 0,
                                last: 0,
                                start: 0,
                            } && l.tag_span() == (0, l.size())
                                && Some((l.size(), l.align_log2())) == inner.v2_layout()
                                && matches!(adt.variants(), [_, Ty::Struct(payload)]
                                    if payload.layout().field_offsets() == [0])
                        }
                        _ => true,
                    }
            }
            _ => false,
        }
}

/// A missing byte view uses the data pointer as its niche. Its length
/// word is inactive. Unlike a thin reference, the tag spans half the
/// payload. Require the exact captured layout before borrowing the view.
fn byte_slice_option(opt: &Ty, inner: &Ty) -> bool {
    let Ty::AdtEnum(adt) = opt else { return false };
    let l = adt.layout();
    inner.is_shared_bytes()
        && opt.adt_option_payload() == Some(inner)
        && l.discriminants() == [0, 1]
        && l.tag_span() == (0, 8)
        && (l.size(), l.align_log2()) == (16, 3)
        && l.encoding() == AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start: 0 }
        && matches!(adt.variants(), [_, Ty::Struct(payload)]
            if payload.layout().field_offsets() == [0])
}

fn tb_slice_iterator_signature(op: &CoreCallOp, args: &[Ty], dst: &Ty) -> bool {
    let word = IntTy { width: IntWidth::Isize, signed: false };
    let usize_ty = Ty::Int(word);
    let shared = |t| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(t) };
    let indices = shared(Ty::Slice { elem: Box::new(usize_ty.clone()) });
    let range = Ty::Range { elem: Box::new(usize_ty.clone()) };
    let ranges = shared(Ty::Slice { elem: Box::new(range.clone()) });
    let windows = [indices.clone(), Ty::NonZero(word)];
    match (op, args) {
        (CoreCallOp::VecIntoIter, [v @ Ty::Vec { elem }]) => {
            (elem.is_cursor_element() || elem.is_path_element())
                && dst.slice_iterator_fields() == Some(&[v.clone(), usize_ty])
        }
        (CoreCallOp::VecIntoIterNext, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
            matches!(pointee.slice_iterator_fields(), Some([Ty::Vec { elem }, n])
                if *n == usize_ty && (elem.is_cursor_element() || elem.is_path_element())
                    && (dst.adt_option_payload() == Some(elem)
                    || matches!(dst, Ty::Option { elem: inner } if inner == elem)))
        }
        (CoreCallOp::SliceIter, [Ty::Ref { mutability: Mutability::Shared, pointee }])
            if matches!(&**pointee, Ty::Vec { .. }) =>
        {
            matches!(&**pointee, Ty::Vec { elem } if elem.is_shared_record() &&
                matches!(dst.slice_iterator_fields(), Some([view])
                    if view.record_slice_element() == Some(elem)))
        }
        (CoreCallOp::SliceIter, [s]) => {
            (*s == indices
                || *s == ranges
                || s.is_shared_bytes()
                || s.buffer_slice_element().is_some()
                || s.record_slice_element().is_some())
                && dst.slice_iterator_fields() == Some(std::slice::from_ref(s))
        }
        (CoreCallOp::SliceZip, [it, rhs]) => {
            matches!(it.slice_iterator_fields(), Some([left])
                if left.is_shared_bytes() && rhs.is_shared_bytes()
                    && dst.slice_iterator_fields() == Some(&[left.clone(), rhs.clone()]))
        }
        (CoreCallOp::SliceTakeWhile, [it, f]) => {
            matches!(it.slice_iterator_fields(), Some([left, right])
                if left.is_shared_bytes() && right.is_shared_bytes()
                    && dst.prefix_env() == Some(f))
        }
        (CoreCallOp::SliceIntoIter, [it]) => {
            it == dst && (it.is_buffer_cursor() || it.is_record_cursor())
        }
        (CoreCallOp::SliceEnumerate, [it]) => {
            it.slice_iterator_fields() == Some(std::slice::from_ref(&ranges))
                && dst.slice_iterator_fields() == Some(&[ranges, usize_ty])
        }
        (CoreCallOp::SliceTake, [it, n]) => {
            matches!(it.slice_iterator_fields(), Some([view]) if view.buffer_slice_element().is_some()
                && *n == usize_ty && dst.slice_iterator_fields() == Some(&[view.clone(), usize_ty]))
        }
        (CoreCallOp::SliceMap, [it, f]) => {
            matches!(it.slice_iterator_fields(), Some([view, n])
                if view.buffer_slice_element().is_some() && *n == usize_ty && dst.is_buffer_cursor()
                    && dst.slice_iterator_fields() == Some(&[view.clone(), n.clone(), f.clone()]))
                || matches!(it.slice_iterator_fields(), Some([view])
                    if view.buffer_slice_element().is_some_and(Ty::is_byte_pair)
                    && dst.mapped_slice() == view.buffer_slice_element().map(|elem| (elem, f))
                    && dst.slice_iterator_fields() == Some(&[view.clone(), f.clone()]))
                || (it.slice_iterator_fields() == Some(std::slice::from_ref(&indices))
                    && dst.mapped_slice() == Some((&usize_ty, f)))
        }
        (CoreCallOp::SliceWindows, [s, n]) => {
            *s == indices && *n == usize_ty && dst.slice_iterator_fields() == Some(&windows)
        }
        (CoreCallOp::SliceNext, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
            let Some(fields) = pointee.slice_iterator_fields() else { return false };
            let item = match fields {
                [s] if *s == indices => shared(usize_ty),
                [s] if *s == ranges => shared(range),
                [s, n] if *s == ranges && *n == usize_ty => {
                    Ty::Tuple { fields: vec![usize_ty, shared(range)] }
                }
                [s] if let Some(elem) = s.record_slice_element() => shared(elem.clone()),
                [view] | [view, Ty::Int(_)]
                    if view.buffer_slice_element().is_some_and(Ty::is_byte_pair)
                        && pointee.is_buffer_cursor() =>
                {
                    shared(view.buffer_slice_element().unwrap().clone())
                }
                _ if fields == windows => indices,
                _ => return false,
            };
            dst.adt_option_payload() == Some(&item)
                || matches!(dst, Ty::Option { elem } if **elem == item)
        }
        _ => false,
    }
}

/// The index type of a range operation. Only the default profile steps a
/// range over an integer type other than `usize`.
fn range_op_index(mode: AliasingMode, iter: &Ty) -> Option<&Ty> {
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    iter.range_iterator_index()
        .filter(|index| mode == AliasingMode::NoAliasingV2 || **index == usize_ty)
}

/// Forwarding a mutable pair builder may also take a shared byte view
/// and a shared slice of positions or an owned list of removals.
fn forward_inputs_v2(args: &[Ty]) -> bool {
    if let [Ty::Ref { mutability: Mutability::Mut, pointee: owner }, key] = args
        && key.is_byte_cow()
        && owner.is_borrowing_buffer_v2()
    {
        return matches!(&**owner, Ty::Struct(s)
            if s.fields().iter().any(|t| matches!(t, Ty::Vec { elem } if **elem == *key)));
    }
    if let [
        Ty::Ref { mutability: Mutability::Mut, pointee: owner },
        Ty::Ref { mutability: Mutability::Shared, pointee: key },
    ] = args
        && key.is_byte_vec()
        && owner.is_borrowing_buffer_v2()
    {
        return matches!(&**owner, Ty::Struct(s)
            if s.fields().iter().any(|t| matches!(t, Ty::Vec { elem } if elem.is_byte_cow())));
    }
    if let [
        Ty::Ref { mutability: Mutability::Mut, pointee },
        view,
        Ty::Ref { mutability: Mutability::Shared, pointee: removed },
        Ty::Bool,
    ] = args
        && matches!(&**pointee, Ty::Struct(s) if matches!(s.fields(), [ring, data]
            if ring.is_range_deque() && data.is_byte_vec()))
    {
        let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        return view.is_shared_view_v2()
            && matches!(&**removed, Ty::Slice { elem } if **elem == word);
    }
    let [Ty::Ref { mutability: Mutability::Mut, pointee }, view, last] = args else {
        return false;
    };
    let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    matches!(&**pointee, Ty::Struct(s) if s.fields().iter().any(|t|
        matches!(t, Ty::Vec { elem } if elem.is_byte_pair())))
        && pointee.is_borrowing_buffer_v2()
        && view.is_shared_view_v2()
        && match last {
            Ty::Ref { mutability: Mutability::Shared, pointee: removed } => {
                matches!(&**removed, Ty::Slice { elem } if **elem == word)
                    || (matches!(&**removed, Ty::AdtEnum(_)) && removed.is_owned_data())
            }
            Ty::Option { elem } => **elem == word,
            _ => false,
        }
}

/// A shared predicate either borrows its closure or checks a page with
/// its insertion index, fixed widths, and one or two byte slices.
fn page_space_query(args: &[Ty]) -> bool {
    let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    match args {
        [env] => env.is_query_ref(),
        [
            Ty::Ref { mutability: Mutability::Shared, pointee },
            pos,
            Ty::Option { elem: key },
            Ty::Option { elem: value },
            views @ ..,
        ] => {
            matches!(&**pointee, Ty::OpaqueHandle(_))
                && *pos == word
                && **key == word
                && **value == word
                && (1..=2).contains(&views.len())
                && views.iter().all(Ty::is_shared_bytes)
        }
        _ => false,
    }
}

/// The constructor takes exactly the four loans stored in its result.
/// A mutable receiver may also forward owned inputs and shared byte
/// or index views. No input can carry an exposed raw pointer.
fn transaction_locals(count: usize, locals: &[Ty]) -> bool {
    let [ret, first, rest @ ..] = locals else { return false };
    // Cursor::latch_errors inspects the discriminant of the owned
    // input through a shared temporary before returning that same type.
    if let [
        _,
        Ty::Ref { mutability: Mutability::Mut, pointee },
        arg,
        Ty::Unit,
        Ty::Bool,
        status @ Ty::Ref { mutability: Mutability::Shared, pointee: item },
    ] = locals
        && pointee.is_cursor()
        && status.is_status_ref()
    {
        return count == 2 && **item == *arg && arg == ret;
    }
    let ordinary = |t: &Ty| {
        // Range::len borrows the two checked endpoints. Unlike other
        // iterator states they contain no pointers or private fields.
        !t.has_raw_ptr_tb()
            && (t.is_supported_v2_local()
                || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_half_open_usize_range()))
    };
    if first.is_edit_env() {
        return count == 2
            && rest.first().is_some_and(|arg| ret.edit_signature(arg))
            && rest[1..].iter().all(|t| ordinary(t) || t.is_edit_loan());
    }
    if first.is_edit_ref() {
        let allowed = |t: &Ty| {
            ordinary(t)
                || t.is_byte_view_ref_v2()
                || (t.is_txn_local()
                    && !matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                        if pointee.is_storage_error()))
                || t.is_service_buffer()
                || t.is_reader_ref()
                || t.is_position()
                || t.is_pair_local()
                || t.is_fetch_env()
                || t.is_seek_env()
                || t.is_cursor_env_ref()
                || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.adt_option_payload().is_some_and(Ty::shared_word) ||
                        matches!(&**pointee, Ty::Option { elem } if elem.shared_word()))
        };
        let read = |t: &Ty| {
            matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_path_element())
        };
        return count > 0
            && (ret.is_owned_data()
                || read(ret)
                || (count == 1 && ret.is_txn_record() && ret.edit_state().is_none()))
            && rest[..count - 1].iter().all(|t| {
                ordinary(t)
                    && (t.is_owned_data()
                        || t.is_position()
                        || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if matches!(&**pointee, Ty::Slice { elem } if elem.is_byte() ||
                        **elem == Ty::Int(IntTy { width: IntWidth::Isize, signed: false }))))
            })
            && rest[count - 1..].iter().all(allowed);
    }
    if ret.is_txn_record()
        && let Ty::Struct(s) = ret
    {
        if let Some(state) = ret.edit_state() {
            return (count == 4 || (count == 5 && locals[5] == *state))
                && s.fields()[..4] == locals[1..=4]
                && locals[count + 1..].iter().all(|t| ordinary(t) || t == &locals[4]);
        }
        return count == 4
            && s.fields()[..4] == locals[1..=count]
            && locals[5..].iter().all(|t| ordinary(t) || t == &locals[4]);
    }
    if let Ty::Ref { mutability: Mutability::Shared, pointee } = first
        && pointee.is_leaf_factory()
    {
        return count == 2
            && ret.is_service_buffer()
            && matches!(rest.first(), Some(Ty::Ref { mutability: Mutability::Shared, pointee })
                if pointee.is_half_open_usize_range())
            && rest.iter().all(|t| {
                ordinary(t)
                    || t.is_service_arc_ref()
                    || t.is_leaf_factory_loan()
                    || t.is_split_loan()
                    || t.is_service_buffer()
                    || t.is_service_buffer_ref()
                    || t.adt_option_payload().is_some_and(|x| {
                        matches!(x,
                    Ty::Ref { mutability: Mutability::Shared, pointee } if pointee.is_byte_pair())
                    })
            });
    }
    if first.is_txn_ref()
        && first.is_service_ref_v2()
        && !(count == 2 && rest[0].is_entry_buffer_ref() && rest.iter().any(Ty::is_leaf_factory))
    {
        return count == 3 && service_locals_v2(count, locals);
    }
    // The caller can hold reader loans and local builders while the
    // transaction is borrowed. Never export those loans in the result.
    count > 0
        && first.is_txn_ref()
        && ret.is_owned_data()
        && !ret.has_raw_ptr_tb()
        && rest[..count - 1].iter().all(|t| {
            !t.has_raw_ptr_tb()
                && (t.is_owned_data()
                    || t.is_shared_view_v2()
                    || t.is_entry_buffer_ref()
                    || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_supported_v2_data() || pointee.is_shared_bytes()
                        || matches!(&**pointee, Ty::OpaqueHandle(_))
                        || matches!(&**pointee, Ty::Slice { elem } if elem.is_byte()
                            || elem.is_spliced_child()
                            || **elem == Ty::Int(IntTy { width: IntWidth::Isize, signed: false }))))
        })
        && rest[count - 1..].iter().all(|t| {
            ordinary(t)
                || t.is_service_arc_ref()
                || (first.is_table_ref()
                    && (t.is_txn_record() || t.is_txn_ref() || t.is_edit_env()))
                || t.adt_option_payload()
                    .is_some_and(|item| item.is_entry_v2() || item.is_shared_bytes())
                || t == first
                || t.is_byte_view_ref_v2()
                || t.is_service_buffer()
                || t.is_split_tuple()
                || t.is_split_result()
                || t.is_pair_local()
                || t.is_bound_comparison()
                || t.child_option().is_some()
                || t.child_fields().is_some()
                || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                if pointee.adt_option_payload().is_some_and(Ty::is_shared_bytes))
                || t.is_query_ref()
                || t.is_shared_query_env()
                || t.is_guard_env()
                || t.is_entry_closure()
                || t.is_split_loan()
                || t.is_leaf_factory_loan()
                || matches!(t, Ty::Vec { elem } if elem.is_byte_pair())
                || t.is_branch_env()
                || t.branch_mapper().is_some()
                || t.is_branch_callback()
                || t.adt_option_payload().is_some_and(|item| {
                    matches!(item,
                Ty::Ref { mutability: Mutability::Shared, pointee } if pointee.is_shared_record())
                        || matches!(item, Ty::Ref { mutability: Mutability::Mut, pointee }
                    if pointee.is_half_open_usize_range() || pointee.is_spliced_child())
                })
                || t.is_service_buffer_ref()
        })
}

/// A lookup may pass its borrowed view and page to an index mapper.
/// The environment's two shared loans stay within the call. Both the
/// lookup and the mapper return an owned result.
fn lease_lookup_locals(count: usize, locals: &[Ty]) -> bool {
    let [ret, first, rest @ ..] = locals else { return false };
    let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let ordinary = |t: &Ty| t.is_supported_v2_local() || t.is_shared_view_v2();
    match (count, rest) {
        (2, [arg, temps @ ..]) if first.is_lease_mapper() => {
            *arg == word && ret.is_lease_guard() && temps.iter().all(ordinary)
        }
        (3, [Ty::Ref { mutability: Mutability::Shared, pointee }, key, temps @ ..]) => {
            first.is_cached_reader()
                && ret.is_owned_data()
                && matches!(&**pointee, Ty::OpaqueHandle(_))
                && key.is_shared_bytes()
                && temps.iter().all(|t| ordinary(t) || t.is_reader_ref() || t.is_lease_mapper())
        }
        _ => false,
    }
}

/// Mirror serviceLocalsV2. The receiver is always shared. A planner
/// can also read a byte view and an index slice.
fn service_locals_v2(count: usize, locals: &[Ty]) -> bool {
    let [ret, first, rest @ ..] = locals else { return false };
    let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let reader = |t: &Ty| t.is_supported_v2_local() || t.is_reader_ref();
    if first.is_branch_callback() {
        return count == 2
            && rest.first() == Some(&word)
            && (ret.is_spliced_child() || ret.is_storage_record() || ret.child_fields().is_some())
            && rest.iter().all(|t| {
                reader(t)
                    || t.is_shared_bytes()
                    || t.adt_option_payload().is_some_and(Ty::is_shared_bytes)
            });
    }
    if count == 3 && first.is_cached_reader() {
        return matches!(rest, [Ty::OpaqueHandle(_), index, temps @ ..]
            if index == &word && ret.owned_lease_payload()
                && temps.iter().all(|t| reader(t) || t.is_shared_view_v2()));
    }
    // Relocation combines a branch accessor over the old lease
    // with a byte writer over the new one. Neither borrow escapes.
    if count == 3
        && let Ty::Ref { mutability: Mutability::Mut, pointee } = first
        && let [key, Ty::Ref { mutability: Mutability::Shared, pointee: map }, temps @ ..] = rest
        && key.is_storage_record()
        && map.is_lease_record()
        && matches!(&**pointee, Ty::Struct(s) if matches!(s.fields(),
            [Ty::OpaqueHandle(_), root, Ty::OpaqueHandle(_),
              Ty::Option { elem: k }, Ty::Option { elem: v }]
            if root.is_supported_v2_data() && **k == word && **v == word))
    {
        return ret.is_owned_data() && temps.iter().all(|t| reader(t)
            || (t.is_byte_view_ref_v2() && matches!(t, Ty::Ref { mutability: Mutability::Mut,
                pointee } if matches!(&**pointee, Ty::Struct(s) if matches!(s.fields(),
                    [Ty::Ref { mutability: Mutability::Mut, pointee }] if matches!(&**pointee, Ty::Slice { elem } if elem.is_byte()))))));
    }
    // Cursor and page-number traversal use one BranchAccessor over
    // a leased page, and return no references to the traversal.
    if ret.is_owned_data()
        && rest.iter().all(|t| reader(t) || t.is_position() || t.is_shared_view_v2())
    {
        match (count, first, rest) {
            (1, Ty::Ref { mutability: Mutability::Mut, pointee }, _)
                if matches!(&**pointee, Ty::Struct(s)
                    if matches!(s.fields(), [Ty::Vec { elem }, Ty::Option { elem: width },
                        Ty::OpaqueHandle(_), Ty::Enum(_)]
                        if elem.is_storage_record() && **width == word)) =>
            {
                return true;
            }
            (
                4,
                Ty::OpaqueHandle(_),
                [
                    pos,
                    Ty::Ref { mutability: Mutability::Mut, pointee: path },
                    Ty::Ref { mutability: Mutability::Mut, pointee: fetch },
                    ..,
                ],
            ) if pos.is_position()
                && fetch.is_fetch_env()
                && matches!(&**path, Ty::Vec { elem } if elem.is_path_element()) =>
            {
                return true;
            }
            (3, Ty::Ref { mutability: Mutability::Shared, pointee }, [d, w, ..])
                if pointee.is_path_element()
                    && d.is_supported_v2_data()
                    && matches!(w, Ty::Option { elem } if **elem == word) =>
            {
                return true;
            }
            _ => {}
        }
    }
    if first.is_reader_ref() {
        return (count == 1
            || (count == 2
                && rest
                    .first()
                    .is_some_and(|t| t == &word || t.is_shared_bytes() || t.is_position())))
            && ret.is_supported_v2_local()
            && rest.iter().all(reader);
    }
    if count == 2
        && *ret == Ty::Unit
        && let [view, temps @ ..] = rest
        && view.is_reader_ref()
    {
        return matches!(first, Ty::Ref { mutability: Mutability::Mut, pointee }
            if pointee.is_borrowing_buffer_v2() && matches!(&**pointee, Ty::Struct(s)
                if s.fields().iter().any(|t| matches!(t, Ty::Vec { elem } if elem.is_byte_cow()))))
            && temps.iter().all(|t| reader(t) || t == first);
    }
    if !first.is_service_ref_v2() || !ret.is_supported_v2_data() {
        return false;
    }
    if count == 1 && *ret == Ty::Bool {
        return rest.iter().all(|t| {
            t.is_supported_v2_local()
                || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                if matches!(&**pointee, Ty::Vec { elem } if elem.is_borrowing_vec_element()))
        });
    }
    count == 3
        && matches!(rest,
        [view, Ty::Ref { mutability: Mutability::Shared, pointee }, temps @ ..]
            if view.is_shared_view_v2()
                && matches!(&**pointee, Ty::Slice { elem } if **elem == word)
                && temps.iter().all(|t| t.is_supported_v2_local() || t.is_shared_view_v2()))
}

/// Mirror indexLocalsV2. Only a shared byte view crosses this boundary.
/// Neither the cursor nor the closure can occur in an entry signature.
fn index_locals_v2(count: usize, locals: &[Ty]) -> bool {
    let [ret, first, Ty::Ref { mutability: Mutability::Shared, pointee }, rest @ ..] = locals
    else {
        return false;
    };
    if count != 2 {
        return false;
    }
    let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let ordinary = |t: &Ty| t.is_supported_v2_local() || t.is_shared_view_v2();
    if first.is_shared_view_v2() {
        ret.is_supported_v2_data()
            && matches!(&**pointee, Ty::Slice { elem } if **elem == word)
            && rest.iter().all(|t| ordinary(t) || t.is_index_env_v2() || t.is_index_map_v2())
    } else {
        *ret == word
            && first.is_index_callback_v2()
            && **pointee == word
            && rest.iter().all(ordinary)
    }
}

/// Match the logical fields checked in execSliceIterator. The issuer of
/// each operation also authenticates the concrete iterator type.
pub(super) fn slice_iterator_signature(
    mode: AliasingMode,
    op: &CoreCallOp,
    args: &[Ty],
    dst: &Ty,
) -> bool {
    if mode != AliasingMode::ConcurrentV2 {
        match (op, args) {
            (CoreCallOp::SliceZip, [it, Ty::Ref { mutability: Mutability::Shared, pointee }])
                if let Some(elem) = dst.path_zip_element() =>
            {
                return matches!(&**pointee, Ty::Vec { elem: rhs } if **rhs == *elem)
                    && matches!(it.slice_iterator_fields(), Some([view])
                        if view.record_slice_element() == Some(elem));
            }
            (CoreCallOp::SliceIntoIter, [it]) if it.path_zip_element().is_some() => {
                return it == dst;
            }
            (CoreCallOp::SliceNext, [Ty::Ref { mutability: Mutability::Mut, pointee }])
                if let Some(elem) = pointee.path_zip_element() =>
            {
                let item =
                    Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(elem.clone()) };
                let pair = [item.clone(), item];
                // Both profiles return the compact option of the reference
                // tuple. A struct with the same fields has a distinct type.
                return matches!(dst, Ty::Option { elem }
                    if matches!(&**elem, Ty::Tuple { fields } if *fields == pair));
            }
            (CoreCallOp::VecIntoIter, [v])
                if dst.is_owning_cow_iter()
                    || dst.is_bound_iter()
                    || dst.frame_cursor(false).is_some() =>
            {
                return dst.slice_iterator_fields() == Some(std::slice::from_ref(v));
            }
            (CoreCallOp::SliceIter, [Ty::Ref { mutability: Mutability::Shared, pointee }])
                if pointee.is_range_deque() =>
            {
                return dst.is_ring_iter();
            }
            (CoreCallOp::SliceMap, [it, f]) if it.is_ring_iter() => {
                return dst.is_entry_map()
                    && matches!(dst.slice_iterator_fields(), Some([a, b, g])
                    if f == g && it.slice_iterator_fields() == Some(&[a.clone(), b.clone()]));
            }
            (CoreCallOp::SliceMap, [it, f]) if dst.is_child_map() => {
                return matches!(dst.slice_iterator_fields(), Some([a, b])
                    if b == f && (it == a || it.slice_iterator_fields() == Some(std::slice::from_ref(a))));
            }
            (CoreCallOp::SliceIntoIter, [it]) if it.complete_child_chain() => return it == dst,
            (CoreCallOp::SliceMap, [range, f]) if dst.branch_mapper().is_some() => {
                return range.is_half_open_usize_range() && dst.branch_mapper() == Some(f);
            }
            (CoreCallOp::SliceMap, [it, f]) if it.is_bound_iter() => {
                return dst.is_bound_iter()
                    && matches!(it.slice_iterator_fields(), Some([v])
                    if dst.slice_iterator_fields() == Some(&[v.clone(), f.clone()]));
            }
            (CoreCallOp::SliceMap, [it, f]) if it.frame_cursor(false).is_some() => {
                return dst.frame_cursor(true).is_some()
                    && matches!(it.slice_iterator_fields(), Some([v]) if
                        dst.slice_iterator_fields() == Some(&[v.clone(), f.clone()]));
            }
            (CoreCallOp::SliceMap, [it, f]) if it.is_owning_cow_iter() => {
                return dst.is_owning_cow_iter()
                    && matches!(it.slice_iterator_fields(), Some([v]) if
                        dst.slice_iterator_fields() == Some(&[v.clone(), f.clone()]));
            }
            (CoreCallOp::VecCollectOwned, [it]) => {
                return it.is_owning_cow_iter()
                    && matches!(it.slice_iterator_fields(), Some([_, Ty::FnDef { .. }]))
                    && matches!(dst, Ty::Vec { elem } if elem.is_byte_vec());
            }
            _ => {}
        }
    }
    if mode == AliasingMode::TreeBorrowsV3 {
        return tb_slice_iterator_signature(op, args, dst);
    }
    let u = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    // The concurrent model has the iterators over scalars only
    // (`Trusted.MirSemantics.isScalarIteratorState`).
    let has_elem = |elem: &Ty| match mode {
        AliasingMode::NoAliasingV2 => elem.is_sized_no_ref() || elem.is_owned_data(),
        _ => elem.is_array_eq_elem_supported(),
    };
    let element = |s: &Ty| match s {
        Ty::Ref { mutability, pointee } => match &**pointee {
            Ty::Slice { elem } if has_elem(elem) => {
                Some(Ty::Ref { mutability: *mutability, pointee: elem.clone() })
            }
            _ => None,
        },
        _ => None,
    };
    let fields = dst.slice_iterator_fields();
    match (op, args) {
        (CoreCallOp::VecIntoIterNext, [Ty::Ref { mutability: Mutability::Mut, pointee }])
            if mode == AliasingMode::NoAliasingV2 =>
        {
            if matches!(pointee.slice_iterator_fields(), Some([Ty::Vec { elem }, _])
                if elem.is_byte_pair())
            {
                pointee.is_pair_cursor()
                    && matches!(dst, Ty::Option { elem }
                        if matches!(&**elem, Ty::Tuple { fields } if fields.len() == 2
                            && fields.iter().all(Ty::is_shared_bytes)))
            } else {
                tb_slice_iterator_signature(op, args, dst)
            }
        }
        (CoreCallOp::SliceMap, _) if mode == AliasingMode::NoAliasingV2 => {
            dst.mapped_slice().is_some() && tb_slice_iterator_signature(op, args, dst)
        }
        (CoreCallOp::SliceIter, _)
            if mode == AliasingMode::NoAliasingV2 && dst.is_record_cursor() =>
        {
            tb_slice_iterator_signature(op, args, dst)
        }
        (CoreCallOp::SliceNext, [Ty::Ref { pointee, .. }])
            if mode == AliasingMode::NoAliasingV2 && pointee.is_record_cursor() =>
        {
            tb_slice_iterator_signature(op, args, dst)
        }
        (CoreCallOp::SliceIter | CoreCallOp::SliceTake, _)
            if mode == AliasingMode::NoAliasingV2 && dst.is_buffer_cursor() =>
        {
            tb_slice_iterator_signature(op, args, dst)
        }
        (CoreCallOp::SliceNext, [Ty::Ref { mutability: Mutability::Mut, pointee }])
            if mode == AliasingMode::NoAliasingV2 && pointee.is_buffer_cursor() =>
        {
            matches!(pointee.slice_iterator_fields(), Some([view] | [view, Ty::Int(_)])
                if matches!(dst, Ty::Option { elem }
                    if matches!(&**elem, Ty::Ref { mutability: Mutability::Shared, pointee }
                        if pointee.is_byte_pair() && view.buffer_slice_element() == Some(pointee))))
        }
        (CoreCallOp::SliceTakeWhile | CoreCallOp::SliceWindows | CoreCallOp::VecIntoIter, _)
            if mode == AliasingMode::NoAliasingV2 =>
        {
            tb_slice_iterator_signature(op, args, dst)
        }
        (CoreCallOp::SliceIter, [s]) => {
            fields == Some(std::slice::from_ref(s)) && element(s).is_some()
        }
        (CoreCallOp::SliceIntoIter, [it]) => it == dst && fields.is_some(),
        (CoreCallOp::SliceEnumerate, [it]) => match (it.slice_iterator_fields(), fields) {
            (Some([s]), Some([a, b])) => s == a && *b == u,
            // `ChunksExact` keeps its width, and the count replaces its marker.
            (Some([s, w, Ty::Unit]), Some([a, b, c])) => s == a && *w == u && *b == u && *c == u,
            _ => false,
        },
        (CoreCallOp::SliceZip, [it, rhs]) => {
            let Some(left) = it.slice_iterator_fields() else { return false };
            let Some((last, prefix)) = fields.and_then(|fs| fs.split_last()) else {
                return false;
            };
            matches!(left.len(), 1 | 2)
                && prefix == left
                && left.iter().all(|s| element(s).is_some())
                && element(last).is_some()
                && (rhs == last || rhs.slice_iterator_fields() == Some(std::slice::from_ref(last)))
        }
        (CoreCallOp::SliceChunksExact, [s, n]) if *n == u => {
            matches!(fields, Some([a, b, Ty::Unit]) if a == s && *b == u
                && matches!(a, Ty::Ref { mutability: Mutability::Shared, .. }))
        }
        (CoreCallOp::SliceNext, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
            let Ty::Option { elem } = dst else { return false };
            match pointee.slice_iterator_fields() {
                Some([s]) => element(s).as_ref() == Some(elem),
                Some([s, n, Ty::Unit]) => *n == u && s == &**elem,
                Some([s, w, n]) if *w == u && *n == u => {
                    let Ty::Tuple { fields: parts } = &**elem else { return false };
                    matches!(parts.as_slice(), [i, x] if *i == u && x == s)
                }
                Some([a, b, c]) => {
                    let Ty::Tuple { fields } = &**elem else { return false };
                    matches!(fields.as_slice(), [Ty::Tuple { fields: pair }, z]
                        if element(c).as_ref() == Some(z)
                        && matches!(pair.as_slice(), [x, y]
                            if element(a).as_ref() == Some(x) && element(b).as_ref() == Some(y)))
                }
                Some([a, b]) => {
                    let Ty::Tuple { fields: parts } = &**elem else { return false };
                    if *b == u {
                        matches!(parts.as_slice(), [i, x]
                            if *i == u && element(a).as_ref() == Some(x))
                    } else {
                        matches!(parts.as_slice(), [x, y]
                            if element(a).as_ref() == Some(x) && element(b).as_ref() == Some(y))
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Match the vector layouts and immediate bounds cited in `x86_call`.
fn x86_signature(op: &CoreCallOp, args: &[Ty], dst: &Ty) -> bool {
    if let CoreCallOp::X86 { op } = op {
        return op.admits(args, dst);
    }
    let Ty::Simd {
        elem: super::SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true }),
        lanes,
        align_log2,
    } = dst else {
        return false;
    };
    // `Trusted.MirSemantics.execX86V2` and `execX86M128V2`.
    match (*lanes, *align_log2, op) {
        (4, 5, _) | (8, 6, _) | (2, 4, CoreCallOp::X86SrliEpi64 { .. }) => {}
        _ => return false,
    }
    let signed = |width| Ty::Int(IntTy { width, signed: true });
    match op {
        CoreCallOp::X86MulEpu32 { ty } => ty == dst && matches!(args, [a, b] if a == ty && b == ty),
        CoreCallOp::X86Set1Epi32 { ty } => ty == dst && args == [signed(IntWidth::I32)],
        CoreCallOp::X86SetEpi64 { ty } => {
            ty == dst && args.len() == *lanes && args.iter().all(|a| *a == signed(IntWidth::I64))
        }
        CoreCallOp::X86SrliEpi64 { ty, imm }
        | CoreCallOp::X86SlliEpi64 { ty, imm }
        | CoreCallOp::X86ShuffleEpi32 { ty, imm } => {
            ty == dst && *imm < 256 && matches!(args, [a] if a == ty)
        }
        _ => false,
    }
}

/// The NEON vector type with these unsigned lanes. The storage types are
/// aligned to their size (`uint64x2_t` to 16 bytes, `uint32x2_t` to 8).
const fn neon_ty(width: IntWidth, lanes: usize, align_log2: u32) -> Ty {
    let elem = super::SimdElemTy::Int(IntTy { width, signed: false });
    Ty::Simd { elem, lanes, align_log2 }
}

/// The element type and length of the array that a modeled NEON load
/// (`Shared`) or store (`Mut`) of `vector` covers. Mirrors
/// `Trusted.MirSemantics.neonTransferV2`.
fn neon_transfer(mutability: Mutability, vector: &Ty) -> Option<(Ty, usize)> {
    let int = |width| Ty::Int(IntTy { width, signed: false });
    if *vector == neon_ty(IntWidth::I64, 2, 4) {
        Some((int(IntWidth::I64), 2))
    } else if mutability == Mutability::Shared && *vector == neon_ty(IntWidth::I8, 16, 4) {
        Some((int(IntWidth::I8), 16))
    } else {
        None
    }
}

/// Match the signatures and immediate bounds cited in `neon_call`.
fn neon_signature(op: &CoreCallOp, args: &[Ty], dst: &Ty) -> bool {
    let u8x16 = neon_ty(IntWidth::I8, 16, 4);
    let u64x2 = neon_ty(IntWidth::I64, 2, 4);
    let u32x2 = neon_ty(IntWidth::I32, 2, 3);
    let u32x4 = neon_ty(IntWidth::I32, 4, 4);
    let element_ptr = |m, arg: &Ty, vector: &Ty| {
        matches!(arg, Ty::RawPtr { mutability, pointee } if *mutability == m
            && neon_transfer(m, vector).is_some_and(|(elem, _)| **pointee == elem))
    };
    match op {
        CoreCallOp::NeonLd1 { ty } => {
            dst == ty && matches!(args, [p] if element_ptr(Mutability::Shared, p, ty))
        }
        CoreCallOp::NeonSt1 { ty } => {
            *dst == Ty::Unit
                && matches!(args, [p, v] if element_ptr(Mutability::Mut, p, ty) && v == ty)
        }
        CoreCallOp::NeonReinterpretU64U8 => *dst == u64x2 && args == [u8x16],
        CoreCallOp::NeonReinterpretU32U8 => *dst == u32x4 && args == [u8x16],
        CoreCallOp::NeonUzp1U32 | CoreCallOp::NeonUzp2U32 => {
            *dst == u32x4 && args == [u32x4.clone(), u32x4]
        }
        CoreCallOp::NeonGetLowU32 => *dst == u32x2 && args == [u32x4],
        CoreCallOp::NeonMovnU64 => *dst == u32x2 && args == [u64x2],
        CoreCallOp::NeonShrnU64 { imm } => {
            *dst == u32x2 && args == [u64x2] && (1..=32).contains(imm)
        }
        CoreCallOp::NeonShrU64 { imm } => {
            *dst == u64x2 && args == [u64x2] && (1..=64).contains(imm)
        }
        CoreCallOp::NeonShlU64 { imm } => *dst == u64x2 && args == [u64x2] && *imm <= 63,
        CoreCallOp::NeonExtU64 { imm } => {
            *dst == u64x2 && args == [u64x2.clone(), u64x2] && *imm <= 1
        }
        CoreCallOp::NeonMullU32 => *dst == u64x2 && args == [u32x2.clone(), u32x2],
        CoreCallOp::NeonMlalU32 => *dst == u64x2 && args == [u64x2, u32x2.clone(), u32x2],
        CoreCallOp::NeonMlalHighU32 => *dst == u64x2 && args == [u64x2, u32x4.clone(), u32x4],
        _ => false,
    }
}

/// Whether `block` is unreachable because `cfg!(target_feature = "neon")` was
/// true. `is_aarch64_feature_detected!("neon")` expands to
/// "$(cfg!(target_feature = $target_feature_lit) ||)*
///  $crate::detect::__is_feature_detected::$feature()"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/macros.rs#L9-L10
/// so the detector is behind the false edge of a switch on a literal true.
fn is_dead_detector(blocks: &[Block], block: &Block) -> bool {
    blocks
        .iter()
        .position(|bb| std::ptr::eq(bb, block))
        .is_some_and(|arm| super::serialize::dead_cfg_arm(blocks, arm, true))
}

/// Whether `mu` is the pointer-free lowering of `core::mem::MaybeUninit<inner>`
/// ([`super::UnionTy::is_maybe_uninit_of`], matching
/// `Trusted.MirSemantics.isMaybeUninitTyV2`).
fn is_maybe_uninit_ty(mu: &Ty, inner: &Ty) -> bool {
    matches!(mu, Ty::Union(uty) if uty.is_maybe_uninit_of(inner))
}

fn is_transparent_1_wrapper(wrapper: &Ty, inner: &Ty) -> bool {
    let Ty::Struct(sty) = wrapper else {
        return false;
    };
    let Some((inner_sz, inner_align)) = inner.v2_layout() else {
        return false;
    };
    sty.fields().len() == 1
        && sty.fields()[0] == *inner
        && sty.layout().field_offsets == [0]
        && sty.layout().size == inner_sz
        && sty.layout().align_log2 == inner_align
}

fn is_transparent_2_wrapper(wrapper: &Ty, inner: &Ty) -> bool {
    let Ty::Struct(sty) = wrapper else {
        return false;
    };
    let Some((inner_sz, inner_align)) = inner.v2_layout() else {
        return false;
    };
    sty.fields().len() == 1
        && is_transparent_1_wrapper(&sty.fields()[0], inner)
        && sty.layout().field_offsets == [0]
        && sty.layout().size == inner_sz
        && sty.layout().align_log2 == inner_align
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// Whether `as_chunks` and `as_chunks_mut` accept a slice of `elem`, matching
/// `Trusted.MirSemantics.sliceAsChunksElemV2`: sized ref-free data, or an array
/// of plain data that occupies at least one byte and has no interior
/// mutability, such as `[u8; 64]`.
fn slice_as_chunks_elem_admitted(elem: &Ty) -> bool {
    elem.is_sized_no_ref()
        || matches!(elem, Ty::Array { .. })
            && elem.is_supported_v2_data()
            && elem.v2_layout().is_some_and(|(size, _)| size > 0)
            && !elem.contains_unsafe_cell_or_atomic()
}

/// Whether `ty` has a Profile v2 layout of at most the target's `isize::MAX`
/// bytes.
fn fits_isize(ty: &Ty) -> bool {
    ty.v2_layout().is_some_and(|(sz, _)| sz as u64 <= TargetLayout::current().isize_max())
}

/// Whether `dst` is the destination type of the slice-to-array op `op`
/// (`SliceFirstChunk`, `SliceLastChunk`, `SliceAsChunks`, `SliceAsChunksMut`,
/// `ArrayRefTryFromSlice`, or `ArrayTryFromSlice`) with chunk type
/// `[elem; len]`, matching the destination shapes that
/// `Trusted.MirSemantics.execSliceChunkCall` and
/// `Trusted.MirSemantics.execSliceToArrayCall` accept. The chunk type must have
/// a Profile v2 pointee layout of at most `isize::MAX` bytes, the bound that
/// `Trusted.MirSemantics.sliceChunkPrecheckV2` checks.
fn slice_to_array_dst_admitted(op: &CoreCallOp, elem: &Ty, len: usize, dst: &Ty) -> bool {
    let chunk = Ty::Array { elem: Box::new(elem.clone()), len };
    if !chunk.is_supported_v2_pointee() || !fits_isize(&chunk) {
        return false;
    }
    let ref_to = |mutability, pointee| Ty::Ref { mutability, pointee: Box::new(pointee) };
    let shared = |pointee| ref_to(Mutability::Shared, pointee);
    match op {
        CoreCallOp::SliceFirstChunk { .. } | CoreCallOp::SliceLastChunk { .. } => {
            *dst == Ty::Option { elem: Box::new(shared(chunk)) }
        }
        CoreCallOp::SliceAsChunks { .. } | CoreCallOp::SliceAsChunksMut { .. } => {
            let mutability = if matches!(op, CoreCallOp::SliceAsChunksMut { .. }) {
                Mutability::Mut
            } else {
                Mutability::Shared
            };
            let slice_of = |elem| ref_to(mutability, Ty::Slice { elem: Box::new(elem) });
            *dst == Ty::Tuple { fields: vec![slice_of(chunk), slice_of(elem.clone())] }
        }
        CoreCallOp::ArrayRefTryFromSlice { .. } => dst
            .adt_result_payloads()
            .is_some_and(|(ok, err)| *ok == shared(chunk.clone()) && err.is_try_from_slice_error()),
        // The by-value copy needs a plain-data chunk
        // (`Trusted.MirSemantics.execSliceToArrayCall`); an array is never
        // `is_sized_no_ref`, so `is_supported_v2_pointee` above already
        // admitted only plain-data chunks.
        CoreCallOp::ArrayTryFromSlice { .. } => dst
            .adt_result_payloads()
            .is_some_and(|(ok, err)| *ok == chunk && err.is_try_from_slice_error()),
        _ => false,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
    #[serde(default, skip_serializing_if = "is_false")]
    pub cleanup: bool,
}

impl Block {
    pub(super) fn ast_nodes(&self) -> usize {
        1 + self.statements.iter().map(Statement::ast_nodes).sum::<usize>()
            + self.terminator.ast_nodes()
    }
}

/// Whether a move out of the place `projection` of a local takes a field of the
/// local itself (`Trusted.MirSemantics.moveLocalPlaceV2`): the projection has
/// only fields and variants. The first may be a variant in the sequential
/// model.
fn moves_out_of_local(projection: &[PlaceElem]) -> bool {
    let from_first = match projection.first() {
        Some(PlaceElem::Field { .. }) => true,
        Some(PlaceElem::Downcast { .. }) => AliasingMode::current() == AliasingMode::NoAliasingV2,
        _ => false,
    };
    let is_field =
        |e: &PlaceElem| matches!(e, PlaceElem::Field { .. } | PlaceElem::Downcast { .. });
    from_first && projection.iter().all(is_field)
}

/// Whether the place `projection` of an enum of type `ty` is the only field of
/// a variant, such as `(x as Some).0` (`allowDowncastMove` in
/// `Trusted.MirSemantics.readPlaceV2`).
fn is_only_variant_field(ty: &Ty, projection: &[PlaceElem]) -> bool {
    let [PlaceElem::Downcast { variant_idx }, PlaceElem::Field { index: 0, .. }] = projection
    else {
        return false;
    };
    let adt = match ty {
        Ty::Option { .. } => return *variant_idx == 1,
        Ty::RecAdt { defn, .. } => &**defn,
        _ => ty,
    };
    matches!(adt, Ty::AdtEnum(aty)
        if aty.variant(*variant_idx).is_some_and(|v| v.fields().len() == 1))
}

pub(super) fn place_mentions_local_v2(place: &Place, lid: u32) -> bool {
    place.local == lid
        || place.projection.iter().any(|elem| match elem {
            PlaceElem::Index { local } => *local == lid,
            PlaceElem::Deref
            | PlaceElem::Field { .. }
            | PlaceElem::ConstantIndex { .. }
            | PlaceElem::Subslice { .. }
            | PlaceElem::Downcast { .. } => false,
        })
}

pub(super) fn operand_mentions_local_v2(op: &Operand, lid: u32) -> bool {
    match op {
        Operand::Copy { local } | Operand::Move { local } => *local == lid,
        Operand::CopyPlace { place } | Operand::MovePlace { place } => {
            place_mentions_local_v2(place, lid)
        }
        Operand::Constant { .. } => false,
    }
}

pub(super) fn rvalue_mentions_local_v2(rv: &Rvalue, lid: u32) -> bool {
    match rv {
        Rvalue::Use { operand, .. }
        | Rvalue::UseRetag { operand }
        | Rvalue::Unary { operand, .. }
        | Rvalue::Cast { operand, .. }
        | Rvalue::Repeat { operand, .. }
        | Rvalue::AggregateRangeTo { end: operand, .. }
        | Rvalue::AggregateRangeFrom { start: operand, .. } => {
            operand_mentions_local_v2(operand, lid)
        }
        Rvalue::Binary { left, right, .. }
        | Rvalue::AggregateRange { start: left, end: right, .. } => {
            operand_mentions_local_v2(left, lid) || operand_mentions_local_v2(right, lid)
        }
        Rvalue::AggregateOption { payload, .. } => {
            payload.as_deref().is_some_and(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateOrdering { .. } => false,
        Rvalue::Discriminant { place }
        | Rvalue::Ref { place, .. }
        | Rvalue::AddressOf { place, .. }
        | Rvalue::FakeAddressOf { place } => place_mentions_local_v2(place, lid),
        Rvalue::AggregateTuple { fields: ops }
        | Rvalue::AggregateArray { elems: ops, .. }
        | Rvalue::AggregateStruct { fields: ops, .. }
        | Rvalue::AggregateAdtEnum { fields: ops, .. } => {
            ops.iter().any(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateUnion { val, .. } => operand_mentions_local_v2(val, lid),
        Rvalue::AggregateRawPtr { data_ptr, meta, .. } => {
            operand_mentions_local_v2(data_ptr, lid) || operand_mentions_local_v2(meta, lid)
        }
        Rvalue::ReifyFnPtr { operand, .. } => operand_mentions_local_v2(operand, lid),
    }
}

pub(super) fn terminator_mentions_local_v2(term: &Terminator, lid: u32) -> bool {
    match term {
        Terminator::Goto { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => false,
        Terminator::SwitchInt { operand, .. } => operand_mentions_local_v2(operand, lid),
        Terminator::Assert { cond, .. } => operand_mentions_local_v2(cond, lid),
        Terminator::CoreCall { args, dst, .. } | Terminator::OsSync { args, dst, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || place_mentions_local_v2(dst, lid)
        }
        Terminator::Call { args, dst, .. }
        | Terminator::SysrootCall { args, dst, .. }
        | Terminator::CallNe { args, dst, .. }
        | Terminator::CallVia { args, dst, .. }
        | Terminator::VtableCall { args, dst, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid)) || *dst == lid
        }
        Terminator::CallIndirect { func, args, dst, .. } => {
            operand_mentions_local_v2(func, lid)
                || args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || *dst == lid
        }
        Terminator::Drop { place, .. } => place_mentions_local_v2(place, lid),
    }
}

pub(super) fn fake_address_of_types_match_v2(local_tys: &[Ty], dst_id: u32, src: &Place) -> bool {
    if src.local == dst_id || src.projection.as_slice() != [PlaceElem::Deref] {
        return false;
    }
    let (Some(base_ty), Some(dst_ty)) =
        (local_tys.get(src.local as usize), local_tys.get(dst_id as usize))
    else {
        return false;
    };
    let (Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) = base_ty else {
        return false;
    };
    !matches!(&**pointee, Ty::OverflowPair(_))
        && *dst_ty == Ty::RawPtr { mutability: Mutability::Shared, pointee: pointee.clone() }
}

/// Mirror `Trusted.MirSemantics.isFakePtrMetadataLocalV2`: `lid > arg_count`,
/// `local_tys[lid]` is a top-level `*const` raw pointer, at least one
/// unprojected `FakeAddressOf` writes to `lid`, and every statement/terminator
/// in `blocks` uses `lid` strictly as an unprojected `FakeAddressOf (*base)`
/// destination (`base != lid`) or an unprojected `UnOp::PtrMetadata` operand.
pub(super) fn is_fake_ptr_metadata_local_v2(
    arg_count: usize,
    local_tys: &[Ty],
    blocks: &[Block],
    lid: usize,
) -> bool {
    if lid <= arg_count {
        return false;
    }
    let Ok(lid_u32) = u32::try_from(lid) else {
        return false;
    };
    if !matches!(local_tys.get(lid), Some(Ty::RawPtr { mutability: Mutability::Shared, .. })) {
        return false;
    }
    let mut saw_fake_assign = false;
    for bb in blocks {
        for stmt in &bb.statements {
            match stmt {
                Statement::Assign { local, value } => {
                    if *local == lid_u32 {
                        let Rvalue::FakeAddressOf { place } = value else {
                            return false;
                        };
                        if !fake_address_of_types_match_v2(local_tys, lid_u32, place) {
                            return false;
                        }
                        saw_fake_assign = true;
                    } else if rvalue_mentions_local_v2(value, lid_u32) {
                        let ok = match value {
                            Rvalue::Unary { op: UnOp::PtrMetadata, operand } => match operand {
                                Operand::Copy { local } | Operand::Move { local } => {
                                    *local == lid_u32
                                }
                                Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                                    place.local == lid_u32 && place.projection.is_empty()
                                }
                                Operand::Constant { .. } => false,
                            },
                            _ => false,
                        };
                        if !ok {
                            return false;
                        }
                    }
                }
                Statement::AssignPlace { place, value } => {
                    if place_mentions_local_v2(place, lid_u32) {
                        return false;
                    }
                    if rvalue_mentions_local_v2(value, lid_u32) {
                        let ok = match value {
                            Rvalue::Unary { op: UnOp::PtrMetadata, operand } => match operand {
                                Operand::Copy { local } | Operand::Move { local } => {
                                    *local == lid_u32
                                }
                                Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                                    place.local == lid_u32 && place.projection.is_empty()
                                }
                                Operand::Constant { .. } => false,
                            },
                            _ => false,
                        };
                        if !ok {
                            return false;
                        }
                    }
                }
                Statement::StorageLive { .. } | Statement::StorageDead { .. } | Statement::Nop => {}
                // Intentionally stricter (fail-closed) than Lean/eval, which
                // lower `PlaceMention` to `.nop` (`lean.rs`): rustc does not
                // emit `PlaceMention` on synthetic `FakeForPtrMetadata` temps.
                Statement::PlaceMention { local } => {
                    if *local == lid_u32 {
                        return false;
                    }
                }
                // A projected `PlaceMention` evaluates its place, as in Lean's
                // `stmtRespectsFakePtrMetadataLocalV2`.
                Statement::PlaceMentionPlace { place } => {
                    if place_mentions_local_v2(place, lid_u32) {
                        return false;
                    }
                }
                Statement::IntrinsicAssume { cond } => {
                    if operand_mentions_local_v2(cond, lid_u32) {
                        return false;
                    }
                }
                Statement::IntrinsicCopyNonoverlapping {
                    src, dst, count, ..
                } => {
                    if operand_mentions_local_v2(src, lid_u32)
                        || operand_mentions_local_v2(dst, lid_u32)
                        || operand_mentions_local_v2(count, lid_u32)
                    {
                        return false;
                    }
                }
                Statement::SetDiscriminant { place, .. } => {
                    if place_mentions_local_v2(place, lid_u32) {
                        return false;
                    }
                }
            }
        }
        if terminator_mentions_local_v2(&bb.terminator, lid_u32) {
            return false;
        }
    }
    saw_fake_assign
}

pub(super) fn collect_fake_ptr_metadata_locals_v2(
    arg_count: usize,
    local_tys: &[Ty],
    blocks: &[Block],
) -> BTreeSet<usize> {
    (0..local_tys.len())
        .filter(|&idx| is_fake_ptr_metadata_local_v2(arg_count, local_tys, blocks, idx))
        .collect()
}

/// The type capture gives local `_idx` of a body with `arg_count` arguments,
/// whose `rustc` type translates to `translated`. A dead local, one that is
/// neither the return place nor an argument and that no statement,
/// terminator, or debuginfo entry mentions (not even a storage marker or a
/// `PlaceMention`), is never read, written, borrowed, allocated, or dropped,
/// so its type is unobservable. Such a local whose type is outside the
/// Profile v2 local fragment, or does not translate, gets `()` instead of
/// failing the body; `rustc` leaves such locals behind when it removes the
/// fake borrows of a match guard. So does one whose type leads to a place with
/// references ([`Ty::needs_ref_holder_v2`]), which only the default profile
/// admits: a body is the same in every mode if it only has such a type here.
/// So does what is left of a bounds check in dead code, a pointer that has no
/// use without the check ([`Ty::has_handle_slice_ptr_v2`]).
/// Every other local keeps its translation, so this depends only on the body.
///
/// What is left of a fake borrow still counts as a reference for the check that
/// a body has none next to a raw pointer. A type that leads to a place with
/// references is no loss to that check: the local through which the `match`
/// gets to the place has or leads to those references, too.
pub(crate) fn dead_local_ty(
    idx: usize,
    arg_count: usize,
    mentioned: bool,
    translated: Result<Ty, String>,
) -> Result<Ty, String> {
    if idx <= arg_count || mentioned {
        return translated;
    }
    match translated {
        Ok(t) if t.has_handle_slice_ptr_v2() => Ok(Ty::Unit),
        Ok(t) if t.is_sized() && t.is_supported_v2_local() && !t.needs_ref_holder_v2() => Ok(t),
        _ => Ok(Ty::Unit),
    }
}

/// Validates that every local in a MIR body is `Sized` and belongs to the
/// Profile v2 local type fragment
/// (`isSupportedV2LocalTy` or a direct byte-view borrow in the sequential
/// model), prior to aliasing-mix checks
/// (which run after single-purpose `BoxAsRef` deref-temporary promotion in
/// `extract`).
pub(crate) fn validate_local_ty_fragment(
    local_tys: &[Ty],
    mode: AliasingMode,
) -> Result<(), String> {
    // Match byteViewLocalsV2. A range-slice length temporary belongs
    // to the borrowed page path. The complete body must also show that
    // its only use is PtrMetadata.
    let has_byte_view = local_tys.iter().skip(1).any(Ty::is_byte_view_ref_v2);
    for (idx, lty) in local_tys.iter().enumerate() {
        if !lty.is_sized() {
            return Err(format!("unsized local _{idx} of type {lty:?} is unsupported"));
        }
        if !(lty.is_supported_v2_local()
            || (mode == AliasingMode::NoAliasingV2
                && (lty.is_fresh_buffer()
                    || lty.is_service_buffer()
                    || lty.is_service_buffer_ref()
                    || lty.is_pair_local()
                    || lty.is_txn_local()
                    || lty.is_entry_closure()
                    || lty.is_branch_env()
                    || lty.branch_mapper().is_some()
                    || lty.is_branch_callback()
                    || lty.is_split_tuple()
                    || lty.is_split_result()
                    || lty.is_split_loan()
                    || (lty.is_range_metadata() && has_byte_view)
                    || matches!(lty, Ty::Vec { elem } if elem.is_borrowing_vec_element())
                    || lty.is_lease_mapper()
                    || lty.is_index_local_v2()
                    || lty.is_owning_cow_iter()
                    || lty.is_byte_view_ref_v2()
                    || lty.is_prefix_pair_ref()
                    || lty.is_triple_byte_ref())))
        {
            return Err(format!(
                "local _{idx} of type {lty:?} is outside the Profile v2 type fragment"
            ));
        }
    }
    Ok(())
}

/// A shared record may hold a page and ranges. The page contains one
/// authenticated byte Arc, first in declaration order. All its siblings
/// are plain values. The private Arc slot is the only raw pointer and
/// the return place is the only heap handle. This type check alone is
/// provisional. See byte_arc_copy for the complete control-flow check.
fn byte_arc_copy_types(tys: &[Ty]) -> bool {
    let [out, input, a, b, c, d, recv, range, borrow] = tys else { return false };
    let Ty::Ref { mutability: Mutability::Shared, pointee } = input else { return false };
    let Ty::Struct(owner) = &**pointee else { return false };
    let Some(page @ Ty::Struct(s)) = owner.fields().first() else { return false };
    out.is_byte_vec()
        && page.byte_arc_record_offset().is_some()
        && s.fields().first().is_some_and(Ty::is_byte_arc)
        && owner.fields()[1..].iter().all(|t| matches!(t, Ty::Unit) || t.is_half_open_usize_range())
        && matches!(recv, Ty::Ref { mutability: Mutability::Shared, pointee }
            if &**pointee == page)
        && [a, b, c, d].iter().all(|t| t.is_shared_bytes())
        && range.is_half_open_usize_range()
        && matches!(borrow, Ty::Ref { mutability: Mutability::Shared, pointee }
            if &**pointee == range)
}

/// Before the copy, the only statements are shared borrows and storage
/// markers. None can observe the return slot or use an index local.
/// The sole heap operation writes a fresh Vec directly into the return
/// slot. Nothing can observe, move or drop it before return. The call
/// graph check also requires the entry to have no callers and rejects
/// any external, raw or writable peer in the direct callee's subtree.
pub(super) fn byte_arc_copy(tys: &[Ty], arg_count: usize, blocks: &[Block]) -> bool {
    let [read, range, view, copy, done] = blocks else { return false };
    if arg_count != 1 || !byte_arc_copy_types(tys) || blocks.iter().any(|b| b.cleanup) {
        return false;
    }
    let setup = |stmt: &Statement| match stmt {
        Statement::StorageLive { local } | Statement::StorageDead { local } => *local > 1,
        Statement::Assign {
            local,
            value: Rvalue::Ref { mutability: Mutability::Shared, place },
        } => *local > 1 && place.local > 0 && matches!(place.projection.as_slice(),
            [PlaceElem::Deref] | [PlaceElem::Deref, PlaceElem::Field { .. }]),
        _ => false,
    };
    [read, range, view, copy].iter().all(|b| b.statements.iter().all(setup))
        && done.statements.iter().all(|s| matches!(s, Statement::StorageDead { local } if *local > 1))
        && matches!(&read.terminator, Terminator::Call {
            args, dst: 5, target: Some(1), unwind: UnwindAction::Unreachable, ..
        } if matches!(args.as_slice(), [Operand::Move { local: 6 }]))
        && matches!(&range.terminator, Terminator::CoreCall {
            op: CoreCallOp::RangeClone, args, dst, target: Some(2), unwind: UnwindAction::Unreachable,
        } if dst.local == 7 && dst.projection.is_empty()
            && matches!(args.as_slice(), [Operand::Move { local: 8 }]))
        && matches!(&view.terminator, Terminator::CoreCall {
            op: CoreCallOp::SliceIndexRange { mutability: Mutability::Shared, elem },
            args, dst, target: Some(3), unwind: UnwindAction::Unreachable,
        } if elem.is_byte() && dst.local == 3 && dst.projection.is_empty()
            && matches!(args.as_slice(), [Operand::Move { local: 4 }, Operand::Move { local: 7 }]))
        && matches!(&copy.terminator, Terminator::CoreCall {
            op: CoreCallOp::SliceToVecBytes, args, dst, target: Some(4), unwind: UnwindAction::Unreachable,
        } if dst.local == 0 && dst.projection.is_empty()
            && matches!(args.as_slice(), [Operand::Move { local: 2 }]))
        && matches!(done.terminator, Terminator::Ret)
}

/// A shared receiver with a byte Arc and a plain field can clone the
/// Arc, copy the sibling and return the new wrapper. This is the one
/// context admitting a bare handle temporary. Check the complete
/// control flow, the source, and the single consuming move. In
/// particular there is no call, drop or observation between the clone
/// and its move into the return slot. All types and projection indices
/// have already passed Body::check_operations.
fn byte_arc_wrapper_clone(tys: &[Ty], arg_count: usize, blocks: &[Block]) -> bool {
    let [ret, input, handle, borrow, data] = tys else { return false };
    let [call, finish] = blocks else { return false };
    let shared = |t: &Ty, target: &Ty| {
        matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee } if &**pointee == target)
    };
    if arg_count != 1 || !shared(input, ret) || !shared(borrow, handle)
        || !handle.is_byte_arc() || !tb_option_data(data)
        || !matches!(ret, Ty::Struct(s) if matches!(s.fields(), [h, d] if h == handle && d == data))
        || call.cleanup || finish.cleanup || !matches!(finish.terminator, Terminator::Ret)
    {
        return false;
    }
    let field = |place: &Place, idx: usize| {
        place.local == 1 && matches!(place.projection.as_slice(),
            [PlaceElem::Deref, PlaceElem::Field { index, .. }] if *index == idx)
    };
    matches!(call.statements.as_slice(), [
        Statement::StorageLive { local: 2 },
        Statement::StorageLive { local: 3 },
        Statement::Assign {
            local: 3,
            value: Rvalue::Ref { mutability: Mutability::Shared, place },
        },
    ] if field(place, 0))
        && matches!(&call.terminator,
            Terminator::CoreCall {
                op: CoreCallOp::ArcCloneBytes, args, dst, target: Some(1),
                unwind: UnwindAction::Unreachable,
            } if matches!(args.as_slice(), [Operand::Move { local: 3 }])
                && dst.local == 2 && dst.projection.is_empty())
        && matches!(finish.statements.as_slice(), [
            Statement::StorageDead { local: 3 },
            Statement::StorageLive { local: 4 },
            Statement::Assign {
                local: 4, value: Rvalue::Use { operand: Operand::CopyPlace { place }, .. },
            },
            Statement::Assign { local: 0, value: Rvalue::AggregateStruct { fields, .. } },
            Statement::StorageDead { local: 4 },
            Statement::StorageDead { local: 2 },
        ] if field(place, 1) &&
            matches!(fields.as_slice(), [Operand::Move { local: 2 }, Operand::Move { local: 4 }]))
}

/// A move transfers one existing Arc without calling clone or drop.
/// The latter operations would access the counters. See
/// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
/// library/alloc/src/sync.rs:81-87 ("increasing a reference count").
/// Keep the handle inside a record from a single argument through to
/// the return slot. Only whole-record moves may carry it, including a
/// field move out of a larger record. Plain sibling fields remain usable.
/// Body::check_operations has already authenticated the destination,
/// each field projection and each operand's type against its use.
fn check_byte_arc_moves(tys: &[Ty], arg_count: usize, blocks: &[Block]) -> bool {
    let plain = |t: &Ty| matches!(t, Ty::Unit) || tb_option_data(t);
    if !tys[0].byte_arc_transfer()
        || !tys.iter().all(|t| t.byte_arc_transfer() || plain(t))
    {
        return false;
    }
    let mut inputs = (1..=arg_count).filter(|&idx| tys[idx].byte_arc_transfer());
    let Some(mut owner) = inputs.next() else { return false };
    let [Block { statements, terminator: Terminator::Ret, cleanup: false }] = blocks else {
        return false;
    };
    if inputs.next().is_some() {
        return false;
    }
    for statement in statements {
        let (dst, ops) = match statement {
            Statement::Nop => continue,
            Statement::StorageLive { local } | Statement::StorageDead { local }
                if *local as usize != owner => continue,
            Statement::Assign { local, value } => {
                let ops = match value {
                    Rvalue::Use { operand, .. } => std::slice::from_ref(operand),
                    Rvalue::AggregateStruct { fields, .. } => fields.as_slice(),
                    // Some moves the whole record. A fresh None would
                    // discard the live input, as would a new empty record.
                    Rvalue::AggregateAdtEnum { ty, variant_idx: 1, fields }
                        if ty.byte_arc_transfer() && fields.len() == 1 => fields.as_slice(),
                    Rvalue::AggregateTuple { fields } if fields.is_empty() => &[],
                    _ => return false,
                };
                (*local as usize, ops)
            }
            _ => return false,
        };
        let mut moved = false;
        for op in ops {
            let (src, ty) = match op {
                Operand::Constant { ty, .. } if plain(ty) => continue,
                Operand::Copy { local } | Operand::Move { local } => {
                    (*local as usize, &tys[*local as usize])
                }
                Operand::CopyPlace { place } | Operand::MovePlace { place }
                    if place.projection.iter().all(|p| matches!(p, PlaceElem::Field { .. })) =>
                {
                    let Some(PlaceElem::Field { ty, .. }) = place.projection.last() else {
                        return false;
                    };
                    (place.local as usize, ty)
                }
                _ => return false,
            };
            if plain(ty) {
                continue;
            }
            if moved || src != owner || !ty.byte_arc_transfer()
                || !matches!(op, Operand::Move { .. } | Operand::MovePlace { .. })
            {
                return false;
            }
            moved = true;
        }
        if moved != tys[dst].byte_arc_transfer() {
            return false;
        }
        if moved {
            owner = dst;
        }
    }
    owner == 0
}

/// A root-only predicate over two shared byte bounds and a borrowed page.
/// The Arc slot stays behind a shared reference. A separate body check
/// excludes raw operations, casts and writes through places. The call graph
/// check still visits all reachable callees, including possible callers.
pub(super) fn byte_arc_bound_types(tys: &[Ty]) -> bool {
    let [Ty::Bool, Ty::Ref { mutability: Mutability::Shared, pointee: recv }, entry,
        Ty::Enum(_), rest @ ..] = tys
    else {
        return false;
    };
    let Ty::Ref { mutability: Mutability::Shared, pointee: record } = entry else {
        return false;
    };
    let (Ty::Struct(owner), Ty::Struct(data)) = (&**recv, &**record) else {
        return false;
    };
    let [Ty::Struct(page), parts @ ..] = data.fields() else { return false };
    let [arc, siblings @ ..] = page.fields() else { return false };
    let inert = |t: &Ty| {
        !t.has_raw_ptr_tb() && !t.has_heap_handle_tb()
            && !t.has_ref_v2() && !t.has_interior_mutability_tb()
    };
    arc.is_byte_arc()
        && owner.is_bound_view()
        && siblings.iter().all(inert)
        && parts.iter().all(|t| matches!(t, Ty::Unit)
            || matches!(t, Ty::Range { elem }
                if matches!(&**elem, Ty::Int(IntTy { width: IntWidth::Isize, signed: false }))))
        && owner.fields().iter().filter(|f| f.is_byte_bound()).count() == 2
        && owner.fields().iter().all(|t| inert(t) || t.is_byte_bound())
        && rest.iter().all(|t| match t {
            Ty::Bool | Ty::Int(_) | Ty::Ordering | Ty::Unit => true,
            Ty::Ref { mutability: Mutability::Shared, pointee } => {
                t == entry || pointee.is_byte_bound() || t.is_borrowed_key()
            }
            _ => t.bound_payload().is_some_and(Ty::is_borrowed_key),
        })
}

fn byte_arc_bound_blocks(blocks: &[Block]) -> bool {
    blocks.iter().all(|bb| {
        !bb.cleanup
            && bb.statements.iter().all(|s| matches!(s,
                Statement::StorageLive { .. } | Statement::StorageDead { .. }
                | Statement::Nop | Statement::PlaceMention { .. } | Statement::PlaceMentionPlace { .. }
                | Statement::Assign {
                    value: Rvalue::Ref { mutability: Mutability::Shared, .. }
                        | Rvalue::Use { .. } | Rvalue::UseRetag { .. }
                        | Rvalue::Discriminant { .. },
                    ..
                }
            ))
            && match &bb.terminator {
                Terminator::Call { .. } | Terminator::Goto { .. } | Terminator::SwitchInt { .. }
                | Terminator::Ret | Terminator::Unreachable => true,
                Terminator::CoreCall {
                    op: CoreCallOp::BoundAsRef | CoreCallOp::BoundMapBytes
                        | CoreCallOp::OrderingTest { .. },
                    dst, ..
                } => dst.projection.is_empty(),
                _ => false,
            }
    })
}

/// A construction-only view is safe only when no inactive payload
/// ever has a value. Match the complete linear path. The only call
/// computes the length of the unrelated range. No drop, projection,
/// borrow, replacement, or other use of the payload is possible.
///
/// Use rustc's own offsets for the selected variant, including any space
/// reserved for the others. "To access all fields of this layout, both
/// `fields` and the fields of the active variant must be taken into account."
/// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
/// compiler/rustc_abi/src/lib.rs:1661-1668,2106-2113.
pub(super) fn byte_arc_constructor(tys: &[Ty], arg_count: usize, blocks: &[Block]) -> bool {
    let [out, page, range, choice, moved, _, _, _, _, Ty::Unit] = tys else { return false };
    if arg_count != 2 || !out.byte_arc_guard() || !page.byte_arc_move_record()
        || !range.is_half_open_usize_range() || !choice.byte_arc_choice() || page != moved
    {
        return false;
    }
    let [call, finish] = blocks else { return false };
    if call.cleanup || finish.cleanup {
        return false;
    }
    matches!(call.statements.as_slice(), [
        Statement::StorageLive { local: 3 },
        Statement::StorageLive { local: 4 },
        Statement::Assign {
            local: 4,
            value: Rvalue::Use { operand: Operand::Move { local: 1 }, .. },
        },
        Statement::Assign {
            local: 3, value: Rvalue::AggregateAdtEnum { variant_idx: 0, fields, .. },
        },
        Statement::StorageDead { local: 4 },
        Statement::StorageLive { local: 5 },
        Statement::Assign {
            local: 5, value: Rvalue::Use { operand: Operand::CopyPlace { place: start }, .. },
        },
        Statement::StorageLive { local: 6 },
        Statement::StorageLive { local: 7 },
        Statement::Assign {
            local: 7, value: Rvalue::Ref { mutability: Mutability::Shared, place: borrow },
        },
    ] if matches!(fields.as_slice(), [Operand::Move { local: 4 }])
        && start.local == 2
        && matches!(start.projection.as_slice(), [PlaceElem::Field { index: 0, .. }])
        && borrow.local == 2 && borrow.projection.is_empty())
        && matches!(&call.terminator, Terminator::CoreCall {
            op: CoreCallOp::RangeLen, args, dst, target: Some(1),
            unwind: UnwindAction::Unreachable,
        } if matches!(args.as_slice(), [Operand::Move { local: 7 }])
            && dst.local == 6 && dst.projection.is_empty())
        && matches!(finish.statements.as_slice(), [
            Statement::StorageDead { local: 7 },
            Statement::StorageLive { local: 8 },
            Statement::Assign {
                local: 8, value: Rvalue::AggregateAdtEnum { variant_idx: 0, fields: empty, .. },
            },
            Statement::StorageLive { local: 9 },
            Statement::Assign { local: 9, value: Rvalue::AggregateTuple { fields: unit } },
            Statement::Assign { local: 0, value: Rvalue::AggregateStruct { fields, .. } },
            Statement::StorageDead { local: 9 },
            Statement::StorageDead { local: 8 },
            Statement::StorageDead { local: 6 },
            Statement::StorageDead { local: 5 },
            Statement::StorageDead { local: 3 },
        ] if empty.is_empty() && unit.is_empty() && matches!(fields.as_slice(), [
            Operand::Move { local: 3 }, Operand::Move { local: 5 }, Operand::Move { local: 6 },
            Operand::Move { local: 8 }, Operand::Move { local: 9 },
        ]))
        && matches!(finish.terminator, Terminator::Ret)
}

pub(crate) fn validate_local_tb_fragment(local_tys: &[Ty]) -> Result<(), String> {
    for (idx, lty) in local_tys.iter().enumerate() {
        if !lty.is_sized() {
            return Err(format!("unsized local _{idx} of type {lty:?} is unsupported"));
        }
        // Bare temporaries are provisional until byte_arc_wrapper_clone.
        if !lty.byte_arc_storage_ok(false) && !lty.byte_arc_transfer()
            && !lty.is_byte_arc() && !lty.byte_arc_choice() && !lty.byte_arc_guard()
        {
            return Err(format!("local _{idx}: Arc<[u8]> requires a shared reference"));
        }
        if lty.packs_pointer_tb() {
            return Err(format!(
                "local _{idx} of type {lty:?} reaches a pointer in a packed struct, which Profile \
                 v3 Tree Borrows refuses because an access to it can split another pointer"
            ));
        }
        if !lty.is_supported_tb_local() {
            return Err(format!(
                "local _{idx} of type {lty:?} is outside the Profile v3 Tree Borrows type fragment"
            ));
        }
    }
    Ok(())
}

/// Mirror `Trusted.MirSemantics.bodyMixesHeapHandleAndRawPtrTb`. A stored
/// pair reaches borrowed slices without owning a buffer. Check it here
/// independently of the separate admission check for each pointer.
///
/// A `Vec` of plain data may be next to a raw pointer. But nothing checks at
/// the end of a run what a raw pointer did to the memory of a byte `Arc`, so
/// next to one the rule covers every handle.
pub(super) fn mixes_heap_handle_and_raw_ptr_tb(
    local_tys: &[Ty],
    fake_meta_locals: &BTreeSet<usize>,
) -> bool {
    let has_non_fake_raw_ptr = local_tys.iter().enumerate().any(|(idx, ty)| {
        ty.has_raw_ptr_tb() && !ty.is_txn_local() && !fake_meta_locals.contains(&idx)
    });
    (local_tys.iter().any(Ty::has_heap_handle_tb)
        || local_tys.iter().any(Ty::has_handle_slice_ptr_v2))
        && has_non_fake_raw_ptr
        && (local_tys.iter().any(|ty| ty.has_box_tb() || ty.has_byte_arc())
            || local_tys
                .iter()
                .enumerate()
                .any(|(idx, ty)| ty.has_handle_slice_ptr_v2() && !fake_meta_locals.contains(&idx)))
        && !byte_arc_copy_types(local_tys)
        && !byte_arc_bound_types(local_tys)
}

/// Validates that every local in a MIR body belongs to the Profile v2 local
/// type fragment and does not mix reference and raw-pointer locals
/// (`Trusted.MirSemantics.bodyMixesRefsAndRawPtrsV2`), exempting
/// `fake_meta_locals` from the mixing check.
pub(crate) fn validate_local_tys_for_mode(
    local_tys: &[Ty],
    fake_meta_locals: &BTreeSet<usize>,
    mode: AliasingMode,
) -> Result<(), String> {
    let _scope = mode.enter();
    // `Trusted.MirSemantics.tyHasHandleSlicePtrV2`: `rustc` reads the length of
    // a slice of handles through such a pointer. Only that use is modeled.
    // Concurrent bodies do not admit the pointer at all.
    for (idx, ty) in local_tys.iter().enumerate() {
        if ty.has_handle_slice_ptr_v2()
            && (mode == AliasingMode::ConcurrentV2 || !fake_meta_locals.contains(&idx))
        {
            let reason = if ty.has_heap_handle_tb() {
                "a raw pointer to data that owns heap buffers, is unsupported except in \
                 the bounds checks that rustc inserts"
            } else {
                "a raw pointer to data with borrowed handles, is unsupported"
            };
            return Err(format!("local _{idx} of type {ty:?}, {reason}"));
        }
    }
    match mode {
        AliasingMode::NoAliasingV2 => {
            validate_local_tys_with_exemptions(local_tys, fake_meta_locals)
        }
        AliasingMode::ConcurrentV2 => validate_local_ty_fragment(local_tys, mode),
        AliasingMode::TreeBorrowsV3 => {
            validate_local_tb_fragment(local_tys)?;
            if mixes_heap_handle_and_raw_ptr_tb(local_tys, fake_meta_locals) {
                let mut has_box = false;
                let mut look = |ty: &Ty| has_box |= matches!(ty, Ty::Box { .. });
                local_tys.iter().for_each(|ty| ty.for_each_nested(&mut look));
                let reason = if has_box {
                    "body mixes Box and raw-pointer locals, which Profile v3 Tree Borrows \
                     refuses because a raw pointer could reach the Box"
                } else {
                    "body mixes Vec/Box heap-handle and raw-pointer locals, which Profile v3 \
                     Tree Borrows refuses to preserve heap-handle layout encapsulation"
                };
                return Err(reason.to_string());
            }
            Ok(())
        }
    }
}

pub(crate) fn validate_local_tys_with_exemptions(
    local_tys: &[Ty],
    fake_meta_locals: &BTreeSet<usize>,
) -> Result<(), String> {
    validate_local_ty_fragment(local_tys, AliasingMode::NoAliasingV2)?;
    if local_tys
        .iter()
        .enumerate()
        .any(|(i, t)| t.is_range_metadata() && !fake_meta_locals.contains(&i))
    {
        return Err("range slice pointer requires a metadata-only temporary".into());
    }
    // Outside the single-array access checked on complete bodies, Profile
    // v2 keeps references apart from raw pointers. Metadata-only
    // `FakeForPtrMetadata` temporaries (`isFakePtrMetadataLocalV2`) never incur
    // a retag and are read solely by `UnOp::PtrMetadata`.
    let has_non_fake_raw_ptr = local_tys
        .iter()
        .enumerate()
        .any(|(idx, ty)| ty.has_raw_ptr_v2() && !fake_meta_locals.contains(&idx));
    if local_tys.iter().any(Ty::has_ref_v2) && has_non_fake_raw_ptr {
        return Err("body mixes reference and raw-pointer locals, which Profile v2 \
             refuses because it does not model Rust's pointer aliasing rules"
            .to_string());
    }
    // A pointer to the field next to an `array::IntoIter` in a struct could
    // reach the state of the iterator, whose fields lie elsewhere in the
    // library's own.
    if local_tys.iter().any(Ty::contains_iterator) && has_non_fake_raw_ptr {
        return Err("body has a raw-pointer local and the private state of an iterator, \
             whose bytes the pointer could show or change"
            .to_string());
    }
    Ok(())
}

/// Refuses a body with raw-pointer locals that returns a function pointer
/// (`Trusted.MirSemantics.bodyReturnsFnPtrV2`). A raw pointer can read any
/// bytes as one. Under Tree Borrows the machine looks at the end of a run
/// instead (`Trusted.MirSemantics.tbPromisesKept`).
fn refuse_returned_fn_ptr(
    local_tys: &[Ty],
    fake_meta_locals: &BTreeSet<usize>,
    mode: AliasingMode,
) -> Result<(), String> {
    let mut locals = local_tys.iter().enumerate();
    if mode == AliasingMode::NoAliasingV2
        && local_tys.first().is_some_and(Ty::has_fn_ptr_v2)
        && locals.any(|(idx, ty)| ty.has_raw_ptr_v2() && !fake_meta_locals.contains(&idx))
    {
        return Err("body with raw-pointer locals returns a function pointer, which Profile v2 \
             refuses because it need not point to a function"
            .to_string());
    }
    Ok(())
}

/// Profile v2 admits a single raw access derived from a sole array reference.
/// The pinned slice methods return "self as *const [T] as *const T" and
/// "self as *mut [T] as *mut T" (rust-lang/rust
/// f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
/// library/core/src/slice/mod.rs:726-760). The input outlives the access.
/// No raw argument, competing reference, offset, escape, or second use is
/// allowed. Even a larger backing allocation does not authorize a wider
/// access. The NEON intrinsics take the element pointer, so in their form no
/// block casts it. Mirror singleArrayAccessV2 and neonArrayAccessV2 in
/// Trusted.MirSemantics.State.
pub(super) fn single_array_access(arg_count: usize, locals: &[Ty], blocks: &[Block]) -> bool {
    let (borrow, cast, access, end) = match blocks {
        [borrow, cast, access, end] => (borrow, Some(cast), access, end),
        [borrow, access, end] => (borrow, None, access, end),
        _ => return false,
    };
    let [ret, Ty::Ref { mutability, pointee }, ..] = locals else { return false };
    let Ty::Array { elem, len } = &**pointee else { return false };
    let m = *mutability;
    let value = match (m, arg_count, ret) {
        (Mutability::Shared, 1, ty) => ty,
        (Mutability::Mut, 2, Ty::Unit) => {
            let Some(ty) = locals.get(2) else { return false };
            ty
        }
        _ => return false,
    };
    if !matches!(&**elem, Ty::Int(_))
        || !matches!(value, Ty::Int(_) | Ty::Simd { elem: super::SimdElemTy::Int(_), .. })
        || !matches!((pointee.v2_layout(), value.v2_layout()),
            (Some((a, _)), Some((v, _))) if a == v && a > 0)
        || (cast.is_none() && neon_transfer(m, value) != Some(((**elem).clone(), *len)))
    {
        return false;
    }

    // Pin the complete temporary layout and use chain emitted at
    // Runtime(PostCleanup). Compiler changes can cause a refusal, never a
    // search for a matching subsequence in a larger body.
    let raw = |ty: &Ty| Ty::RawPtr { mutability: m, pointee: Box::new(ty.clone()) };
    let slice = Ty::Ref { mutability: m, pointee: Box::new(Ty::Slice { elem: elem.clone() }) };
    let mut temps = vec![raw(elem), slice.clone(), locals[1].clone()];
    if cast.is_some() {
        temps.insert(0, raw(value));
    }
    if m == Mutability::Mut {
        temps.push(value.clone());
    }
    if locals[arg_count + 1..] != temps || blocks.iter().any(|bb| bb.cleanup) {
        return false;
    }
    // The pointer of the access, the element pointer, and the last block.
    let p = arg_count as u32 + 1;
    let q = if cast.is_some() { p + 1 } else { p };
    let last = blocks.len() as u32 - 1;
    let moved = |local| Operand::Move { local };
    let call = |op, args, local, target| Terminator::CoreCall {
        op,
        args,
        dst: Place { local, projection: vec![] },
        target: Some(target),
        unwind: UnwindAction::Continue,
    };
    // Storage annotations affect liveness (checked by the interpreter), but
    // do not access the referent or introduce a pointer.
    let stmts_match = |bb: &Block, expected: &[Statement]| {
        bb.statements
            .iter()
            .filter(|s| !matches!(s, Statement::StorageLive { .. } | Statement::StorageDead { .. }))
            .eq(expected)
    };
    let source = match m {
        Mutability::Shared => CoreCallOp::SliceAsPtr { elem: (**elem).clone() },
        Mutability::Mut => CoreCallOp::SliceAsMutPtr { elem: (**elem).clone() },
    };
    if !stmts_match(
        borrow,
        &[
            Statement::Assign {
                local: q + 2,
                value: Rvalue::Ref {
                    mutability: m,
                    place: Place { local: 1, projection: vec![PlaceElem::Deref] },
                },
            },
            Statement::Assign {
                local: q + 1,
                value: Rvalue::Cast {
                    cast_kind: CastKind::Unsize,
                    operand: moved(q + 2),
                    ty: slice,
                },
            },
        ],
    ) || borrow.terminator != call(source, vec![moved(q + 1)], q, 1)
        || cast.is_some_and(|cast| {
            !stmts_match(cast, &[])
                || cast.terminator
                    != call(CoreCallOp::PtrCast { mutability: m }, vec![moved(q)], p, 2)
        })
        || !stmts_match(end, &[])
        || end.terminator != Terminator::Ret
    {
        return false;
    }
    match m {
        Mutability::Shared => {
            let ty = value.clone();
            let read = match cast {
                Some(_) => CoreCallOp::PtrReadUnaligned { mutability: m, ty },
                None => CoreCallOp::NeonLd1 { ty },
            };
            stmts_match(access, &[]) && access.terminator == call(read, vec![moved(p)], 0, last)
        }
        Mutability::Mut => {
            let ty = value.clone();
            let write = match cast {
                Some(_) => CoreCallOp::PtrWriteUnaligned { ty },
                None => CoreCallOp::NeonSt1 { ty },
            };
            stmts_match(
                access,
                &[Statement::Assign {
                    local: q + 3,
                    value: Rvalue::Use { operand: Operand::Copy { local: 2 }, with_retag: true },
                }],
            ) && access.terminator == call(write, vec![moved(p), moved(q + 3)], 0, last)
        }
    }
}

// Block, optional statement index (None for the terminator), and reason.
type SiteErrors = Vec<(usize, Option<usize>, String)>;

// Ordinary capture stops at the first error. Diagnostics may collect further
// errors in the same order, but even then a refused operation returns Err.
fn check_sites(
    blocks: &[Block],
    statement: impl Fn(&Statement) -> Result<(), String>,
    terminator: impl Fn(&Block) -> Result<(), String>,
    mut errors: Option<&mut SiteErrors>,
) -> Result<(), String> {
    let first = errors.as_ref().map_or(0, |list| list.len());
    for (bb, block) in blocks.iter().enumerate() {
        for (index, stmt) in block.statements.iter().enumerate() {
            if let Err(reason) = statement(stmt) {
                let Some(list) = &mut errors else { return Err(reason) };
                list.push((bb, Some(index), reason));
            }
        }
        if let Err(reason) = terminator(block) {
            let Some(list) = &mut errors else { return Err(reason) };
            list.push((bb, None, reason));
        }
    }
    if let Some((_, _, reason)) = errors.and_then(|list| list.get(first)) {
        return Err(reason.clone());
    }
    Ok(())
}

/// Checks `Trusted.MirSemantics.rawPtrExtentKeptV2`: a raw pointer of type
/// `src` that becomes one of type `dst` reaches no further than before. The
/// pointee stays the same type, or both pointees have a known layout and the
/// new one is not larger.
fn check_raw_ptr_extent(what: &str, src: Option<Ty>, dst: Option<Ty>) -> Result<(), String> {
    let (Some(Ty::RawPtr { pointee: src, .. }), Some(Ty::RawPtr { pointee: dst, .. })) = (src, dst)
    else {
        return Err(format!("concurrent {what} requires raw pointers"));
    };
    if src == dst {
        return Ok(());
    }
    let (Some((src_size, _)), Some((dst_size, _))) = (src.v2_layout(), dst.v2_layout()) else {
        return Err(format!("concurrent {what} requires sized pointees"));
    };
    if dst_size > src_size {
        return Err(format!("concurrent {what} cannot widen pointee size"));
    }
    Ok(())
}

/// Checks `Trusted.Concurrency.rawPtrsConfinedToUnsafeCellV2`: raw pointers in
/// a concurrent body may come from `UnsafeCell::get` / `Atomic::as_ptr`, but
/// never from `BinOp::Offset`, `CastKind::IntToPtr`, size-widening
/// `CastKind::PtrToPtr`, `Rvalue::AddressOf` on a ref-bearing local, or
/// `CoreCallOp::PtrAdd`. Nor may the other operations that
/// `Trusted.MirSemantics.rawPtrsKeepExtentV2` covers give a pointer more reach:
/// `CoreCallOp::PtrCast`, `CastKind::Transmute`,
/// `CoreCallOp::PtrSliceFromRawParts`, `Rvalue::AggregateRawPtr`,
/// `CoreCallOp::SliceAsPtr`, and `CoreCallOp::SliceAsMutPtr`. No operation may
/// show an address as data (`super::addresses`).
fn check_raw_ptrs_confined_to_unsafe_cell(
    local_tys: &[Ty],
    blocks: &[Block],
    errors: Option<&mut SiteErrors>,
) -> Result<(), String> {
    let check_op_ty = |op: &Operand| -> Option<Ty> {
        match op {
            Operand::Copy { local } | Operand::Move { local } => {
                local_tys.get(*local as usize).cloned()
            }
            Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                let mut cur = local_tys.get(place.local as usize)?.clone();
                for elem in &place.projection {
                    cur = match elem {
                        PlaceElem::Deref => match cur {
                            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => *pointee,
                            _ => return None,
                        },
                        PlaceElem::Field { ty, .. } => ty.clone(),
                        PlaceElem::ConstantIndex { .. } | PlaceElem::Index { .. } => match cur {
                            Ty::Array { elem, .. } | Ty::Slice { elem } => *elem,
                            _ => return None,
                        },
                        PlaceElem::Subslice { .. } => match cur {
                            Ty::Array { elem, .. } | Ty::Slice { elem } => Ty::Slice { elem },
                            _ => return None,
                        },
                        PlaceElem::Downcast { .. } => cur,
                    };
                }
                Some(cur)
            }
            Operand::Constant { ty, .. } => Some(ty.clone()),
        }
    };
    check_sites(
        blocks,
        |stmt| {
            addresses::check_statement(stmt, &check_op_ty)?;
            if let Statement::Assign { value, .. } | Statement::AssignPlace { value, .. } = stmt {
                match value {
                    Rvalue::Binary { op: BinOp::Offset, .. } => {
                        return Err("concurrent raw pointers prohibit BinOp::Offset".into());
                    }
                    Rvalue::Cast { cast_kind: CastKind::IntToPtr, .. } => {
                        return Err("concurrent raw pointers prohibit IntToPtr casts".into());
                    }
                    Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand, ty } => {
                        let Some(Ty::RawPtr { pointee: src_pt, .. }) = check_op_ty(operand) else {
                            return Err(
                                "concurrent PtrToPtr cast requires raw-pointer operand".into(),
                            );
                        };
                        let Ty::RawPtr { pointee: dst_pt, .. } = ty else {
                            return Err(
                                "concurrent PtrToPtr cast requires raw-pointer target".into(),
                            );
                        };
                        let (Some((src_sz, _)), Some((dst_sz, _))) =
                            (src_pt.v2_layout(), dst_pt.v2_layout())
                        else {
                            return Err("concurrent PtrToPtr cast requires sized pointees".into());
                        };
                        if dst_sz > src_sz {
                            return Err("concurrent PtrToPtr cast cannot widen pointee size".into());
                        }
                    }
                    Rvalue::Cast {
                        cast_kind: CastKind::Transmute,
                        operand,
                        ty: ty @ Ty::RawPtr { .. },
                    } => check_raw_ptr_extent("Transmute", check_op_ty(operand), Some(ty.clone()))?,
                    Rvalue::AggregateRawPtr { .. } => {
                        return Err("concurrent raw pointers prohibit AggregateRawPtr".into());
                    }
                    Rvalue::AddressOf { place, .. } => {
                        let Some(root_ty) = local_tys.get(place.local as usize) else {
                            return Err("AddressOf base local out of bounds".into());
                        };
                        if root_ty.has_ref_v2() {
                            return Err(
                                "concurrent raw pointers prohibit AddressOf of reference-bearing \
                                 local"
                                    .into(),
                            );
                        }
                    }
                    // The other kinds copy a pointer, keep its reach, or make
                    // none (`Trusted.MirSemantics.rvalueKeepsRawPtrExtentV2`).
                    // Each has its name here, so a new one needs a decision.
                    Rvalue::Cast {
                        cast_kind:
                            CastKind::IntToInt
                            | CastKind::PtrToInt
                            | CastKind::Unsize
                            | CastKind::BoxAsRawPtr
                            | CastKind::BoxAsRef
                            | CastKind::Transmute
                            | CastKind::UnsafeFnPointer,
                        ..
                    }
                    | Rvalue::Use { .. }
                    | Rvalue::UseRetag { .. }
                    | Rvalue::Binary { .. }
                    | Rvalue::Unary { .. }
                    | Rvalue::Discriminant { .. }
                    | Rvalue::Ref { .. }
                    | Rvalue::FakeAddressOf { .. }
                    | Rvalue::AggregateTuple { .. }
                    | Rvalue::AggregateArray { .. }
                    | Rvalue::AggregateStruct { .. }
                    | Rvalue::AggregateUnion { .. }
                    | Rvalue::Repeat { .. }
                    | Rvalue::AggregateRangeTo { .. }
                    | Rvalue::AggregateRangeFrom { .. }
                    | Rvalue::AggregateRange { .. }
                    | Rvalue::AggregateOption { .. }
                    | Rvalue::AggregateOrdering { .. }
                    | Rvalue::AggregateAdtEnum { .. }
                    | Rvalue::ReifyFnPtr { .. } => {}
                }
            }
            Ok(())
        },
        |block| {
            addresses::check_terminator(&block.terminator, &check_op_ty)?;
            if matches!(
                &block.terminator,
                Terminator::CoreCall { op: CoreCallOp::PtrAdd { .. }, .. }
            ) {
                return Err("concurrent raw pointers prohibit CoreCallOp::PtrAdd".into());
            }
            match &block.terminator {
                Terminator::CoreCall { op: CoreCallOp::PtrCast { .. }, args, dst, .. } => {
                    let dst = check_op_ty(&Operand::CopyPlace { place: dst.clone() });
                    check_raw_ptr_extent("PtrCast", args.first().and_then(check_op_ty), dst)
                }
                Terminator::CoreCall { op: CoreCallOp::PtrSliceFromRawParts { .. }, .. } => {
                    Err("concurrent raw pointers prohibit CoreCallOp::PtrSliceFromRawParts".into())
                }
                Terminator::CoreCall { op: CoreCallOp::SliceAsPtr { .. }, .. } => {
                    Err("concurrent raw pointers prohibit CoreCallOp::SliceAsPtr".into())
                }
                Terminator::CoreCall { op: CoreCallOp::SliceAsMutPtr { .. }, .. } => {
                    Err("concurrent raw pointers prohibit CoreCallOp::SliceAsMutPtr".into())
                }
                // The machine refuses a core call that has no entry in
                // `Trusted.Concurrency.nonAtomicCoreOpAccesses`.
                Terminator::CoreCall { .. }
                | Terminator::Goto { .. }
                | Terminator::SwitchInt { .. }
                | Terminator::Assert { .. }
                | Terminator::Call { .. }
                | Terminator::SysrootCall { .. }
                | Terminator::CallNe { .. }
                | Terminator::CallVia { .. }
                | Terminator::VtableCall { .. }
                | Terminator::CallIndirect { .. }
                | Terminator::OsSync { .. }
                | Terminator::Drop { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::UnwindResume
                | Terminator::Unsupported => Ok(()),
            }
        },
        errors,
    )
}

#[cfg(test)]
pub(crate) fn validate_local_tys(local_tys: &[Ty]) -> Result<(), String> {
    validate_local_tys_with_exemptions(local_tys, &BTreeSet::new())
}

/// Validated MIR function body enforcing
/// `Trusted.MirSemantics.BodyStaticAdmitted`, constant/retag/storage
/// invariants, static rvalue/terminator typing, and in-bounds local/block
/// references by construction.
///
/// Most checks in [`Body::try_new`] (static `BodyStaticAdmitted` conditions,
/// constant/index/storage bounds, and operand/destination typing for
/// `Rvalue` and `Terminator::SwitchInt`) mirror `BodyStaticAdmitted` and
/// `WellFormed` in `Trusted.MirSemantics` for fail-fast defense in depth; full
/// runtime safety (such as division-by-zero and initialized-local checks) is
/// enforced by `WellFormed`. By contrast, [`check_use_retag`] is the sole
/// soundness guard for erasing `WithRetag::Yes` in `lean.rs`, because
/// `Trusted.MirAst.Rvalue.use` carries no retag field (load-bearing for
/// reference-bearing types such as [`Ty::Ref`], whose retagging `Use`
/// rvalues are captured as [`Rvalue::UseRetag`] instead).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Body {
    pub(super) arg_count: usize,
    pub(super) is_unsafe: bool,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub(crate) target_feature: X86Requirement,
    pub(super) local_tys: Vec<Ty>,
    pub(super) blocks: Vec<Block>,
    /// Source contract key, attached to the same body produced for its DefId.
    /// Inventory indices remain navigation metadata; this value enters the
    /// theorem subject and selects the reviewed unsafe caller requirements.
    pub(super) identity: String,
    /// Whether this body is an external stub (`isExternal := true`,
    /// `basicBlocks := []`) whose signature is captured without translating
    /// its body. Omitted from `capture.json` when `false` so existing Schema
    /// v5 captures keep their exact serialized bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(super) is_external: bool,
    /// Calling convention of this body (`Trusted.MirAst.Body.abi`). Omitted
    /// from `capture.json` when `AbiKind::Rust` so existing Schema v5 captures
    /// keep their exact serialized bytes; emitted explicitly in `Captured.lean`
    /// on every body.
    #[serde(default, skip_serializing_if = "AbiKind::is_rust")]
    pub(super) abi: AbiKind,
    /// Program-wide vtable descriptors attached when `vtables` is non-empty
    /// (`Trusted.MirAst.Body.vtables`). Omitted from `capture.json` when empty
    /// so non-`dyn` captures keep exact manifest bytes.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) vtables: Vec<VTableDesc>,
    /// Intra-crate static `ty::FnDef` callee identities extracted from MIR
    /// assign-rvalue operands and call/branch/assert terminators for Tarjan SCC
    /// `.olean` sharding. Omitted from `capture.json` and projected into
    /// `capture_shards.json`.
    #[serde(skip)]
    pub(super) callees: BTreeSet<String>,
    /// Aliasing validation mode under which this body was validated. Omitted
    /// from `capture.json` and checked by `Program::try_new_with_aliasing_mode`
    /// so `TreeBorrowsV3`-validated bodies cannot be stamped into a
    /// `NoAliasingV2` (`mirProfileVersion = 2`) program.
    #[serde(skip)]
    pub(super) aliasing_mode: AliasingMode,
    /// Whether a library body has replaced a call in this body, whose arguments
    /// no step compares. Omitted from `capture.json` and checked by
    /// [`super::ref_sources::check_ref_sources`].
    #[serde(skip)]
    pub(crate) runs_library_body: bool,
    /// Per-local Tree Borrows type facts (`TbProgramMeta` / `MiriTypeFacts`),
    /// populated only under `AliasingMode::TreeBorrowsV3` for `!Freeze`
    /// (`UnsafeCell` / `Cell`) reference/Box locals. Omitted from
    /// `capture.json` when empty so Profile v1/v2 captures stay byte-identical.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) tb_local_facts: Vec<(usize, TbLocalFacts)>,
    /// Per-struct-field Tree Borrows facts keyed by `(struct_id, field_idx)`,
    /// populated only under `AliasingMode::TreeBorrowsV3` for structs carrying
    /// a direct reference or `Box` field to a `!Freeze` pointee (such as
    /// `core::cell::BorrowRef`). Omitted from `capture.json` when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) tb_struct_field_facts: Vec<((u32, usize), TbLocalFacts)>,
    /// Whether a local leads to a `Vec` with an `UnsafeCell` inside or around
    /// it (`TbTypeMeta.cellVecs`). Omitted from `capture.json` when `false`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(super) tb_cell_vecs: bool,
    /// Whether `unsafe` code of the body can give a reference a lifetime that
    /// nothing checks ([`Self::makes_up_lifetimes`]). [`super::Program`] sets
    /// it, for the receipt. Omitted from `capture.json` when `false`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(super) unchecked_lifetimes: bool,
}

impl Body {
    /// Validate and construct a signature-only external stub body
    /// (`is_external = true`, `blocks = []`), mirroring
    /// `Trusted.MirSemantics.StubBodyStaticAdmittedV2`.
    #[cfg(test)]
    pub fn try_new_external_stub(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_and_mode(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            AbiKind::Rust,
            AliasingMode::NoAliasingV2,
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`] under default Profile v2 aliasing.
    #[allow(dead_code)]
    pub fn try_new_external_stub_with_abi(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            abi,
            AliasingMode::NoAliasingV2,
            Vec::new(),
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AliasingMode`] and `AbiKind::Rust`.
    #[cfg(test)]
    pub fn try_new_external_stub_with_mode(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        mode: AliasingMode,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            AbiKind::Rust,
            mode,
            Vec::new(),
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`] and [`AliasingMode`].
    #[allow(dead_code)]
    pub fn try_new_external_stub_with_abi_and_mode(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
        mode: AliasingMode,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            abi,
            mode,
            Vec::new(),
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`] and vtable table under default Profile v2
    /// aliasing.
    #[allow(dead_code)]
    pub fn try_new_external_stub_with_abi_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            abi,
            AliasingMode::NoAliasingV2,
            vtables,
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`], [`AliasingMode`], and vtable table.
    pub fn try_new_external_stub_with_abi_mode_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
        mode: AliasingMode,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        let _scope = mode.enter();
        if matches!(abi, AbiKind::C { unwind: true } | AbiKind::System { unwind: true }) {
            return Err("unwinding foreign stub ABIs are unsupported".into());
        }
        if identity.is_empty() {
            return Err("captured function identity must not be empty".into());
        }
        if local_tys.len() != arg_count + 1 {
            return Err(format!(
                "external stub has {} locals for argument count {arg_count} (expected {})",
                local_tys.len(),
                arg_count + 1
            ));
        }
        validate_local_tys_for_mode(&local_tys, &BTreeSet::new(), mode)?;
        if mode == AliasingMode::NoAliasingV2
            && local_tys.iter().any(|t| t.is_prefix_pair_ref() || t.is_triple_byte_ref())
        {
            return Err("profile v2 prefix arguments require a predicate body".into());
        }
        if mode == AliasingMode::NoAliasingV2
            && local_tys.iter().any(|t| {
                t.is_byte_view_ref_v2()
                    || t.is_txn_local()
                    || t.is_lease_mapper()
                    || t.is_index_local_v2()
                    || t.is_fresh_buffer()
                    || t.is_borrowing_buffer_v2()
            })
        {
            return Err("a Profile v2 stub cannot borrow a byte view".into());
        }
        if mode == AliasingMode::TreeBorrowsV3
            && (local_tys.iter().any(Ty::is_txn_local)
                || local_tys.iter().any(|t| t.byte_arc_transfer() || t.is_byte_arc())
                || byte_arc_copy_types(&local_tys)
                || byte_arc_bound_types(&local_tys)
                || local_tys.iter().any(Ty::has_inactive_payload))
        {
            return Err("external stubs may not transfer Arc<[u8]> records".into());
        }
        refuse_returned_fn_ptr(&local_tys, &BTreeSet::new(), mode)?;
        // Mirrors `Trusted.MirSemantics.StubBodyStaticAdmittedTb`, which admits
        // references behind references in signatures under Tree Borrows. The
        // assumptions about any other stub do not follow the inner references
        // (`Trusted.MirSemantics.StubBodyStaticAdmittedV2`).
        if let Some((idx, ty)) = local_tys.iter().enumerate().find(|(_, ty)| {
            mode != AliasingMode::TreeBorrowsV3
                && (ty.has_nested_ref_v2() || ty.needs_ref_holder_v2())
        }) {
            return Err(format!(
                "signature local _{idx} of type {ty:?} contains {}, \
                 which Profile v2 does not admit in this signature",
                ty.refs_refused_in_signatures()
            ));
        }
        if mode == AliasingMode::TreeBorrowsV3 {
            for ty in &local_tys {
                Self::check_frame_signature_tb(ty)?;
            }
        }
        // Only a body shows that it leaves the state of an iterator to the
        // contracts (`Trusted.MirSemantics.bodyIteratorsOpaqueV2`).
        if mode == AliasingMode::NoAliasingV2
            && let Some((idx, ty)) =
                local_tys.iter().enumerate().find(|(_, ty)| ty.contains_iterator())
        {
            return Err(format!(
                "signature local _{idx} of type {ty:?} holds the private state of an iterator, \
                 which an external function may not take or return"
            ));
        }
        Ok(Self {
            target_feature: X86Requirement::new(),
            arg_count,
            is_unsafe,
            local_tys,
            blocks: Vec::new(),
            identity,
            is_external: true,
            abi,
            vtables,
            callees: BTreeSet::new(),
            aliasing_mode: mode,
            runs_library_body: false,
            tb_local_facts: Vec::new(),
            tb_struct_field_facts: Vec::new(),
            tb_cell_vecs: false,
            unchecked_lifetimes: false,
        })
    }
    #[cfg(test)]
    pub fn try_new(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_and_abi(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            BTreeSet::new(),
            AbiKind::Rust,
        )
    }

    #[cfg(test)]
    pub fn try_new_with_callees(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_and_abi(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            AbiKind::Rust,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_callees_and_abi(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            abi,
            AliasingMode::NoAliasingV2,
            Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_mode(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
        mode: AliasingMode,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            abi,
            mode,
            Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_callees_abi_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            abi,
            AliasingMode::NoAliasingV2,
            vtables,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_callees_abi_mode_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
        mode: AliasingMode,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        let _scope = mode.enter();
        if identity.is_empty() {
            return Err("captured function identity must not be empty".into());
        }
        if blocks.is_empty() {
            return Err("MIR body contains no basic blocks".into());
        }
        if arg_count >= local_tys.len() {
            return Err(format!(
                "argument count {arg_count} out of bounds for {} locals",
                local_tys.len()
            ));
        }
        // The only private raw slot belongs to Arc. No body
        // passing these loans may also receive a raw address.
        if local_tys.iter().any(Ty::is_txn_local) && !transaction_locals(arg_count, &local_tys) {
            return Err("unsupported transaction loan or receiver".into());
        }
        if mode == AliasingMode::NoAliasingV2
            && local_tys.iter().any(|t| {
                t.is_fresh_buffer()
                    || matches!(t, Ty::Vec { elem } if elem.is_borrowing_vec_element())
            })
            && !(arg_count == 2
                && local_tys[1].is_txn_ref()
                && local_tys[2].is_entry_buffer_ref()
                && local_tys.iter().any(Ty::is_leaf_factory)
                && !local_tys.iter().any(|t| {
                    t.is_fresh_buffer() || matches!(t, Ty::Vec { elem } if elem.is_byte_cow())
                }))
            && !((arg_count == 1
                || arg_count == 2
                    && local_tys[2] == Ty::Int(IntTy { width: IntWidth::Isize, signed: false }))
                && local_tys[1].is_service_buffer()
                && (local_tys[0].is_owned_data() || local_tys[0].is_split_result()))
            && !(arg_count == 1
                && local_tys[1].is_fresh_buffer()
                && local_tys[0].is_owned_data()
                && local_tys[2..].iter().all(|t| {
                    t.is_supported_v2_local()
                        || t.is_owning_cow_iter()
                        || matches!(t, Ty::Vec { elem } if elem.is_byte_cow())
                }))
            && (!local_tys[0].is_fresh_buffer() && !local_tys[0].is_service_buffer()
                || !local_tys[1..=arg_count].iter().all(Ty::is_supported_v2_local)
                || local_tys[1..].iter().any(Ty::is_fresh_buffer))
        {
            return Err("borrowed vector local requires a fresh buffer constructor".into());
        }
        let fake_meta_locals = collect_fake_ptr_metadata_locals_v2(arg_count, &local_tys, &blocks);
        if mode == AliasingMode::NoAliasingV2 && single_array_access(arg_count, &local_tys, &blocks)
        {
            validate_local_ty_fragment(&local_tys, mode)?;
        } else {
            validate_local_tys_for_mode(&local_tys, &fake_meta_locals, mode)?;
        }
        if mode == AliasingMode::ConcurrentV2 {
            check_raw_ptrs_confined_to_unsafe_cell(&local_tys, &blocks, None)?;
            addresses::check_local_types(&local_tys)?;
        }
        // Mirrors `Trusted.MirSemantics.bodyReturnsNestedRefV2` and
        // `bodyTakesPtrInCellV2`, and `bodyHasNestedRefSignatureV2` for
        // concurrent programs.
        // External stubs use the stricter signature check above.
        for (idx, ty) in local_tys[..=arg_count].iter().enumerate() {
            Self::check_input_local(idx, arg_count, ty, mode, local_tys.get(1))?;
        }
        if mode == AliasingMode::NoAliasingV2
            && local_tys.iter().any(|t| t.is_prefix_pair_ref() || t.is_triple_byte_ref())
            && !(arg_count == 2
                && matches!(&*local_tys,
                [Ty::Bool, Ty::Ref { pointee, .. }, pair, temps @ ..]
                    if pointee.is_empty_env() && pair.is_prefix_pair_ref()
                        && temps.iter().all(|t| t.is_supported_v2_local() || t.is_triple_byte_ref())))
        {
            return Err("invalid byte prefix predicate".into());
        }
        // Check direct byte views and the active loans of a key vector.
        // Other arguments cannot hide a buffer or an erased receiver.
        if mode == AliasingMode::NoAliasingV2 && local_tys.iter().any(Ty::is_lease_mapper) {
            if !lease_lookup_locals(arg_count, &local_tys) {
                return Err("invalid lease mapper signature or environment".into());
            }
        } else if local_tys.iter().any(Ty::is_txn_local) {
            // transaction_locals checked the receiver and each argument.
        } else if mode == AliasingMode::NoAliasingV2 && local_tys.iter().any(Ty::is_index_local_v2)
        {
            if !index_locals_v2(arg_count, &local_tys) {
                return Err("invalid index mapper signature or environment".into());
            }
        } else if mode == AliasingMode::NoAliasingV2 && local_tys.iter().any(Ty::is_service_ref_v2)
        {
            if !service_locals_v2(arg_count, &local_tys) {
                return Err("invalid shared service query".into());
            }
        } else if mode == AliasingMode::NoAliasingV2
            && local_tys.iter().any(Ty::is_byte_view_ref_v2)
            // Ordinary holders follow every nested loan at entry. Keep
            // the extra byte-view restrictions for nonstandard locals
            // and arguments that own heap storage.
            && (!local_tys.iter().all(Ty::is_supported_v2_local)
                || local_tys[1..=arg_count].iter().any(Ty::has_heap_handle_v2))
            && !((arg_count == 1
                || arg_count == 2
                    && local_tys[2] == Ty::Int(IntTy { width: IntWidth::Isize, signed: false }))
                && local_tys[1].is_service_buffer()
                && (local_tys[0].is_owned_data() || local_tys[0].is_split_result()))
            // Range construction forwards a pair of shared byte loans.
            // A plain root, opaque service token and hint carry no loans.
            && !matches!(&local_tys[1..=arg_count],
                [keys, root, Ty::OpaqueHandle(_), Ty::Enum(_)]
                    if keys.is_entry_view_v2() && root.is_supported_v2_data()
                        && local_tys[0].is_owned_data())
            && !(local_tys[0] == Ty::Unit && forward_inputs_v2(&local_tys[1..=arg_count]))
            && !(arg_count == 4
                && local_tys[0] == Ty::Unit
                && matches!(&local_tys[1], Ty::Ref { mutability: Mutability::Mut, pointee }
                    if pointee.is_leaf_run())
                && local_tys[2].is_lease_record()
                && local_tys[3] == Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
                && matches!(&local_tys[4], Ty::Ref { mutability: Mutability::Shared, pointee }
                    if matches!(&**pointee, Ty::Slice { elem } if **elem == local_tys[3])))
            && !(arg_count == 1
                && local_tys[0] == Ty::Unit
                && matches!(&local_tys[1], Ty::Ref { mutability: Mutability::Mut, pointee }
                    if matches!(&**pointee, Ty::Struct(_)) && pointee.is_owned_data()
                        && pointee.has_heap_handle_v2()))
            && !(local_tys[0] == Ty::Bool && page_space_query(&local_tys[1..=arg_count]))
            && !(arg_count == 2
                && local_tys[0] == Ty::Unit
                && local_tys[1].is_byte_view_ref_v2()
                && matches!(&local_tys[1], Ty::Ref { mutability: Mutability::Mut, .. })
                && local_tys[2].is_removal_plan())
            && !(arg_count == 2
                && local_tys[0] == Ty::Unit
                && local_tys[1].is_byte_view_ref_v2()
                && matches!(&local_tys[1], Ty::Ref { mutability: Mutability::Mut, .. })
                && matches!(&local_tys[2], Ty::Ref { mutability: Mutability::Shared, pointee }
                    if matches!(&**pointee, Ty::Slice { elem }
                        if **elem == Ty::Int(IntTy { width: IntWidth::Isize, signed: false }))))
            && !(arg_count == 2
                && matches!(&local_tys[1],
                Ty::Ref { mutability: Mutability::Shared, pointee } if pointee.is_leaf_cursor())
                && local_tys[2] == Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
                && local_tys[0].is_owned_data())
            && !local_tys[1..=arg_count].iter().all(|ty| {
                ty.is_byte_view_ref_v2()
                    || ty.is_supported_v2_data()
                    || ty.is_position()
                    || matches!(ty, Ty::Ref { pointee, .. }
                        if matches!(&**pointee, Ty::Slice { elem } if elem.is_byte()))
            })
        {
            return Err("a borrowed byte view requires plain data or byte arguments".into());
        }
        Self::check_operations(&local_tys, &blocks, mode, &fake_meta_locals, None)?;
        if mode == AliasingMode::TreeBorrowsV3 {
            if byte_arc_copy_types(&local_tys) && !byte_arc_copy(&local_tys, arg_count, &blocks) {
                return Err("Arc<[u8]> byte buffer requires a fresh final copy".into());
            }
            if byte_arc_bound_types(&local_tys)
                && (arg_count != 3 || is_unsafe || !byte_arc_bound_blocks(&blocks))
            {
                return Err("borrowed page bounds require a read-only predicate".into());
            }
            let cloning = local_tys.iter().any(Ty::is_byte_arc)
                || blocks.iter().any(|b| matches!(b.terminator,
                    Terminator::CoreCall { op: CoreCallOp::ArcCloneBytes, .. }));
            if local_tys.iter().any(Ty::has_inactive_payload) {
                if is_unsafe || !byte_arc_constructor(&local_tys, arg_count, &blocks) {
                    return Err("a variant view requires a complete move constructor".into());
                }
            } else if cloning {
                if !byte_arc_wrapper_clone(&local_tys, arg_count, &blocks) {
                    return Err("Arc<[u8]> clone requires a checked wrapper return".into());
                }
            } else if local_tys.iter().any(Ty::byte_arc_transfer)
                && !check_byte_arc_moves(&local_tys, arg_count, &blocks)
            {
                return Err("Arc<[u8]> record requires a single move chain from input to output".into());
            }
        }
        refuse_returned_fn_ptr(&local_tys, &fake_meta_locals, mode)?;
        Ok(Self {
            target_feature: X86Requirement::new(),
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            is_external: false,
            abi,
            vtables,
            callees,
            aliasing_mode: mode,
            runs_library_body: false,
            tb_local_facts: Vec::new(),
            tb_struct_field_facts: Vec::new(),
            tb_cell_vecs: false,
            unchecked_lifetimes: false,
        })
    }

    // A transaction also checks loans on the bytes behind a borrowed
    // key or value. The other arguments must pass transaction_locals.
    pub(crate) fn check_input_local(
        idx: usize,
        arg_count: usize,
        ty: &Ty,
        mode: AliasingMode,
        first: Option<&Ty>,
    ) -> Result<(), String> {
        // Bound::as_ref reborrows the active key slot. Only a matching
        // shared receiver may supply a result with this extra indirection.
        // Stubs do not pass through this check.
        if mode == AliasingMode::NoAliasingV2
            && idx == 0
            && arg_count == 1
            && let Some(Ty::Ref { mutability: Mutability::Shared, pointee }) = first
            && matches!((pointee.bound_payload(), ty.bound_payload()),
                (Some(key), Some(Ty::Ref { mutability: Mutability::Shared, pointee: inner }))
                if key.is_borrowed_key() && **inner == *key)
        {
            return Ok(());
        }
        if mode == AliasingMode::NoAliasingV2
            && idx > 1
            && idx <= arg_count
            && first.is_some_and(|t| t.is_txn_ref() || (arg_count == 2 && t.is_cached_reader()))
            && matches!(ty, Ty::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_shared_bytes())
        {
            return Ok(());
        }
        Self::check_signature_local(idx, arg_count, ty, mode)
    }

    // Mirrors iteratorUsesValidFromV2 in both BodyStaticAdmittedTb and
    // StubBodyStaticAdmittedTb. The whole path buffer belongs to the
    // iterator only at its creation. A caller could have consumed a prefix.
    fn check_frame_signature_tb(ty: &Ty) -> Result<(), String> {
        if ty.has_struct(&Ty::is_frame_cursor) {
            return Err("a path iterator cannot cross a function boundary".into());
        }
        Ok(())
    }

    /// Refuses a signature whose references the entry or return checks of
    /// `mode` do not follow (`Trusted.MirSemantics.bodyReturnsNestedRefV2`,
    /// `bodyTakesPtrInCellV2`, `bodyHasNestedRefSignatureV2`). In the
    /// default mode, they do not cover just the items that a `vec::IntoIter`,
    /// `vec::Drain`, or `array::IntoIter` has left, either
    /// (`bodyIteratorsOpaqueV2`).
    pub(crate) fn check_signature_local(
        idx: usize,
        arg_count: usize,
        ty: &Ty,
        mode: AliasingMode,
    ) -> Result<(), String> {
        if mode == AliasingMode::NoAliasingV2 && idx == 0 && ty.is_byte_view_ref_v2() {
            return Err("a borrowed byte view cannot be returned in Profile v2".into());
        }
        if mode == AliasingMode::NoAliasingV2
            && idx <= arg_count
            && matches!(ty, Ty::Ref { pointee, .. }
                if matches!(&**pointee, Ty::Vec { elem } if elem.is_borrowing_vec_element()))
        {
            return Err("a byte key vector requires a checked field reborrow".into());
        }
        if mode == AliasingMode::TreeBorrowsV3 {
            Self::check_frame_signature_tb(ty)?;
        }
        if mode == AliasingMode::TreeBorrowsV3 && ty.is_byte_arc() {
            return Err(format!("local _{idx}: Arc<[u8]> requires a shared reference"));
        }
        if mode == AliasingMode::NoAliasingV2 && ty.has_struct(&Ty::is_owning_iterator) {
            return Err(format!(
                "signature local _{idx} of type {ty:?} holds an iterator that owns its items, \
                 which the checks of arguments and results do not cover"
            ));
        }
        // The entry check follows both references. With just this one
        // parameter there are no other argument loans to check against
        // the inner shared slice. This rule does not admit nested returns.
        if idx == 1
            && arg_count == 1
            && matches!(ty, Ty::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_shared_bytes())
        {
            return Ok(());
        }
        // The sequential entry check follows every reference that a parameter
        // reaches, except through a cell, but the return check looks only at
        // the references in the returned value itself.
        if mode == AliasingMode::NoAliasingV2 {
            if idx > 0 && ty.has_ptr_in_cell_v2() {
                return Err(format!(
                    "signature local _{idx} of type {ty:?} holds a reference or a heap buffer in \
                     a cell, which Profile v2 does not admit in a parameter"
                ));
            }
            if idx == 0
                && matches!(ty.bound_payload(),
                Some(Ty::Ref { mutability: Mutability::Shared, pointee })
                    if pointee.is_borrowed_key())
            {
                return Err("nested `&&T` reference needs a matching Bound receiver".into());
            }
            if idx == 0 && ty.has_ref_to_holder_v2() {
                return Err(format!(
                    "signature local _{idx} of type {ty:?} contains {}, \
                     which Profile v2 does not admit in a return type",
                    ty.refs_refused_in_signatures()
                ));
            }
            return Ok(());
        }
        // A comparison of borrowed tuple fields takes references to
        // two local slots. This does not extend the entry or return
        // invariant to chains of three caller-provided references.
        let mut nested = ty;
        while let Ty::Option { elem } = nested {
            nested = elem;
        }
        if nested.is_triple_byte_ref() {
            return Err(format!("triple byte reference outside a temporary at _{idx}"));
        }
        if mode != AliasingMode::TreeBorrowsV3 && ty.has_nested_ref_v2() {
            return Err(format!(
                "signature local _{idx} of type {ty:?} contains a nested `&&T` reference, \
                 which Profile v2 does not admit in this signature"
            ));
        }
        Ok(())
    }

    /// Run the site checks without constructing a Body. The caller may
    /// supply a partial translation for diagnostics only. Cross-site and
    /// signature refusals remain the responsibility of ordinary capture.
    pub(crate) fn operation_errors(
        arg_count: usize,
        local_tys: &[Ty],
        blocks: &[Block],
        mode: AliasingMode,
    ) -> SiteErrors {
        let _scope = mode.enter();
        let mut errors = Vec::new();
        if blocks.is_empty() {
            return errors;
        }
        // Each pass returns its first failure and records all site errors.
        // Admission checks the Result. Reporting only needs the list.
        if mode == AliasingMode::ConcurrentV2 {
            let _ = check_raw_ptrs_confined_to_unsafe_cell(local_tys, blocks, Some(&mut errors));
        }
        let fake_meta_locals = collect_fake_ptr_metadata_locals_v2(arg_count, local_tys, blocks);
        let _ = Self::check_operations(local_tys, blocks, mode, &fake_meta_locals, Some(&mut errors));
        errors
    }

    fn check_operations(
        local_tys: &[Ty],
        blocks: &[Block],
        mode: AliasingMode,
        fake_meta_locals: &BTreeSet<usize>,
        mut errors: Option<&mut SiteErrors>,
    ) -> Result<(), String> {
        // Locals that may be moved into stack memory (`promoteLocalToMemory` in
        // `Step.lean`), covering all four callers:
        // 1. `Rvalue::Ref` / `Rvalue::AddressOf` on a non-deref place.
        // 2. `moveLocalPlaceV2` (`Operand::MovePlace` on a field chain of a
        //    non-tuple, non-overflow-pair local with a Profile v2 layout,
        //    unless it takes the only field of an enum variant).
        // 3. `dropLocalPlaceV2` (`Terminator::Drop` on a non-deref projection
        //    of a local other than a tuple field chain).
        // Because a promoted local remains `.indirect` for the rest of the
        // body, the unmodeled in-memory downcast of an `Option<Vec<ZST>>`
        // stays refused on any local in `promoted_locals`.
        let mut promoted_locals = BTreeSet::new();
        let record_move_operand = |op: &Operand, promoted: &mut BTreeSet<u32>| {
            if let Operand::MovePlace { place } = op
                && moves_out_of_local(&place.projection)
                && local_tys.get(place.local as usize).is_some_and(|t| {
                    !matches!(t, Ty::Tuple { .. } | Ty::OverflowPair(_))
                        && !is_only_variant_field(t, &place.projection)
                        && t.v2_layout().is_some()
                })
            {
                promoted.insert(place.local);
            }
        };
        let record_rvalue = |value: &Rvalue, promoted: &mut BTreeSet<u32>| match value {
            Rvalue::Ref { place, .. } | Rvalue::AddressOf { place, .. } => {
                if !matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                    promoted.insert(place.local);
                }
            }
            Rvalue::Use { operand, .. }
            | Rvalue::UseRetag { operand }
            | Rvalue::Unary { operand, .. }
            | Rvalue::Cast { operand, .. }
            | Rvalue::Repeat { operand, .. }
            | Rvalue::AggregateRangeTo { end: operand, .. }
            | Rvalue::AggregateRangeFrom { start: operand, .. } => {
                record_move_operand(operand, promoted);
            }
            Rvalue::Binary { left, right, .. }
            | Rvalue::AggregateRange { start: left, end: right, .. } => {
                record_move_operand(left, promoted);
                record_move_operand(right, promoted);
            }
            Rvalue::AggregateTuple { fields }
            | Rvalue::AggregateArray { elems: fields, .. }
            | Rvalue::AggregateStruct { fields, .. }
            | Rvalue::AggregateAdtEnum { fields, .. } => {
                for op in fields {
                    record_move_operand(op, promoted);
                }
            }
            Rvalue::AggregateUnion { val, .. } => record_move_operand(val, promoted),
            Rvalue::AggregateRawPtr { data_ptr, meta, .. } => {
                record_move_operand(data_ptr, promoted);
                record_move_operand(meta, promoted);
            }
            Rvalue::ReifyFnPtr { operand, .. } => record_move_operand(operand, promoted),
            Rvalue::AggregateOption { payload, .. } => {
                if let Some(op) = payload {
                    record_move_operand(op, promoted);
                }
            }
            Rvalue::Discriminant { .. }
            | Rvalue::FakeAddressOf { .. }
            | Rvalue::AggregateOrdering { .. } => {}
        };
        for block in blocks {
            for stmt in &block.statements {
                if let Statement::Assign { value, .. } | Statement::AssignPlace { value, .. } = stmt
                {
                    record_rvalue(value, &mut promoted_locals);
                }
            }
            match &block.terminator {
                Terminator::SwitchInt { operand, .. }
                | Terminator::Assert { cond: operand, .. } => {
                    record_move_operand(operand, &mut promoted_locals);
                }
                Terminator::CoreCall { args, .. }
                | Terminator::OsSync { args, .. }
                | Terminator::Call { args, .. }
                | Terminator::SysrootCall { args, .. }
                | Terminator::CallNe { args, .. }
                | Terminator::CallVia { args, .. }
                | Terminator::VtableCall { args, .. } => {
                    for op in args {
                        record_move_operand(op, &mut promoted_locals);
                    }
                }
                Terminator::CallIndirect { func, args, .. } => {
                    record_move_operand(func, &mut promoted_locals);
                    for op in args {
                        record_move_operand(op, &mut promoted_locals);
                    }
                }
                Terminator::Drop { place, .. } => {
                    if !place.projection.is_empty()
                        && !matches!(place.projection.first(), Some(PlaceElem::Deref))
                        && !(matches!(place.projection.first(), Some(PlaceElem::Field { .. }))
                            && matches!(
                                local_tys.get(place.local as usize),
                                Some(Ty::Tuple { .. })
                            ))
                    {
                        promoted_locals.insert(place.local);
                    }
                }
                Terminator::Goto { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::UnwindResume
                | Terminator::Unsupported => {}
            }
        }
        fn check_local<'a>(local_tys: &'a [Ty], local: u32, role: &str) -> Result<&'a Ty, String> {
            local_tys
                .get(local as usize)
                .ok_or_else(|| format!("{role} local {local} out of bounds"))
        }
        fn check_place(
            local_tys: &[Ty],
            place: &Place,
            role: &str,
            allow_unsized_deref: bool,
            require_mut_deref: bool,
            in_memory_local: bool,
        ) -> Result<Ty, String> {
            let base = check_local(local_tys, place.local, role)?;
            let mut cur = base.clone();
            let mut saw_deref = false;
            let mut saw_slice_deref = false;
            let mut downcast_variant: Option<usize> = None;
            for (step, elem) in place.projection.iter().enumerate() {
                if cur.is_byte_arc() || cur.service_arc_layout().is_some() {
                    return Err("projection through a private Arc handle is unsupported".into());
                }
                match elem {
                    PlaceElem::Deref => {
                        if saw_deref || step != 0 || downcast_variant.is_some() {
                            return Err(
                                "nested or post-field deref projections are unsupported".into()
                            );
                        }
                        saw_deref = true;
                        match &cur {
                            Ty::Ref { mutability, pointee }
                            | Ty::RawPtr { mutability, pointee } => {
                                if require_mut_deref && *mutability != Mutability::Mut {
                                    return Err(
                                        "cannot write through shared pointer/reference".into()
                                    );
                                }
                                // An unsized slice pointee is admitted only
                                // as the base of optional `Subslice`
                                // projections followed by an `Index`
                                // projection (yielding a sized element place),
                                // or when `allow_unsized_deref` permits
                                // borrowing/reborrowing the slice itself.
                                let after_subslice = place.projection[step + 1..]
                                    .iter()
                                    .find(|e| !matches!(e, PlaceElem::Subslice { .. }));
                                let indexed =
                                    matches!(after_subslice, Some(PlaceElem::Index { .. }));
                                if !allow_unsized_deref && !indexed && !pointee.is_sized() {
                                    return Err(format!(
                                        "unsized deref of {pointee:?} is unsupported here"
                                    ));
                                }
                                saw_slice_deref = !pointee.is_sized();
                                cur = (**pointee).clone();
                            }
                            _ => {
                                return Err(format!("cannot deref non-pointer local type {cur:?}"));
                            }
                        }
                    }
                    PlaceElem::Downcast { variant_idx } => {
                        // A downcast reads an `Option` or payload enum variant
                        // (`Trusted.MirSemantics.projectValFieldV2` /
                        // `projectMemoryPlaceV2`), which Profile v2 models for
                        // reads and supported borrows but never for writes
                        // (`resolvePlaceDestV2` has no `.downcast` arm).
                        if role == "assignment"
                            || (saw_deref && require_mut_deref)
                            || downcast_variant.is_some()
                        {
                            return Err("nested downcast projections, or a write through a \
                                        downcast, are unsupported"
                                .into());
                        }
                        // A payload enum variant's fields are read through
                        // `Trusted.MirSemantics.projectValFieldV2` or
                        // `projectMemoryPlaceV2`. Writing one, or borrowing it
                        // mutably, could store bytes at the tag of a niche
                        // enum without `adtFinishEncodeV2`'s check, so both
                        // are refused, except a mutable borrow of a field of
                        // a `Direct` enum, whose every variant's fields lie
                        // outside the tag, or of a field of a niche enum's
                        // untagged variant through which no valid store can
                        // change the variant ([`niche_field_untagged`])
                        // (`Trusted.MirSemantics.projsDowncastMutUnsafeV2`).
                        // Only the sequential model borrows one where the tag
                        // is the data pointer of a wide reference or of a
                        // reference in a struct
                        // ([`niche_field_only_sequential`]).
                        // A recursive payload enum's variants are those of
                        // its one-step unfolding
                        // (`Trusted.MirSemantics.adtVariantsV2`).
                        if let Some(aty) = cur.as_adt_enum() {
                            let direct_ref_mut = role == "ref_mut"
                                && matches!(aty.layout.encoding, AdtTagEncoding::Direct);
                            let niche_ref_mut = role == "ref_mut"
                                && match place.projection.get(step + 1) {
                                    Some(PlaceElem::Field { index, ty }) => {
                                        niche_field_untagged(&aty, *variant_idx, *index, ty)
                                            && (AliasingMode::current()
                                                == AliasingMode::NoAliasingV2
                                                || !niche_field_only_sequential(
                                                    &aty,
                                                    *variant_idx,
                                                    *index,
                                                    ty,
                                                ))
                                    }
                                    _ => false,
                                };
                            if require_mut_deref
                                || role == "assignment"
                                || (role == "ref_mut" && !direct_ref_mut && !niche_ref_mut)
                            {
                                return Err(format!(
                                    "a write or mutable borrow through a downcast of {cur:?} is \
                                     unsupported (_{}, variant {variant_idx}, {role})",
                                    place.local
                                ));
                            }
                            if aty.variant(*variant_idx).is_none() {
                                return Err(format!(
                                    "downcast variant {variant_idx} out of range on {cur:?}"
                                ));
                            }
                            if saw_slice_deref {
                                return Err(format!(
                                    "in-memory downcast of {cur:?} is unsupported"
                                ));
                            }
                            cur = Ty::AdtEnum(Box::new(aty));
                            downcast_variant = Some(*variant_idx);
                            continue;
                        }
                        if !matches!(cur, Ty::Option { .. }) || *variant_idx != 1 {
                            return Err(format!(
                                "unsupported downcast variant {variant_idx} on {cur:?}"
                            ));
                        }
                        // An immediate-only Option has no address. Even
                        // in memory, the payload of `Option<Vec<ZST>>` has no
                        // modeled offset, and only the sequential model has one
                        // for `Option<bool>` and `Option<()>`
                        // (`Trusted.MirSemantics.optionPayloadOffsetV2`). A
                        // slice element place is resolved without downcasts
                        // (`Trusted.MirSemantics.sliceElemAddrV2`).
                        let in_memory =
                            saw_deref || in_memory_local || role == "ref" || role == "ref_mut";
                        let unmodeled_payload = matches!(&cur, Ty::Option { elem } if match &**elem {
                            Ty::Bool | Ty::Unit => {
                                AliasingMode::current() != AliasingMode::NoAliasingV2
                            }
                            Ty::Vec { elem } => elem.v2_layout().is_none_or(|(size, _)| size == 0),
                            _ => false,
                        });
                        if in_memory
                            && (cur.v2_layout().is_none() || unmodeled_payload || saw_slice_deref)
                        {
                            return Err(format!("in-memory downcast of {cur:?} is unsupported"));
                        }
                        downcast_variant = Some(*variant_idx);
                    }
                    PlaceElem::Field { index, ty } => {
                        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                        if let Some(variant) = downcast_variant.take() {
                            if let Ty::AdtEnum(aty) = &cur {
                                let expected = aty
                                    .variant(variant)
                                    .and_then(|sty| sty.fields().get(*index).cloned());
                                let Some(expected) = expected else {
                                    return Err(format!(
                                        "unsupported downcast field {index} for variant {variant}"
                                    ));
                                };
                                if expected != *ty {
                                    return Err(format!(
                                        "variant field type {ty:?} disagrees with {expected:?}"
                                    ));
                                }
                                cur = expected;
                                continue;
                            }
                            if variant != 1 || *index != 0 {
                                return Err(format!(
                                    "unsupported downcast field {index} for variant {variant}"
                                ));
                            }
                            let Ty::Option { elem: inner } = &cur else {
                                return Err("downcast field requires Option".into());
                            };
                            if *ty != **inner {
                                return Err(format!(
                                    "Option downcast field type {ty:?} disagrees with {inner:?}"
                                ));
                            }
                            cur = (**inner).clone();
                            continue;
                        }
                        let expected_field = match &cur {
                            Ty::Tuple { fields } => fields.get(*index).cloned(),
                            Ty::Struct(sty) => sty.fields().get(*index).cloned(),
                            Ty::Union(uty) => uty.fields().get(*index).cloned(),
                            // `Trusted.MirSemantics.stepProjectedTyV2`: a
                            // recursive struct's fields are those of its
                            // one-step unfolding.
                            Ty::RecAdt { .. } => match cur.unfold_rec() {
                                Some(Ty::Struct(sty)) => sty.fields().get(*index).cloned(),
                                _ => None,
                            },
                            Ty::OverflowPair(ity) if *index == 0 => Some(Ty::Int(*ity)),
                            Ty::OverflowPair(_) if *index == 1 => Some(Ty::Bool),
                            Ty::RangeTo { elem: e } | Ty::RangeFrom { elem: e }
                                if *index == 0 && **e == usize_ty =>
                            {
                                Some(usize_ty)
                            }
                            Ty::Range { elem: e }
                                if (*index == 0 || *index == 1) && **e == usize_ty =>
                            {
                                Some(usize_ty)
                            }
                            _ => None,
                        };
                        let Some(expected) = expected_field else {
                            return Err(format!("unsupported field {index} projection on {cur:?}"));
                        };
                        if expected != *ty {
                            return Err(format!(
                                "field {index} projection type {ty:?} disagrees with {expected:?}"
                            ));
                        }
                        cur = expected;
                    }
                    PlaceElem::ConstantIndex { offset, min_length, from_end } => {
                        let Ty::Array { elem, len } = &cur else {
                            return Err(format!(
                                "ConstantIndex projection requires fixed-size array type, got {cur:?}"
                            ));
                        };
                        // Match `Trusted.MirSemantics.constantIndexOffset`:
                        // `from_end` is a 1-based offset from `len`
                        // (`1 <= offset <= len`), otherwise 0-based
                        // (`offset < len`), with `len >= min_length`.
                        let out_of_bounds = if *from_end {
                            *offset == 0 || *offset > *len
                        } else {
                            *offset >= *len
                        };
                        if *len < *min_length || out_of_bounds {
                            return Err(format!(
                                "ConstantIndex [{offset} of min {min_length}, from_end={from_end}] out of bounds for array length {len}"
                            ));
                        }
                        cur = (**elem).clone();
                    }
                    PlaceElem::Subslice { from, to, from_end } => {
                        if downcast_variant.is_some() {
                            return Err(
                                "downcast projection must be followed by field projection".into(),
                            );
                        }
                        match &cur {
                            Ty::Array { elem, len } => {
                                let sub_len = if *from_end {
                                    let Some(sum) = from.checked_add(*to) else {
                                        return Err(format!(
                                            "Subslice [{from}..-{to}] overflows usize for array length {len}"
                                        ));
                                    };
                                    if sum > *len {
                                        return Err(format!(
                                            "Subslice [{from}..-{to}] out of bounds for array length {len}"
                                        ));
                                    }
                                    *len - sum
                                } else {
                                    if *from > *to || *to > *len {
                                        return Err(format!(
                                            "Subslice [{from}..{to}] out of bounds for array length {len}"
                                        ));
                                    }
                                    *to - *from
                                };
                                cur = Ty::Array {
                                    elem: elem.clone(),
                                    len: sub_len,
                                };
                            }
                            Ty::Slice { .. } => {
                                if !saw_deref {
                                    return Err(
                                        "Subslice projection on an unsized slice requires a deref"
                                            .into(),
                                    );
                                }
                                if *from_end {
                                    if from.checked_add(*to).is_none() {
                                        return Err(format!(
                                            "Subslice [{from}..-{to}] overflows usize"
                                        ));
                                    }
                                } else if *from > *to {
                                    return Err(format!(
                                        "Subslice [{from}..{to}] has from > to"
                                    ));
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "Subslice projection requires an array or dereferenced slice, got {cur:?}"
                                ));
                            }
                        }
                    }
                    PlaceElem::Index { local } => {
                        if downcast_variant.is_some() {
                            return Err(
                                "downcast projection must be followed by field projection".into()
                            );
                        }
                        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                        let index_ty = check_local(local_tys, *local, "index")?;
                        if *index_ty != usize_ty {
                            return Err(format!(
                                "Index projection local {local} has type {index_ty:?}, not usize"
                            ));
                        }
                        let (Ty::Array { elem, .. } | Ty::Slice { elem }) = &cur else {
                            return Err(format!(
                                "Index projection requires an array or dereferenced slice, got {cur:?}"
                            ));
                        };
                        if matches!(cur, Ty::Slice { .. }) && !saw_deref {
                            return Err(
                                "Index projection on an unsized slice requires a deref".into()
                            );
                        }
                        cur = (**elem).clone();
                    }
                }
            }
            if downcast_variant.is_some() {
                return Err("downcast projection must be followed by field projection".into());
            }
            Ok(cur)
        }
        let check_operand = |local_tys: &[Ty], op: &Operand| -> Result<Ty, String> {
            match op {
                Operand::Copy { local } | Operand::Move { local } => {
                    Ok(check_local(local_tys, *local, "operand")?.clone())
                }
                Operand::CopyPlace { place } => check_place(
                    local_tys,
                    place,
                    "operand",
                    false,
                    false,
                    promoted_locals.contains(&place.local),
                ),
                // `Trusted.MirSemantics.readPlaceV2` models a move out of one
                // field of a tuple local (`move (_t.1)`, which rustc emits for
                // overflow checks) by deinitializing just that field, and a
                // move out of `(x as Some).0` on an immediate `Option` local
                // (`allowDowncastMove`) by deinitializing the whole local. A
                // projected move through a dereference (`move (*p)`) or out of
                // an in-memory `Option` local stays `.unsupported`:
                // moving out of `*p` may deinitialize caller memory, which
                // MIR leaves unspecified, and moving out of an `.indirect`
                // `Option` would leave a live copy in memory. Refuse those
                // here so capture fails instead of emitting an obligation no
                // execution can discharge.
                Operand::MovePlace { place }
                    if matches!(place.projection.as_slice(), [PlaceElem::Field { .. }])
                        && matches!(
                            local_tys.get(place.local as usize),
                            Some(Ty::Tuple { .. } | Ty::OverflowPair(_))
                        ) =>
                {
                    check_place(local_tys, place, "operand", false, false, false)
                }
                // A move out of a nested variant field chain of a tuple local
                // (`move ((_t.1 as Some).0)`) projects the leaf from the
                // tuple's value (`moveTuplePathV2`): a tuple has no layout for
                // `moveLocalPlaceV2` to move it in, and a non-downcast nested
                // tuple move fails closed because `partialTuple` tracks only
                // top-level field initialization.
                Operand::MovePlace { place }
                    if place.projection.len() >= 2
                        && matches!(place.projection.first(), Some(PlaceElem::Field { .. }))
                        && place.projection.iter().all(|e| {
                            matches!(e, PlaceElem::Field { .. } | PlaceElem::Downcast { .. })
                        })
                        && place.projection[1..]
                            .iter()
                            .any(|e| matches!(e, PlaceElem::Downcast { .. }))
                        && matches!(
                            local_tys.get(place.local as usize),
                            Some(Ty::Tuple { .. })
                        ) =>
                {
                    check_place(local_tys, place, "operand", false, false, false)
                }
                // A move out of `(x as Some).0` on an immediate `Option` local
                // or `(x as V).0` on a single-field variant of an immediate
                // payload-enum local (including heap-owning and recursive
                // enums) is modeled by recording `.movedEnumDiscr`
                // (`allowDowncastMove`).
                Operand::MovePlace { place }
                    if local_tys.get(place.local as usize).is_some_and(|t| {
                        match (t, place.projection.as_slice()) {
                            (
                                Ty::Option { elem },
                                [
                                    PlaceElem::Downcast { variant_idx: 1 },
                                    PlaceElem::Field { index: 0, .. },
                                    PlaceElem::Field { .. },
                                ],
                            ) if matches!(&**elem, Ty::Tuple { .. }) => true,
                            // A nested zip yields Some(((a, b), c)). Moving
                            // a mutable reference out of its first pair
                            // leaves the two sibling references available.
                            (
                                Ty::Option { elem },
                                [
                                    PlaceElem::Downcast { variant_idx: 1 },
                                    PlaceElem::Field { index: 0, .. },
                                    PlaceElem::Field { index: 0, .. },
                                    PlaceElem::Field { index: 0 | 1, .. },
                                ],
                            ) if matches!(&**elem, Ty::Tuple { fields, .. }
                                if matches!(fields.as_slice(), [Ty::Tuple { fields: pair, .. }, Ty::Ref { .. }]
                                    if matches!(pair.as_slice(), [Ty::Ref { .. }, Ty::Ref { .. }]))) => true,
                            (t, projection) => is_only_variant_field(t, projection),
                        }
                    }) && !promoted_locals.contains(&place.local) =>
                {
                    check_place(local_tys, place, "operand", false, false, false)
                }
                // An owned, layout-bearing enum can be promoted like a
                // struct. Keep its active variant and sibling fields while
                // moving a payload from the selected variant. Concurrent
                // traces do not model this memory access.
                Operand::MovePlace { place }
                    if mode != AliasingMode::ConcurrentV2
                        && matches!(place.projection.as_slice(),
                        [PlaceElem::Downcast { .. }, PlaceElem::Field { .. }, ..])
                        && place.projection.iter().all(|e| {
                            matches!(e, PlaceElem::Field { .. } | PlaceElem::Downcast { .. })
                        })
                        && local_tys.get(place.local as usize).is_some_and(|t|
                            matches!(t, Ty::AdtEnum(_)) && t.is_owned_data()
                            && (t.has_heap_handle_v2()
                                || (place.projection.len() == 2 && t.adt_option_payload()
                                    .is_some_and(Ty::is_half_open_usize_range)))
                            && t.v2_layout().is_some()) =>
                {
                    check_place(local_tys, place, "operand", false, false, true)
                }
                // A move out of any other field chain of a local
                // (`move (_s.f)`, `move ((_s.f).g)`, `move ((_s.f as V).i)`,
                // `move ((_e as V).i)`) runs in the local's stack allocation
                // (`moveLocalPlaceV2`), which needs a layout, and
                // deinitializes the moved field there unless it is reached
                // through a variant.
                Operand::MovePlace { place }
                    if moves_out_of_local(&place.projection)
                        && local_tys
                            .get(place.local as usize)
                            .is_some_and(|t| t.v2_layout().is_some()) =>
                {
                    check_place(local_tys, place, "operand", false, false, true)
                }
                Operand::MovePlace { place } => {
                    let path = place.projection.iter().map(|part| match part {
                        PlaceElem::Downcast { variant_idx } => format!("as {variant_idx}"),
                        PlaceElem::Field { index, .. } => format!(".{index}"),
                        _ => "?".to_string(),
                    }).collect::<Vec<_>>().join(" ");
                    Err(format!("projected move operands other than a field chain of a local \
                     with a layout (`move (*p)`, indices) are unsupported: \
                     Profile v2 models partial deinitialization by a move only for locals (_{} {path})", place.local))
                }
                Operand::Constant { ty, lit } => {
                    // Its type need not be that of a local
                    // (`Trusted.MirSemantics.blockHasIteratorConstV2`).
                    if mode == AliasingMode::NoAliasingV2 && ty.contains_iterator() {
                        return Err("a constant that holds the private state of an iterator".into());
                    }
                    validate_constant(ty, lit)?;
                    Ok(ty.clone())
                }
            }
        };
        let check_rvalue = |local_tys: &[Ty], dst_ty: &Ty, value: &Rvalue| -> Result<(), String> {
            let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            match value {
                Rvalue::Use { operand, with_retag } => {
                    check_use_retag(dst_ty, *with_retag)?;
                    let op_ty = check_operand(local_tys, operand)?;
                    if &op_ty != dst_ty {
                        return Err(
                            "use rvalue operand type disagrees with destination local".into()
                        );
                    }
                }
                Rvalue::UseRetag { operand } => {
                    if dst_ty.is_retag_noop() {
                        return Err("UseRetag requires a reference-bearing destination type".into());
                    }
                    let op_ty = check_operand(local_tys, operand)?;
                    if &op_ty != dst_ty {
                        return Err(
                            "retag use operand type disagrees with destination local".into()
                        );
                    }
                }
                Rvalue::Binary { op, left, right } => {
                    let l_ty = check_operand(local_tys, left)?;
                    let r_ty = check_operand(local_tys, right)?;
                    check_binary_types(*op, &l_ty, &r_ty, dst_ty)?;
                }
                Rvalue::Unary { op, operand } => {
                    let op_ty = check_operand(local_tys, operand)?;
                    check_unary_types(*op, &op_ty, dst_ty)?;
                }
                Rvalue::Cast { cast_kind, operand, ty } => {
                    let src_ty = check_operand(local_tys, operand)?;
                    check_cast_types_for_mode(*cast_kind, &src_ty, ty, dst_ty, mode)?;
                }
                Rvalue::Discriminant { place } => {
                    let src_ty = check_place(
                        local_tys,
                        place,
                        "discriminant",
                        false,
                        false,
                        promoted_locals.contains(&place.local),
                    )?;
                    let expected_discr = match &src_ty {
                        Ty::Enum(ety) => ety.discr(),
                        Ty::Ordering => IntTy { width: IntWidth::I8, signed: true },
                        Ty::Option { .. } => IntTy { width: IntWidth::Isize, signed: true },
                        // `Trusted.MirSemantics.evalAdtDiscriminantOfVal`, on a
                        // payload enum or a recursive one.
                        Ty::AdtEnum(aty) => aty.layout().discr(),
                        Ty::RecAdt { defn, .. } if matches!(&**defn, Ty::AdtEnum(_)) => {
                            let Ty::AdtEnum(aty) = &**defn else { unreachable!() };
                            aty.layout().discr()
                        }
                        _ => {
                            return Err(
                                "discriminant rvalue requires an enum, Ordering, or Option place"
                                    .into(),
                            );
                        }
                    };
                    if *dst_ty != Ty::Int(expected_discr) {
                        return Err(
                            "discriminant rvalue destination type disagrees with enum discriminant"
                                .into(),
                        );
                    }
                }
                // A shared reborrow of a Location handle, as in the return
                // from Option::unwrap. Keep Ref and Deref in MIR. The model
                // returns the same opaque identity and admits no access to
                // the location's fields (reborrowPanicLocation).
                Rvalue::Ref { mutability: Mutability::Shared, place }
                    if *dst_ty == Ty::OpaquePanicLocation
                        && matches!(place.projection.as_slice(), [PlaceElem::Deref])
                        && *check_local(local_tys, place.local, "ref")?
                            == Ty::OpaquePanicLocation => {}
                Rvalue::Ref { mutability, place } => {
                    // `check_place` admits a deref only as the first
                    // projection, so a borrow through a deref reborrows the
                    // base local.
                    if matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                        let base = check_local(local_tys, place.local, "ref")?;
                        // A callee with a mutable borrow of the slice slot
                        // can replace it just as a direct assignment can.
                        // Check only writers. A mutable reference to a
                        // reader follows the ordinary holder rules.
                        if mode == AliasingMode::NoAliasingV2
                            && *mutability == Mutability::Mut
                            && base.is_byte_view_ref_v2()
                            && matches!(base, Ty::Ref { pointee, .. }
                                if pointee.is_byte_view_v2())
                            && matches!(
                                place.projection.as_slice(),
                                [PlaceElem::Deref, PlaceElem::Field { index: 0, .. }]
                            )
                        {
                            return Err("cannot mutably borrow a byte view's slice slot".into());
                        }
                        // `&(*p)` for a raw pointer `p` would derive a
                        // reference from a raw pointer, which needs the
                        // aliasing model that Profile v2 lacks. Such a body
                        // mixes reference and non-fake raw-pointer locals and
                        // is already refused by
                        // `validate_local_tys_with_exemptions`; refuse it here
                        // too rather than keep an unreachable rule.
                        if mode == AliasingMode::NoAliasingV2 && matches!(base, Ty::RawPtr { .. }) {
                            return Err("Rvalue::Ref through a raw pointer is unsupported: \
                                 Profile v2 does not derive references from raw pointers"
                                .into());
                        }
                        if *mutability == Mutability::Mut
                            && matches!(base, Ty::Ref { mutability: Mutability::Shared, .. })
                        {
                            return Err("cannot reborrow &mut from shared & reference".into());
                        }
                    }
                    let role = if *mutability == Mutability::Mut { "ref_mut" } else { "ref" };
                    let pointee = check_place(local_tys, place, role, true, false, true)?;
                    refuse_overflow_pair_pointee(&pointee, "Rvalue::Ref")?;
                    let expected = Ty::Ref { mutability: *mutability, pointee: Box::new(pointee) };
                    if *dst_ty != expected {
                        return Err(format!(
                            "Rvalue::Ref type {expected:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                }
                Rvalue::AddressOf { mutability, place } => {
                    if place.projection.iter().any(|e| matches!(e, PlaceElem::Downcast { .. })) {
                        return Err("unsupported projection in Rvalue::AddressOf".into());
                    }
                    let base = check_local(local_tys, place.local, "addressOf")?;
                    // `check_place` admits a deref only as the first
                    // projection, so a borrow through a deref reborrows the
                    // base local.
                    if matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                        // `&raw (*r)` for a reference `r` is how runtime MIR
                        // converts a reference to a raw pointer. Such a body
                        // mixes reference and non-fake raw-pointer locals and
                        // is already refused by
                        // `validate_local_tys_with_exemptions`; refuse it here
                        // too rather than keep an unreachable rule.
                        if mode != AliasingMode::TreeBorrowsV3 && matches!(base, Ty::Ref { .. }) {
                            return Err("Rvalue::AddressOf through a reference is unsupported: \
                                 Profile v2 does not derive raw pointers from references"
                                .into());
                        }
                        // `&raw mut *p` through a `*const T` is a borrow-check
                        // error, so this is unreachable. Refusing it keeps a
                        // `*const T` from yielding a `*mut T`, matching the
                        // `PtrToPtr` refusal in [`check_cast_types`].
                        if *mutability == Mutability::Mut
                            && matches!(base, Ty::RawPtr { mutability: Mutability::Shared, .. })
                        {
                            return Err(
                                "cannot take `&raw mut` through a `*const` raw pointer".into()
                            );
                        }
                    } else if base.has_raw_ptr_v2() || base.has_ref_v2() {
                        // Mirrors `Trusted.MirSemantics.{evalAddressOfRvalueV2, placeAddrV2}`:
                        // under CTFE `OFFSET_IS_ADDR = false`, promoting a
                        // pointer-, reference-, or heap-handle-bearing local
                        // into a raw-pointer-accessible stack allocation would
                        // allow reading relative-offset pointer bytes back as
                        // integers.
                        return Err(
                            "Rvalue::AddressOf on a local containing pointers, references, or \
                             heap handles is unsupported in Profile v2"
                                .into(),
                        );
                    }
                    let pointee = check_place(local_tys, place, "addressOf", true, false, true)?;
                    refuse_overflow_pair_pointee(&pointee, "Rvalue::AddressOf")?;
                    let expected =
                        Ty::RawPtr { mutability: *mutability, pointee: Box::new(pointee) };
                    if *dst_ty != expected {
                        return Err(format!(
                            "Rvalue::AddressOf type {expected:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                }
                Rvalue::FakeAddressOf { place } => {
                    if place.projection.as_slice() != [PlaceElem::Deref] {
                        return Err(
                            "Rvalue::FakeAddressOf requires a single Deref projection".into()
                        );
                    }
                    let base = check_local(local_tys, place.local, "fakeAddressOf")?;
                    if !matches!(base, Ty::Ref { .. } | Ty::RawPtr { .. }) {
                        return Err(
                            "Rvalue::FakeAddressOf base local must be a reference or raw pointer"
                                .into(),
                        );
                    }
                    let pointee =
                        check_place(local_tys, place, "fakeAddressOf", true, false, true)?;
                    refuse_overflow_pair_pointee(&pointee, "Rvalue::FakeAddressOf")?;
                    let expected =
                        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) };
                    if *dst_ty != expected {
                        return Err(format!(
                            "Rvalue::FakeAddressOf type {expected:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                }
                Rvalue::AggregateTuple { fields } => {
                    let overflow_fields;
                    let dst_fields: &[Ty] = match dst_ty {
                        Ty::Unit => &[],
                        Ty::Tuple { fields } => fields.as_slice(),
                        Ty::OverflowPair(ity) => {
                            overflow_fields = [Ty::Int(*ity), Ty::Bool];
                            &overflow_fields
                        }
                        _ => {
                            return Err(format!(
                                "AggregateTuple requires Tuple or Unit destination type, got {dst_ty:?}"
                            ));
                        }
                    };
                    if fields.len() != dst_fields.len() {
                        return Err("AggregateTuple arity disagrees with destination tuple".into());
                    }
                    for (field_op, expected_ty) in fields.iter().zip(dst_fields.iter()) {
                        let got = check_operand(local_tys, field_op)?;
                        if &got != expected_ty {
                            return Err(format!(
                                "AggregateTuple field type {got:?} disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateArray { elem_ty, elems } => {
                    let Ty::Array { elem: dst_elem, len: dst_len } = dst_ty else {
                        return Err(format!(
                            "AggregateArray requires Array destination type, got {dst_ty:?}"
                        ));
                    };
                    if elem_ty != &**dst_elem || elems.len() != *dst_len || !elem_ty.is_sized() {
                        return Err("AggregateArray element type or length disagrees with destination array".into());
                    }
                    for op in elems {
                        let got = check_operand(local_tys, op)?;
                        if &got != elem_ty {
                            return Err(format!(
                                "AggregateArray element operand type {got:?} disagrees with {elem_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateStruct { ty, fields } => {
                    // A recursive struct's fields are those of its one-step
                    // unfolding (`Trusted.MirSemantics.evalRvalueV2`), whose
                    // back edges are the closed `RecAdt`.
                    let unfolded = ty.unfold_rec();
                    let sty = match (ty, &unfolded) {
                        (Ty::Struct(sty), _) | (Ty::RecAdt { .. }, Some(Ty::Struct(sty))) => sty,
                        _ => {
                            return Err(format!(
                                "AggregateStruct requires a struct type, got {ty:?}"
                            ));
                        }
                    };
                    if ty != dst_ty {
                        return Err(format!(
                            "AggregateStruct type {ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    if fields.len() != sty.fields().len() {
                        return Err(
                            "AggregateStruct arity disagrees with the struct field count".into()
                        );
                    }
                    for (field_op, expected_ty) in fields.iter().zip(sty.fields()) {
                        let got = check_operand(local_tys, field_op)?;
                        if &got != expected_ty {
                            return Err(format!(
                                "AggregateStruct field type {got:?} disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateUnion { union_ty, field_idx, val } => {
                    let Ty::Union(uty) = union_ty else {
                        return Err(format!(
                            "AggregateUnion requires a union type, got {union_ty:?}"
                        ));
                    };
                    if union_ty != dst_ty {
                        return Err(format!(
                            "AggregateUnion type {union_ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    if !union_ty.is_supported_v2_data() {
                        return Err(format!(
                            "AggregateUnion requires a Profile v2 data union, got {union_ty:?}"
                        ));
                    }
                    let Some(expected_ty) = uty.fields().get(*field_idx) else {
                        return Err(format!(
                            "AggregateUnion field index {field_idx} out of bounds for {} fields",
                            uty.fields().len()
                        ));
                    };
                    let got = check_operand(local_tys, val)?;
                    if &got != expected_ty {
                        return Err(format!(
                            "AggregateUnion field type {got:?} disagrees with {expected_ty:?}"
                        ));
                    }
                }
                Rvalue::AggregateRawPtr { pointee_ty, mutability, data_ptr, meta } => {
                    let expected_dst = Ty::RawPtr {
                        mutability: *mutability,
                        pointee: Box::new(pointee_ty.clone()),
                    };
                    if dst_ty != &expected_dst {
                        return Err(format!(
                            "AggregateRawPtr type {expected_dst:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    if matches!(pointee_ty, Ty::OverflowPair(_)) {
                        return Err(format!(
                            "AggregateRawPtr pointee {pointee_ty:?} is unsupported"
                        ));
                    }
                    let data_ty = check_operand(local_tys, data_ptr)?;
                    match data_ty {
                        Ty::RawPtr { mutability: data_mut, pointee: data_pt }
                            if data_pt.is_sized() =>
                        {
                            if data_mut == Mutability::Shared && *mutability == Mutability::Mut {
                                return Err(
                                    "AggregateRawPtr cannot fabricate *mut from *const".into()
                                );
                            }
                        }
                        other => {
                            return Err(format!(
                                "AggregateRawPtr data operand must be a thin raw pointer, got {other:?}"
                            ));
                        }
                    }
                    let meta_ty = check_operand(local_tys, meta)?;
                    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                    match pointee_ty {
                        Ty::Slice { elem } => {
                            if !elem.is_sized() || meta_ty != usize_ty {
                                return Err(format!(
                                    "AggregateRawPtr slice metadata must be usize for sized elem, got {meta_ty:?}"
                                ));
                            }
                        }
                        Ty::Str => {
                            if meta_ty != usize_ty {
                                return Err(format!(
                                    "AggregateRawPtr str metadata must be usize, got {meta_ty:?}"
                                ));
                            }
                        }
                        other if other.is_sized() => {
                            if meta_ty != Ty::Unit {
                                return Err(format!(
                                    "AggregateRawPtr thin metadata must be (), got {meta_ty:?}"
                                ));
                            }
                        }
                        other => {
                            return Err(format!(
                                "AggregateRawPtr unsized pointee {other:?} is unsupported"
                            ));
                        }
                    }
                }
                Rvalue::ReifyFnPtr { callee: _, operand, ty } => {
                    if !matches!(ty, Ty::FnPtr { .. }) {
                        return Err(format!(
                            "ReifyFnPtr target type must be FnPtr, got {ty:?}"
                        ));
                    }
                    if dst_ty != ty {
                        return Err(format!(
                            "ReifyFnPtr target type {ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    let src_ty = check_operand(local_tys, operand)?;
                    if !matches!(src_ty, Ty::FnDef { .. }) {
                        return Err(format!(
                            "ReifyFnPtr operand must be FnDef, got {src_ty:?}"
                        ));
                    }
                }
                Rvalue::Repeat { operand, elem_ty, count } => {
                    let Ty::Array { elem: dst_elem, len: dst_len } = dst_ty else {
                        return Err(format!(
                            "Repeat requires Array destination type, got {dst_ty:?}"
                        ));
                    };
                    if elem_ty != &**dst_elem || *count != *dst_len || !elem_ty.is_sized() {
                        return Err(
                            "Repeat element type or length disagrees with destination array".into(),
                        );
                    }
                    let got = check_operand(local_tys, operand)?;
                    if &got != elem_ty {
                        return Err(format!(
                            "Repeat operand type {got:?} disagrees with {elem_ty:?}"
                        ));
                    }
                }
                Rvalue::AggregateRangeTo { elem_ty, end } => {
                    if *elem_ty != usize_ty
                        || *dst_ty != (Ty::RangeTo { elem: Box::new(usize_ty.clone()) })
                    {
                        return Err("AggregateRangeTo requires RangeTo<usize>".into());
                    }
                    let got = check_operand(local_tys, end)?;
                    if got != usize_ty {
                        return Err("AggregateRangeTo end operand must be usize".into());
                    }
                }
                Rvalue::AggregateRangeFrom { elem_ty, start } => {
                    if *elem_ty != usize_ty
                        || *dst_ty != (Ty::RangeFrom { elem: Box::new(usize_ty.clone()) })
                    {
                        return Err("AggregateRangeFrom requires RangeFrom<usize>".into());
                    }
                    let got = check_operand(local_tys, start)?;
                    if got != usize_ty {
                        return Err("AggregateRangeFrom start operand must be usize".into());
                    }
                }
                Rvalue::AggregateRange { elem_ty, start, end } => {
                    if *elem_ty != usize_ty
                        || *dst_ty != (Ty::Range { elem: Box::new(usize_ty.clone()) })
                    {
                        return Err("AggregateRange requires Range<usize>".into());
                    }
                    let got_start = check_operand(local_tys, start)?;
                    let got_end = check_operand(local_tys, end)?;
                    if got_start != usize_ty || got_end != usize_ty {
                        return Err("AggregateRange bounds must be usize".into());
                    }
                }
                Rvalue::AggregateOption { variant_idx, inner_ty, payload } => {
                    if *dst_ty != (Ty::Option { elem: Box::new(inner_ty.clone()) }) {
                        return Err("AggregateOption requires Option<inner_ty> destination".into());
                    }
                    match (variant_idx, payload) {
                        (0, None) => {}
                        (1, Some(op)) => {
                            let got = check_operand(local_tys, op)?;
                            if got != *inner_ty {
                                return Err("AggregateOption Some payload type mismatch".into());
                            }
                        }
                        _ => return Err("invalid AggregateOption variant/payload".into()),
                    }
                }
                Rvalue::AggregateAdtEnum { ty, variant_idx, fields } => {
                    // A fieldless enum's variant is payload-free
                    // (`Trusted.MirSemantics.evalFieldlessEnumAggregateV2`).
                    if let Ty::Enum(ety) = ty {
                        if ty != dst_ty {
                            return Err(format!(
                                "AggregateAdtEnum type {ty:?} disagrees with destination {dst_ty:?}"
                            ));
                        }
                        if *variant_idx >= ety.discriminants().len() {
                            return Err(format!(
                                "AggregateAdtEnum variant {variant_idx} is out of range"
                            ));
                        }
                        if !fields.is_empty() {
                            return Err("AggregateAdtEnum of a fieldless enum has fields".into());
                        }
                        return Ok(());
                    }
                    // A recursive payload enum's variants are those of its
                    // unfolding (`Trusted.MirSemantics.adtVariantsV2`).
                    let Some(aty) = ty.as_adt_enum() else {
                        return Err(format!("AggregateAdtEnum requires an enum, got {ty:?}"));
                    };
                    if ty != dst_ty {
                        return Err(format!(
                            "AggregateAdtEnum type {ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    let Some(sty) = aty.variant(*variant_idx) else {
                        return Err(format!(
                            "AggregateAdtEnum variant {variant_idx} is out of range"
                        ));
                    };
                    if fields.len() != sty.fields().len() {
                        return Err("AggregateAdtEnum arity disagrees with the variant".into());
                    }
                    for (field_op, expected_ty) in fields.iter().zip(sty.fields()) {
                        let got = check_operand(local_tys, field_op)?;
                        if &got != expected_ty {
                            return Err(format!(
                                "AggregateAdtEnum field type {got:?} disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateOrdering { tag_bits } => {
                    if *dst_ty != Ty::Ordering {
                        return Err(format!(
                            "AggregateOrdering requires Ordering destination, got {dst_ty:?}"
                        ));
                    }
                    if !matches!(*tag_bits, 0 | 1 | 0xff) {
                        return Err(format!("invalid AggregateOrdering tag bits {tag_bits:#x}"));
                    }
                }
            }
            Ok(())
        };
        let num_blocks = blocks.len();
        if blocks[0].cleanup {
            return Err("entry basic block bb0 must not be a cleanup block".into());
        }
        let check_block = |target: u32| -> Result<(), String> {
            if (target as usize) >= num_blocks {
                return Err(format!(
                    "target basic block {target} out of bounds for {num_blocks} blocks"
                ));
            }
            Ok(())
        };
        let check_normal_edge = |src_cleanup: bool, target: u32| -> Result<(), String> {
            check_block(target)?;
            if blocks[target as usize].cleanup != src_cleanup {
                return Err(format!(
                    "normal control-flow edge crosses cleanup boundary to bb{target}"
                ));
            }
            Ok(())
        };
        let check_unwind = |unwind: UnwindAction| -> Result<(), String> {
            if let UnwindAction::Cleanup { block: tgt } = unwind {
                check_block(tgt)?;
                if !blocks[tgt as usize].cleanup {
                    return Err(format!(
                        "UnwindAction::Cleanup target bb{tgt} is not a cleanup block"
                    ));
                }
            }
            Ok(())
        };
        let check_statement =
            |stmt: &Statement| -> Result<(), String> {
                match stmt {
                    Statement::Assign { local, value } => {
                        let dst_ty = check_local(&local_tys, *local, "assignment")?.clone();
                        check_rvalue(&local_tys, &dst_ty, value)?;
                        if matches!(value, Rvalue::FakeAddressOf { .. })
                            && !fake_meta_locals.contains(&(*local as usize))
                        {
                            return Err(format!(
                                "Rvalue::FakeAddressOf destination _{local} must be a non-argument \
                                 *const temporary read exclusively by UnOp::PtrMetadata"
                            ));
                        }
                    }
                    Statement::AssignPlace { place, value } => {
                        if matches!(value, Rvalue::FakeAddressOf { .. }) {
                            return Err(
                                "Rvalue::FakeAddressOf destination must be an unprojected local"
                                    .into(),
                            );
                        }
                        // Keep the backing slice fixed across calls. Only
                        // the counters and the bytes behind it can change.
                        if mode == AliasingMode::NoAliasingV2
                            && local_tys.get(place.local as usize)
                                .is_some_and(Ty::is_byte_view_ref_v2)
                            && matches!(place.projection.as_slice(),
                                [PlaceElem::Deref]
                                | [PlaceElem::Deref, PlaceElem::Field { index: 0, .. }, ..])
                        {
                            return Err("cannot replace a borrowed byte view or its slice".into());
                        }
                        let require_mut_deref =
                            matches!(place.projection.first(), Some(PlaceElem::Deref));
                        let dst_ty = check_place(
                            &local_tys,
                            place,
                            "assignment",
                            false,
                            require_mut_deref,
                            true,
                        )?;
                        check_rvalue(&local_tys, &dst_ty, value)?;
                    }
                    Statement::StorageLive { local } => {
                        check_local(&local_tys, *local, "storage annotation")?;
                    }
                    Statement::StorageDead { local } => {
                        // `rustc_const_eval`'s `storage_dead` asserts
                        // `local != mir::RETURN_PLACE` ("Cannot make return
                        // place dead"), and `Trusted.MirSemantics` faults with
                        // `.unsupported` on `StorageDead(0)` in
                        // `evalStatement`.
                        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/stack.rs#L582-L590
                        if *local == 0 {
                            return Err("StorageDead on return place _0 is unsupported".into());
                        }
                        check_local(&local_tys, *local, "storage annotation")?;
                    }
                    Statement::PlaceMention { local } => {
                        let local_ty = check_local(&local_tys, *local, "place mention")?;
                        check_place_mention(local_ty)?;
                    }
                    // `Trusted.MirSemantics.evalStatementV2` reads the place
                    // without moving, so admit exactly the places a copy
                    // operand may read. An unprojected mention is
                    // `Statement::PlaceMention` instead.
                    Statement::PlaceMentionPlace { place } => {
                        if place.projection.is_empty() {
                            return Err("PlaceMentionPlace requires a projected place".into());
                        }
                        check_place(
                            &local_tys,
                            place,
                            "operand",
                            false,
                            false,
                            promoted_locals.contains(&place.local),
                        )?;
                    }
                    Statement::IntrinsicAssume { cond } => {
                        let cond_ty = check_operand(&local_tys, cond)?;
                        if cond_ty != Ty::Bool {
                            return Err(format!(
                                "IntrinsicAssume condition must be bool, got {cond_ty:?}"
                            ));
                        }
                    }
                    Statement::IntrinsicCopyNonoverlapping {
                        elem,
                        src,
                        dst,
                        count,
                    } => {
                        let src_ty = check_operand(&local_tys, src)?;
                        let dst_ty = check_operand(&local_tys, dst)?;
                        let count_ty = check_operand(&local_tys, count)?;
                        let usize_ty = Ty::Int(IntTy {
                            width: IntWidth::Isize,
                            signed: false,
                        });
                        match (&src_ty, &dst_ty) {
                            (
                                Ty::RawPtr {
                                    mutability: Mutability::Shared,
                                    pointee: s_pt,
                                },
                                Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: d_pt,
                                },
                            ) if **s_pt == *elem
                                && **d_pt == *elem
                                && elem.is_sized()
                                && elem.is_supported_v2_pointee()
                                && count_ty == usize_ty => {}
                            _ => {
                                return Err(format!(
                                    "invalid IntrinsicCopyNonoverlapping operand types: \
                                     elem={elem:?}, src={src_ty:?}, dst={dst_ty:?}, \
                                     count={count_ty:?}"
                                ));
                            }
                        }
                    }
                    Statement::SetDiscriminant { place, variant_idx } => {
                        let dst_ty = if place.projection.is_empty() {
                            check_local(&local_tys, place.local, "SetDiscriminant")?.clone()
                        } else {
                            let require_mut_deref =
                                matches!(place.projection.first(), Some(PlaceElem::Deref));
                            check_place(
                                &local_tys,
                                place,
                                "assignment",
                                false,
                                require_mut_deref,
                                true,
                            )?
                        };
                        match &dst_ty {
                            Ty::Enum(ety) => {
                                if *variant_idx >= ety.discriminants().len() {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for enum with {} variants",
                                        ety.discriminants().len()
                                    ));
                                }
                            }
                            Ty::Ordering => {
                                if *variant_idx >= 3 {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for Ordering"
                                    ));
                                }
                            }
                            Ty::Option { elem } => {
                                if *variant_idx >= 2 {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for Option"
                                    ));
                                }
                                match elem.as_ref() {
                                    Ty::Ref { .. } => {
                                        if !place.projection.is_empty() {
                                            return Err(format!(
                                                "SetDiscriminant on projected non-addressable \
                                                 Option<&T> place is unsupported: {place:?}"
                                            ));
                                        }
                                    }
                                    Ty::Vec { elem: vec_elem } => {
                                        if vec_elem.v2_layout().is_none_or(|(sz, _)| sz == 0) {
                                            return Err(format!(
                                                "SetDiscriminant on Option<Vec<ZST>> is \
                                                 unsupported: {dst_ty:?}"
                                            ));
                                        }
                                    }
                                    _ => {
                                        if dst_ty.v2_layout().is_none() {
                                            return Err(format!(
                                                "SetDiscriminant on Option without Profile v2 \
                                                 layout is unsupported: {dst_ty:?}"
                                            ));
                                        }
                                    }
                                }
                            }
                            Ty::AdtEnum(aty) => {
                                if *variant_idx >= aty.variants().len() {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for payload enum with {} variants",
                                        aty.variants().len()
                                    ));
                                }
                            }
                            Ty::RecAdt { defn, .. } => match defn.as_ref() {
                                Ty::AdtEnum(aty) => {
                                    if *variant_idx >= aty.variants().len() {
                                        return Err(format!(
                                            "SetDiscriminant variant index {variant_idx} out of \
                                             bounds for recursive payload enum with {} variants",
                                            aty.variants().len()
                                        ));
                                    }
                                }
                                _ => {
                                    return Err(format!(
                                        "SetDiscriminant on non-enum recursive ADT is \
                                         unsupported: {dst_ty:?}"
                                    ));
                                }
                            },
                            _ => {
                                return Err(format!(
                                    "SetDiscriminant on non-enum type is unsupported: {dst_ty:?}"
                                ));
                            }
                        }
                    }
                    Statement::Nop => {}
                }
                Ok(())
            };
        let check_terminator = |block: &Block| -> Result<(), String> {
            match &block.terminator {
                Terminator::Goto { block: tgt } => check_normal_edge(block.cleanup, *tgt)?,
                Terminator::SwitchInt { operand, targets, otherwise } => {
                    let discr_ty = check_operand(&local_tys, operand)?;
                    check_switch_targets(&discr_ty, targets)?;
                    for &(_, target) in targets {
                        check_normal_edge(block.cleanup, target)?;
                    }
                    check_normal_edge(block.cleanup, *otherwise)?;
                }
                Terminator::Assert { cond, target, unwind, .. } => {
                    let cond_ty = check_operand(&local_tys, cond)?;
                    if cond_ty != Ty::Bool {
                        return Err(format!("Assert condition must be bool, got {cond_ty:?}"));
                    }
                    check_normal_edge(block.cleanup, *target)?;
                    check_unwind(*unwind)?;
                }
                Terminator::CoreCall { op, args, dst, target, unwind } => {
                    if !dst.projection.is_empty() {
                        return Err("CoreCall destination must be an unprojected local".into());
                    }
                    let dst_ty =
                        check_local(&local_tys, dst.local, "core call destination")?.clone();
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                    let isize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
                    if mode == AliasingMode::NoAliasingV2
                        && arg_tys.iter().any(Ty::is_byte_view_ref_v2)
                        && !matches!((op, arg_tys.as_slice()),
                            (CoreCallOp::RangeKeyBound { .. }, [keys]) if keys.is_entry_view_v2())
                        && !matches!((op, arg_tys.as_slice()),
                            (CoreCallOp::VecIndex | CoreCallOp::VecIndexRange,
                                [Ty::Ref { mutability: Mutability::Shared, pointee }, _])
                            | (CoreCallOp::VecDeref,
                                [Ty::Ref { mutability: Mutability::Shared, pointee }])
                            if matches!(&**pointee, Ty::Vec { elem } if elem.is_borrowing_vec_element()))
                        && !matches!((op, arg_tys.as_slice()),
                            (CoreCallOp::VecLen,
                                [Ty::Ref { mutability: Mutability::Shared, pointee }])
                            | (CoreCallOp::VecPush,
                                [Ty::Ref { mutability: Mutability::Mut, pointee }, _])
                            if matches!(&**pointee, Ty::Vec { elem } if elem.is_borrowing_vec_element()))
                    {
                        return Err("core call cannot take a borrowed byte view".into());
                    }
                    // `get_unchecked(&self, index: I) -> &I::Output` takes and
                    // returns shared integer slices; a `&mut [Int]` receiver
                    // reaches the call through a shared reborrow.
                    match (op, arg_tys.as_slice()) {
                        (CoreCallOp::SliceLen, [Ty::Ref { pointee, .. }])
                            if matches!(
                                &**pointee,
                                Ty::Slice { elem: e } if e.is_sized_no_ref() || e.is_owned_data()
                            ) && dst_ty == usize_ty => {}
                        (CoreCallOp::SliceLen, [Ty::RawPtr { pointee, .. }])
                            if matches!(
                                &**pointee,
                                Ty::Slice { elem: e } if e.is_supported_v2_pointee()
                            ) && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::SliceAsPtr { elem },
                            [Ty::Ref {
                                mutability: Mutability::Shared,
                                pointee,
                            }],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(elem.clone()),
                                } => {}
                        (
                            CoreCallOp::SliceAsMutPtr { elem },
                            [Ty::Ref {
                                mutability: Mutability::Mut,
                                pointee,
                            }],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(elem.clone()),
                                } => {}
                        (
                            CoreCallOp::SliceFromRawParts { elem },
                            [Ty::RawPtr {
                                mutability: Mutability::Shared,
                                pointee,
                            }, len_ty],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && **pointee == *elem
                            && *len_ty == usize_ty
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::SliceFromRawPartsMut { elem },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee,
                            }, len_ty],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && **pointee == *elem
                            && *len_ty == usize_ty
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::SliceGetUncheckedRangeTo,
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::RangeTo { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if matches!(&**e, Ty::Int(_)))
                            && *in_mut == Mutability::Shared
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt } if dst_pt == pointee) =>
                            {}
                        (
                            CoreCallOp::SliceGetUncheckedRangeFrom,
                            [
                                Ty::Ref { mutability: in_mut, pointee },
                                Ty::RangeFrom { elem: idx_ty },
                            ],
                        ) if **idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if matches!(&**e, Ty::Int(_)))
                            && *in_mut == Mutability::Shared
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt } if dst_pt == pointee) =>
                            {}
                        (
                            CoreCallOp::SliceGetUncheckedRange,
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::Range { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if matches!(&**e, Ty::Int(_)))
                            && *in_mut == Mutability::Shared
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt } if dst_pt == pointee) =>
                            {}
                        (
                            CoreCallOp::SliceGetUncheckedIndex,
                            [Ty::Ref { mutability: in_mut, pointee }, idx_ty],
                        ) if *idx_ty == usize_ty
                            && matches!(
                                &**pointee,
                                Ty::Slice { elem: e }
                                    if (e.is_sized_no_ref() || e.is_owned_data())
                                        && dst_ty
                                            == Ty::Ref {
                                                mutability: *in_mut,
                                                pointee: e.clone(),
                                            }
                            ) => {}
                        (
                            CoreCallOp::PtrAdd { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && *count_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrOffset { mutability, pointee }
                            | CoreCallOp::PtrWrappingOffset { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && *count_ty == isize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrSub { mutability, pointee }
                            | CoreCallOp::PtrWrappingAdd { mutability, pointee }
                            | CoreCallOp::PtrWrappingSub { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && *count_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrByteOffset { mutability, pointee }
                            | CoreCallOp::PtrWrappingByteOffset { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && (pointee.is_sized()
                                || matches!(pointee, Ty::Slice { .. } | Ty::Str))
                            && *count_ty == isize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrByteAdd { mutability, pointee }
                            | CoreCallOp::PtrByteSub { mutability, pointee }
                            | CoreCallOp::PtrWrappingByteAdd { mutability, pointee }
                            | CoreCallOp::PtrWrappingByteSub { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && (pointee.is_sized()
                                || matches!(pointee, Ty::Slice { .. } | Ty::Str))
                            && *count_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrIsNull { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && (pointee.is_supported_v2_pointee()
                                || matches!(
                                    pointee,
                                    Ty::Slice { elem } if elem.is_sized_no_ref()
                                ))
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::PtrNull { mutability, pointee },
                            [],
                        ) if pointee.is_sized()
                            && pointee.is_supported_v2_pointee()
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrSliceFromRawParts { mutability, elem },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, len_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *elem
                            && elem.is_sized_no_ref()
                            && *len_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::PtrIsAligned { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && pointee.is_supported_v2_pointee()
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::PtrAlignOffset { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, align_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && pointee.is_supported_v2_pointee()
                            && *align_ty == usize_ty
                            && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::PtrReadUnaligned { mutability, ty },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && **arg_pt == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == *ty => {}
                        (
                            CoreCallOp::PtrWriteUnaligned { ty },
                            [Ty::RawPtr { mutability: Mutability::Mut, pointee: arg_pt }, val_ty],
                        ) if **arg_pt == *ty
                            && *val_ty == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopyNonoverlapping { src_mutability, elem },
                            [
                                Ty::RawPtr { mutability: s_mut, pointee: s_pt },
                                Ty::RawPtr { mutability: Mutability::Mut, pointee: d_pt },
                                count_ty,
                            ],
                        ) if s_mut == src_mutability
                            && **s_pt == *elem
                            && **d_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopyFromNonoverlapping { elem },
                            [
                                Ty::RawPtr { mutability: Mutability::Mut, pointee: d_pt },
                                Ty::RawPtr { mutability: Mutability::Shared, pointee: s_pt },
                                count_ty,
                            ],
                        ) if **d_pt == *elem
                            && **s_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrRead { mutability, ty },
                            [Ty::RawPtr {
                                mutability: arg_mut,
                                pointee: arg_pt,
                            }],
                        ) if arg_mut == mutability
                            && **arg_pt == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == *ty => {}
                        (
                            CoreCallOp::PtrWrite { ty },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: arg_pt,
                            }, val_ty],
                        ) if **arg_pt == *ty
                            && *val_ty == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopy {
                                src_mutability,
                                elem,
                            },
                            [Ty::RawPtr {
                                mutability: s_mut,
                                pointee: s_pt,
                            }, Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: d_pt,
                            }, count_ty],
                        ) if s_mut == src_mutability
                            && **s_pt == *elem
                            && **d_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopyFrom { elem },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: d_pt,
                            }, Ty::RawPtr {
                                mutability: Mutability::Shared,
                                pointee: s_pt,
                            }, count_ty],
                        ) if **d_pt == *elem
                            && **s_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrSwap { ty },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: x_pt,
                            }, Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: y_pt,
                            }],
                        ) if **x_pt == *ty
                            && **y_pt == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == Ty::Unit => {}
                        // `NonNull::new_unchecked(ptr: *mut T) -> NonNull<T>`
                        // on the `*mut T` model of `NonNull<T>`, for the
                        // pointees `ptrIsNull` admits.
                        (
                            CoreCallOp::NonNullNewUnchecked { pointee },
                            [Ty::RawPtr { mutability: Mutability::Mut, pointee: arg_pt }],
                        ) if **arg_pt == *pointee
                            && (pointee.is_supported_v2_pointee()
                                || matches!(
                                    pointee,
                                    Ty::Slice { elem } if elem.is_sized_no_ref()
                                )
                                || matches!(pointee, Ty::Str))
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (CoreCallOp::UsizeUncheckedSub, [l_ty, r_ty])
                            if *l_ty == usize_ty && *r_ty == usize_ty && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::IntToLeBytes { int_ty }
                            | CoreCallOp::IntToBeBytes { int_ty }
                            | CoreCallOp::IntToNeBytes { int_ty },
                            [arg_ty],
                        ) if *arg_ty == Ty::Int(*int_ty)
                            && dst_ty
                                == Ty::Array {
                                    elem: Box::new(Ty::Int(IntTy {
                                        width: IntWidth::I8,
                                        signed: false,
                                    })),
                                    len: (int_ty.width.bits() / 8) as usize,
                                } => {}
                        (
                            CoreCallOp::IntFromLeBytes { int_ty }
                            | CoreCallOp::IntFromBeBytes { int_ty }
                            | CoreCallOp::IntFromNeBytes { int_ty },
                            [arg_ty],
                        ) if *arg_ty
                            == Ty::Array {
                                elem: Box::new(Ty::Int(IntTy {
                                    width: IntWidth::I8,
                                    signed: false,
                                })),
                                len: (int_ty.width.bits() / 8) as usize,
                            }
                            && dst_ty == Ty::Int(*int_ty) => {}
                        (
                            op @ (CoreCallOp::SliceIter
                            | CoreCallOp::VecIntoIter
                            | CoreCallOp::VecCollectOwned
                            | CoreCallOp::VecIntoIterNext
                            | CoreCallOp::SliceTake
                            | CoreCallOp::SliceTakeWhile
                            | CoreCallOp::SliceMap
                            | CoreCallOp::SliceWindows
                            | CoreCallOp::SliceChunksExact
                            | CoreCallOp::SliceEnumerate
                            | CoreCallOp::SliceZip
                            | CoreCallOp::SliceIntoIter
                            | CoreCallOp::SliceNext),
                            args,
                        ) if slice_iterator_signature(mode, op, args, &dst_ty) => {}
                        (CoreCallOp::Iterator { op }, args)
                            if mode == AliasingMode::NoAliasingV2 && op.signature(args, &dst_ty) => {}
                        (
                            CoreCallOp::RangeIsEmpty,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_half_open_usize_range()
                            && dst_ty == Ty::Bool => {}
                        (CoreCallOp::OptionOrRange, [a, b])
                            if mode != AliasingMode::ConcurrentV2
                                && a == b
                                && *a == dst_ty
                                && option_unwrap_input(
                                    a,
                                    &Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: Box::new(Ty::Range {
                                            elem: Box::new(usize_ty.clone()),
                                        }),
                                    },
                                ) => {}
                        (
                            CoreCallOp::RangeLen | CoreCallOp::RangeClone,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_half_open_usize_range()
                            && match op {
                                CoreCallOp::RangeLen => dst_ty == usize_ty,
                                _ => dst_ty == **pointee,
                            } => {}
                        (CoreCallOp::RangeInclusiveNew, [start, end])
                            if start == end
                                && range_op_index(mode, &dst_ty) == Some(start)
                                && dst_ty.inclusive_range_index().is_some() => {}
                        (CoreCallOp::RangeRev, [range])
                            if range_op_index(mode, range).is_some()
                                && range.range_index().is_some()
                                && (mode != AliasingMode::TreeBorrowsV3
                                    || dst_ty.is_reverse_usize())
                                && matches!(&dst_ty, Ty::Struct(s) if s.is_synthetic() && s.fields() == [range.clone()]) =>
                            {}
                        (CoreCallOp::ResultMapSome, [src])
                            if mode != AliasingMode::ConcurrentV2
                                && src.is_owned_data()
                                && matches!((src.adt_result_payloads(), dst_ty.adt_result_payloads()),
                                    (Some((x, e)), Some((opt, err))) if x.is_leaf_cursor()
                                        && e == err && opt.adt_option_payload() == Some(x)) => {}
                        (CoreCallOp::BoolThenSome, [Ty::Bool, arg])
                            if *arg == usize_ty
                                && mode != AliasingMode::ConcurrentV2
                                && dst_ty == Ty::Option { elem: Box::new(usize_ty.clone()) } => {}
                        (CoreCallOp::RangeIntoIter, [iter])
                            if *iter == dst_ty
                                && range_op_index(mode, iter).is_some()
                                && (mode != AliasingMode::TreeBorrowsV3
                                    || iter.is_half_open_usize_range()
                                    || iter.is_reverse_usize()) => {}
                        (
                            CoreCallOp::RangeNext,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if range_op_index(mode, pointee).is_some_and(
                            |index| matches!(&dst_ty, Ty::Option { elem } if **elem == *index),
                        ) && (mode != AliasingMode::TreeBorrowsV3
                            || pointee.is_half_open_usize_range()
                            || pointee.is_reverse_usize()) => {}
                        (CoreCallOp::IntFrom { src, dst }, [arg_ty])
                            if src.lossless_from_admitted(*dst)
                                && *arg_ty == Ty::Int(*src)
                                && dst_ty == Ty::Int(*dst) => {}
                        // `Trusted.MirSemantics.execIntTryFrom`: the
                        // result is `Result<dst, TryFromIntError>`.
                        (CoreCallOp::IntTryFrom { src, dst }, [arg_ty])
                            if src.checked_try_from_admitted(*dst)
                                && *arg_ty == Ty::Int(*src)
                                && dst_ty.adt_result_payloads().is_some_and(|(ok, err)| {
                                    *ok == Ty::Int(*dst) && err.is_try_from_int_error()
                                }) => {}
                        // `Trusted.MirSemantics.execSliceChunkCall` and
                        // `execSliceToArrayCall`: a shared slice of sized
                        // ref-free elements, and a chunk type `[elem; len]`
                        // whose `rustc` layout fits in `isize`.
                        (
                            CoreCallOp::SliceFirstChunk { elem, len }
                            | CoreCallOp::SliceLastChunk { elem, len }
                            | CoreCallOp::ArrayRefTryFromSlice { elem, len }
                            | CoreCallOp::ArrayTryFromSlice { elem, len },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if elem.is_sized_no_ref()
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && slice_to_array_dst_admitted(op, elem, *len, &dst_ty) => {}
                        // `as_chunks` and `as_chunks_mut` also split a slice
                        // of plain-data arrays.
                        (
                            CoreCallOp::SliceAsChunks { elem, len },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        )
                        | (
                            CoreCallOp::SliceAsChunksMut { elem, len },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if slice_as_chunks_elem_admitted(elem)
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && slice_to_array_dst_admitted(op, elem, *len, &dst_ty) => {}
                        (
                            CoreCallOp::SliceCopyFromSlice { elem },
                            [
                                Ty::Ref { mutability: Mutability::Mut, pointee: dst },
                                Ty::Ref { mutability: Mutability::Shared, pointee: src },
                            ],
                        ) if elem.is_sized_no_ref()
                            && (mode != AliasingMode::TreeBorrowsV3
                                || matches!(elem, Ty::Int(_)))
                            && dst == src
                            && matches!(&**dst, Ty::Slice { elem: e } if **e == *elem)
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::SliceCopyWithin { elem },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, range, offset],
                        ) if (mode == AliasingMode::TreeBorrowsV3
                            || (mode == AliasingMode::NoAliasingV2 && elem.is_byte()))
                            && matches!(elem, Ty::Int(_))
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && matches!(range, Ty::Range { elem: i } if **i == usize_ty)
                            && *offset == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::SliceGetRange { elem },
                            [recv @ Ty::Ref { mutability: Mutability::Shared, pointee }, range],
                        ) if matches!(elem, Ty::Int(_))
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && matches!(range, Ty::Range { elem: i } if **i == usize_ty)
                            && match mode {
                                AliasingMode::TreeBorrowsV3 => {
                                    dst_ty.adt_option_payload() == Some(recv)
                                }
                                AliasingMode::NoAliasingV2 => {
                                    elem.is_byte()
                                        && matches!(&dst_ty, Ty::Option { elem } if &**elem == recv)
                                }
                                AliasingMode::ConcurrentV2 => false,
                            } => {}
                        (
                            CoreCallOp::SliceLast { elem } | CoreCallOp::SliceGet { elem },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, rest @ ..],
                        ) if (mode == AliasingMode::TreeBorrowsV3 && *elem == usize_ty
                            || mode != AliasingMode::ConcurrentV2
                                && (elem.is_shared_record() || elem.is_path_element()))
                            && match op {
                                CoreCallOp::SliceLast { .. } => rest.is_empty(),
                                _ => {
                                    matches!(rest, [idx] if *idx == usize_ty)
                                        && (*elem == usize_ty || elem.is_half_open_usize_range())
                                }
                            }
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && matches!(dst_ty.adt_option_payload(),
                                Some(Ty::Ref { mutability: Mutability::Shared, pointee })
                                    if **pointee == *elem) => {}
                        (
                            CoreCallOp::SliceSortByKey { path },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode == AliasingMode::NoAliasingV2
                            && matches!(&**pointee, Ty::Slice { elem }
                                if matches!(elem.struct_field_at(path), Some(Ty::Int(_))))
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::SliceLast { elem } | CoreCallOp::SliceGet { elem },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, rest @ ..],
                        ) if (elem.is_sized_no_ref()
                            || mode == AliasingMode::NoAliasingV2
                                && (elem.is_half_open_usize_range()
                                    || matches!(op, CoreCallOp::SliceLast { .. })
                                        && (elem.is_shared_record()
                                            || elem.is_path_element())))
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && match op {
                                CoreCallOp::SliceLast { .. } => rest.is_empty(),
                                _ => matches!(rest, [idx] if *idx == usize_ty),
                            }
                            && dst_ty
                                == Ty::Option {
                                    elem: Box::new(Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::ArrayEq { elem, len },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if elem.is_array_eq_elem_supported()
                            && **pt1 == (Ty::Array { elem: Box::new(elem.clone()), len: *len })
                            && **pt2 == (Ty::Array { elem: Box::new(elem.clone()), len: *len })
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::SliceIndexRange { mutability, elem },
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::Range { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && (elem.is_sized_no_ref()
                                || (elem.is_shared_record()
                                    && *mutability == Mutability::Shared
                                    && matches!(&**pointee, Ty::Slice { .. })))
                            && (matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                                || matches!(
                                    &**pointee,
                                    Ty::Array { elem: e, .. }
                                        if **e == *elem
                                            && pointee.is_supported_v2_pointee()
                                            && fits_isize(pointee)
                                ))
                            && *in_mut == *mutability
                            && dst_ty
                                == Ty::Ref {
                                    mutability: *mutability,
                                    pointee: Box::new(Ty::Slice { elem: Box::new(elem.clone()) }),
                                } => {}
                        (
                            CoreCallOp::SliceIndexRangeFrom { mutability, elem },
                            [
                                Ty::Ref { mutability: in_mut, pointee },
                                Ty::RangeFrom { elem: idx_ty },
                            ],
                        )
                        | (
                            CoreCallOp::SliceIndexRangeTo { mutability, elem },
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::RangeTo { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && (elem.is_sized_no_ref()
                                || (elem.is_shared_record()
                                    && *mutability == Mutability::Shared
                                    && matches!(&**pointee, Ty::Slice { .. })))
                            && (matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                                || matches!(
                                    &**pointee,
                                    Ty::Array { elem: e, .. }
                                        if **e == *elem
                                            && pointee.is_supported_v2_pointee()
                                            && fits_isize(pointee)
                                ))
                            && *in_mut == *mutability
                            && dst_ty
                                == Ty::Ref {
                                    mutability: *mutability,
                                    pointee: Box::new(Ty::Slice { elem: Box::new(elem.clone()) }),
                                } => {}
                        (CoreCallOp::SliceIsEmpty { elem }, [Ty::Ref { pointee, .. }])
                            if elem.is_sized_no_ref()
                                && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                                && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::SliceSplitAt { mutability, elem },
                            [input @ Ty::Ref { mutability: in_mut, pointee }, mid_ty],
                        ) if *mid_ty == usize_ty
                            && (elem.is_sized_no_ref() || elem.is_owned_data())
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && *in_mut == *mutability
                            // Tree Borrows gives shared byte pairs a
                            // layout so they can also be Vec elements.
                            && (matches!(&dst_ty, Ty::Tuple { fields }
                                if matches!(fields.as_slice(), [a, b] if a == input && b == input))
                                || (mode == AliasingMode::TreeBorrowsV3
                                    && *mutability == Mutability::Shared
                                    && elem.is_byte()
                                    && dst_ty.is_byte_pair())) => {}
                        (
                            CoreCallOp::NumIsMultipleOf(ity)
                            | CoreCallOp::NumNextMultipleOf(ity)
                            | CoreCallOp::NumDivCeil(ity)
                            | CoreCallOp::NumMidpoint(ity),
                            [l_ty, r_ty],
                        ) if !ity.signed
                            && *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty
                                == if matches!(op, CoreCallOp::NumIsMultipleOf(_)) {
                                    Ty::Bool
                                } else {
                                    Ty::Int(*ity)
                                } => {}
                        (
                            CoreCallOp::NumCheckedAdd(ity)
                            | CoreCallOp::NumCheckedMul(ity)
                            | CoreCallOp::NumCheckedSub(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty == Ty::Option { elem: Box::new(Ty::Int(*ity)) } => {}
                        (CoreCallOp::NumCheckedShl(ity), [l_ty, r_ty])
                            if *l_ty == Ty::Int(*ity)
                                && *r_ty
                                    == Ty::Int(IntTy { width: IntWidth::I32, signed: false })
                                && dst_ty == Ty::Option { elem: Box::new(Ty::Int(*ity)) } => {}
                        (
                            CoreCallOp::NumSaturatingAdd(ity)
                            | CoreCallOp::NumSaturatingSub(ity)
                            | CoreCallOp::NumSaturatingMul(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty == Ty::Int(*ity) => {}
                        (
                            CoreCallOp::NumWrappingShl(ity)
                            | CoreCallOp::NumWrappingShr(ity)
                            | CoreCallOp::NumRotateLeft(ity)
                            | CoreCallOp::NumRotateRight(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(IntTy { width: IntWidth::I32, signed: false })
                            && dst_ty == Ty::Int(*ity) => {}
                        (
                            CoreCallOp::NumLeadingZeros(ity)
                            | CoreCallOp::NumCountOnes(ity)
                            | CoreCallOp::NumTrailingZeros(ity)
                            | CoreCallOp::NumCountZeros(ity),
                            [l_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && dst_ty == Ty::Int(IntTy { width: IntWidth::I32, signed: false }) => {
                        }
                        (
                            CoreCallOp::NumSwapBytes(ity)
                            | CoreCallOp::NumReverseBits(ity)
                            | CoreCallOp::NumToLe(ity)
                            | CoreCallOp::NumFromLe(ity)
                            | CoreCallOp::NumToBe(ity)
                            | CoreCallOp::NumFromBe(ity),
                            [l_ty],
                        ) if *l_ty == Ty::Int(*ity) && dst_ty == Ty::Int(*ity) => {}
                        (CoreCallOp::NumNextPowerOfTwo(ity), [l_ty])
                            if !ity.signed && *l_ty == Ty::Int(*ity) && dst_ty == Ty::Int(*ity) => {
                        }
                        (CoreCallOp::NumIsPowerOfTwo(ity), [l_ty])
                            if !ity.signed && *l_ty == Ty::Int(*ity) && dst_ty == Ty::Bool => {}
                        (CoreCallOp::NonZeroGet(ity), [nz_ty])
                            if *nz_ty == Ty::NonZero(*ity) && dst_ty == Ty::Int(*ity) => {}
                        (CoreCallOp::NonZeroNew(ity), [v_ty])
                            if *v_ty == Ty::Int(*ity)
                                && dst_ty.adt_option_payload() == Some(&Ty::NonZero(*ity)) => {}
                        (CoreCallOp::NonZeroNewUnchecked(ity), [v_ty])
                            if *v_ty == Ty::Int(*ity) && dst_ty == Ty::NonZero(*ity) => {}
                        (
                            CoreCallOp::NumOverflowingAdd(ity)
                            | CoreCallOp::NumOverflowingSub(ity)
                            | CoreCallOp::NumOverflowingMul(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty == Ty::OverflowPair(*ity) => {}
                        (CoreCallOp::CmpMin(ity) | CoreCallOp::CmpMax(ity), [l_ty, r_ty])
                            if *l_ty == Ty::Int(*ity)
                                && *r_ty == Ty::Int(*ity)
                                && dst_ty == Ty::Int(*ity) => {}
                        (CoreCallOp::CmpClamp(ity), [v_ty, lo_ty, hi_ty])
                            if *v_ty == Ty::Int(*ity)
                                && *lo_ty == Ty::Int(*ity)
                                && *hi_ty == Ty::Int(*ity)
                                && dst_ty == Ty::Int(*ity) => {}
                        // `mem::replace` of plain sized data or of owned
                        // data, such as a payload enum or an `Option` that
                        // owns `Vec`/`Box` buffers
                        // (`Trusted.MirSemantics.execMemReplace`); its
                        // operands are checked below.
                        (
                            CoreCallOp::MemReplace { ty },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, src_ty],
                        ) if (ty.is_sized_no_ref() || ty.is_owned_data())
                            && **pointee == *ty
                            && *src_ty == *ty
                            && dst_ty == *ty => {}
                        // `mem::swap` of plain sized data or of owned data
                        // (`Trusted.MirSemantics.execMemSwap`); its operands
                        // are checked below.
                        (
                            CoreCallOp::MemSwap { ty },
                            [
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: pt1,
                                },
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: pt2,
                                },
                            ],
                        ) if (ty.is_sized_no_ref() || ty.is_owned_data())
                            && **pt1 == *ty
                            && **pt2 == *ty
                            && dst_ty == Ty::Unit => {}
                        (CoreCallOp::MemSizeOf { ty }, [])
                            if ty.is_sized()
                                && ty.is_supported_v2_local()
                                && ty.v2_layout().is_some()
                                && dst_ty == usize_ty => {}
                        (CoreCallOp::MemZeroed { ty }, [])
                            if ty.is_sized()
                                && ty.is_supported_v2_local()
                                && !ty.has_heap_handle_v2()
                                && !matches!(ty, Ty::OverflowPair(_))
                                && ty.v2_layout().is_some()
                                && dst_ty == *ty => {}
                        (
                            CoreCallOp::MemSizeOfVal { pointee }
                            | CoreCallOp::MemAlignOfVal { pointee },
                            [Ty::Ref { mutability: Mutability::Shared, pointee: arg_pt }],
                        ) if **arg_pt == *pointee
                            && dst_ty == usize_ty
                            && (matches!(pointee, Ty::DynTrait { .. } | Ty::Str)
                                || matches!(
                                    pointee,
                                    Ty::Slice { elem }
                                        if elem.v2_layout().is_some()
                                            && (elem.is_sized_no_ref() || elem.is_owned_data())
                                )
                                || (pointee.is_sized()
                                    && (pointee.is_supported_v2_pointee()
                                        || pointee.is_owned_data())
                                    && pointee.v2_layout().is_some())) => {}
                        (
                            CoreCallOp::StrAsBytes,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if **pointee == Ty::Str
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(Ty::Int(IntTy {
                                            width: IntWidth::I8,
                                            signed: false,
                                        })),
                                    }),
                                } => {}
                        (CoreCallOp::X86Detect { .. }, []) if dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::FmtWriteStr,
                            [
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: fmt_pt,
                                },
                                Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: str_pt,
                                },
                            ],
                        ) if **fmt_pt == Ty::FmtFormatter
                            && **str_pt == Ty::Str
                            && dst_ty.adt_result_payloads().is_some_and(|(ok, err)| {
                                *ok == Ty::Unit
                                    && matches!(
                                        err,
                                        Ty::Struct(sty)
                                            if sty.fields().is_empty()
                                                && sty.layout().size() == 0
                                                && sty.layout().align_log2() == 0
                                    )
                            }) => {}
                        (op, args) if x86_signature(op, args, &dst_ty) => {}
                        (CoreCallOp::NeonDetect, []) if dst_ty == Ty::Bool => {}
                        (op, args) if neon_signature(op, args, &dst_ty) => {}
                        (CoreCallOp::SimdSplat { ty }, [arg_ty])
                            if matches!(
                                ty,
                                Ty::Simd { elem, lanes, align_log2 }
                                    if super::simd_admitted(*elem, *lanes, *align_log2)
                                        && *arg_ty == elem.to_ty()
                            ) && dst_ty == *ty => {}
                        (
                            CoreCallOp::SimdFromArray { ty },
                            [Ty::Array { elem: arg_elem, len: arg_len }],
                        ) if matches!(
                            ty,
                            Ty::Simd { elem, lanes, align_log2 }
                                if super::simd_admitted(*elem, *lanes, *align_log2)
                                    && **arg_elem == elem.to_ty()
                                    && *arg_len == *lanes
                        ) && dst_ty == *ty => {}
                        (CoreCallOp::SimdToArray { ty }, [arg_ty])
                            if matches!(
                                ty,
                                Ty::Simd { elem, lanes, align_log2 }
                                    if super::simd_admitted(*elem, *lanes, *align_log2)
                                        && *arg_ty == *ty
                                        && dst_ty
                                            == Ty::Array {
                                                elem: Box::new(elem.to_ty()),
                                                len: *lanes,
                                            }
                            ) => {}
                        // Lane-wise `core::intrinsics::simd` binary intrinsics
                        // over admitted integer-lane vectors
                        // (`Trusted.MirSemantics.execSimdLanewiseV2`): both
                        // operands have the vector type `ty`; a comparison
                        // returns an admitted integer mask vector with the
                        // same lane width and count, and every other
                        // intrinsic returns `ty`.
                        (op, [lhs_ty, rhs_ty])
                            if op.simd_lanewise().is_some_and(|(ty, is_cmp)| {
                                let Ty::Simd {
                                    elem: elem @ super::SimdElemTy::Int(ity),
                                    lanes,
                                    align_log2,
                                } = ty
                                else {
                                    return false;
                                };
                                let dst_ok = if is_cmp {
                                    matches!(
                                        &dst_ty,
                                        Ty::Simd {
                                            elem: mask_elem @ super::SimdElemTy::Int(mask_ity),
                                            lanes: mask_lanes,
                                            align_log2: mask_align,
                                        } if mask_ity.width == ity.width
                                            && mask_lanes == lanes
                                            && super::simd_admitted(
                                                *mask_elem,
                                                *mask_lanes,
                                                *mask_align,
                                            )
                                    )
                                } else {
                                    dst_ty == *ty
                                };
                                super::simd_admitted(*elem, *lanes, *align_log2)
                                    && *lhs_ty == *ty
                                    && *rhs_ty == *ty
                                    && dst_ok
                            }) => {}
                        (
                            CoreCallOp::PtrCast { mutability },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && matches!(
                                &dst_ty,
                                Ty::RawPtr {
                                    mutability: dst_mut,
                                    pointee: dst_pt,
                                } if dst_mut == mutability
                                    && match (&**arg_pt, &**dst_pt) {
                                        (Ty::Slice { elem: e1 }, Ty::Slice { elem: e2 }) => {
                                            e1.is_sized() && e1 == e2
                                        }
                                        (Ty::Str, Ty::Str) => true,
                                        (Ty::Slice { elem }, d) => elem.is_sized() && d.is_sized(),
                                        (Ty::Str, d) => d.is_sized(),
                                        (s, d) => s.is_sized() && d.is_sized(),
                                    }
                            ) => {}
                        (
                            CoreCallOp::OptionIsSome { inner } | CoreCallOp::OptionIsNone { inner },
                            [Ty::Ref { pointee, .. }],
                        ) if ((inner.is_sized_no_ref()
                            && inner.is_option_payload_supported_v2())
                            || (mode != AliasingMode::ConcurrentV2 && inner.is_byte_vec())
                            || (mode != AliasingMode::ConcurrentV2
                                && inner.is_pending_insert())
                            || pointee.is_ref_holder_v2())
                            && matches!(&**pointee, Ty::Option { elem } if **elem == *inner)
                            && dst_ty == Ty::Bool => {}
                        // An `Option<inner>` that is a payload enum
                        // (`Trusted.MirSemantics.adtOptionShapeV2`),
                        // excluding zero-sized `Option<!>` / `Option<Empty>`
                        // until `loadAdtRefVariantV2` accepts dangling ZSTs.
                        (
                            CoreCallOp::OptionIsSome { inner } | CoreCallOp::OptionIsNone { inner },
                            [Ty::Ref { pointee, .. }],
                        ) if pointee.adt_option_payload() == Some(inner)
                            && pointee.v2_layout().is_some_and(|(sz, _)| sz > 0)
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::OptionTake { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && (inner.is_path_position() || inner.is_leaf_run())
                            && pointee.adt_option_payload() == Some(inner)
                            && **pointee == dst_ty => {}
                        (
                            CoreCallOp::OptionTake { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if ((inner.is_sized_no_ref()
                            && inner.is_option_payload_supported_v2())
                            || (mode != AliasingMode::ConcurrentV2 && inner.is_byte_vec()))
                            && matches!(&**pointee, Ty::Option { elem } if **elem == *inner)
                            && dst_ty == Ty::Option { elem: Box::new(inner.clone()) } => {}
                        (
                            CoreCallOp::OptionBorrow { mutability, inner },
                            [Ty::Ref { mutability: m, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && mutability == m
                            && (inner.is_leaf_cursor()
                                || inner.is_path_position()
                                || (*m == Mutability::Shared
                                    && ((inner.is_lease_record()
                                        || inner.is_half_open_usize_range())
                                        || inner.is_leaf_run()))
                                || mode == AliasingMode::TreeBorrowsV3
                                    && (tb_option_data(inner)
                                        || (*m == Mutability::Shared
                                            && inner.byte_arc_record_offset().is_some()
                                            && pointee.byte_arc_option(true)
                                            && dst_ty.byte_arc_option(false))))
                            && tb_option_input(pointee, inner)
                            && pointee.v2_layout().is_some()
                            && tb_option_input(
                                &dst_ty,
                                &Ty::Ref { mutability: *m, pointee: Box::new(inner.clone()) },
                            ) => {}
                        (
                            CoreCallOp::OptionExpect {
                                inner: arg @ Ty::Ref { pointee: cursor, .. },
                            },
                            [opt, Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && (cursor.is_leaf_cursor()
                                || cursor.is_cursor()
                                || cursor.is_path_position()
                                || cursor.is_path_element())
                            && **pointee == Ty::Str
                            && dst_ty == *arg
                            && tb_option_input(opt, arg) => {}
                        (
                            CoreCallOp::OptionExpect { inner },
                            [opt, Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && inner.is_entry_v2()
                            && option_unwrap_input(opt, inner)
                            && **pointee == Ty::Str
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::OptionExpect { inner },
                            [opt, Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if inner.is_shared_bytes()
                            && **pointee == Ty::Str
                            && dst_ty == *inner
                            && match mode {
                                AliasingMode::NoAliasingV2 => {
                                    matches!(opt, Ty::Option { elem } if **elem == *inner)
                                }
                                AliasingMode::TreeBorrowsV3 => byte_slice_option(opt, inner),
                                AliasingMode::ConcurrentV2 => false,
                            } => {}
                        (
                            CoreCallOp::OptionExpect { inner },
                            [opt, Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if (mode == AliasingMode::TreeBorrowsV3
                            || (mode == AliasingMode::NoAliasingV2
                                && (inner.is_supported_v2_data()
                                    || inner.owned_lease_payload()
                                    || inner.is_range_pair())))
                            && **pointee == Ty::Str
                            && dst_ty == *inner
                            && tb_option_input(opt, inner)
                            && (tb_option_data(inner)
                                || inner.owned_lease_payload()
                                || matches!(inner, Ty::Ref { pointee, .. }
                                    if tb_option_data(pointee))
                                || opt.byte_arc_option(false)) => {}
                        (
                            CoreCallOp::OptionFallback { use_default: false },
                            [opt, fallback @ Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && &dst_ty == fallback
                            && (pointee.is_lease_record()
                                || mode == AliasingMode::TreeBorrowsV3
                                    && (tb_option_data(pointee) || opt.byte_arc_option(false)))
                            && tb_option_input(opt, fallback) => {}
                        (CoreCallOp::OptionFallback { use_default }, [opt, rest @ ..])
                            if mode != AliasingMode::ConcurrentV2
                                && opt.index_option_payload() == Some(&dst_ty)
                                && if *use_default {
                                    rest.is_empty()
                                } else {
                                    rest == std::slice::from_ref(&dst_ty)
                                } => {}
                        (CoreCallOp::OptionUnwrap { inner }, [opt_ty])
                            if option_unwrap_input(opt_ty, inner) && dst_ty == *inner => {}
                        (
                            CoreCallOp::PanicAbort,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if **pointee == Ty::Str && dst_ty == Ty::Never => {}

                        // `?` (`Trusted.MirSemantics.adtResultShapeV2`,
                        // `adtResultResidualV2`, `adtOptionResidualV2`, and
                        // `adtControlFlowV2`): `branch` maps a `Result` or
                        // `Option` to `ControlFlow<residual, T>`, and
                        // `from_residual` maps the residual back, with the
                        // same error type on both sides.
                        (CoreCallOp::TryBranchResult { ok, err }, [src_ty])
                            if src_ty.adt_result_payloads() == Some((ok, err))
                                && dst_ty.adt_control_flow_payloads().is_some_and(|(c, b)| {
                                    c == ok && b.adt_result_payloads() == Some((&Ty::Never, err))
                                }) => {}
                        (CoreCallOp::TryBranchOption { inner }, [src_ty])
                            if (*src_ty == Ty::Option { elem: Box::new(inner.clone()) }
                                || src_ty.adt_option_payload() == Some(inner))
                                && dst_ty.adt_control_flow_payloads().is_some_and(|(c, b)| {
                                    c == inner && b.adt_option_payload() == Some(&Ty::Never)
                                }) => {}
                        (CoreCallOp::FromResidualResult { ok, err }, [src_ty])
                            if src_ty.adt_result_payloads() == Some((&Ty::Never, err))
                                && dst_ty.adt_result_payloads() == Some((ok, err)) => {}
                        (CoreCallOp::FromResidualOption { inner }, [src_ty])
                            if src_ty.adt_option_payload() == Some(&Ty::Never)
                                && (dst_ty == Ty::Option { elem: Box::new(inner.clone()) }
                                    || dst_ty.adt_option_payload() == Some(inner)) => {}
                        (CoreCallOp::DefaultVal { ty }, [])
                            if (matches!(ty, Ty::Int(_) | Ty::Bool | Ty::Unit)
                                || mode != AliasingMode::ConcurrentV2 && ty.is_batch_default())
                                && dst_ty == *ty => {}
                        (
                            CoreCallOp::RefIntPartialEq {
                                int_ty: IntTy { width: IntWidth::I8, signed: false },
                                ..
                            },
                            [left, right],
                        ) if mode != AliasingMode::ConcurrentV2
                            && dst_ty == Ty::Bool
                            && left == right
                            && left.is_triple_byte_ref() => {}
                        (
                            CoreCallOp::RefIntPartialEq { int_ty, .. },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if matches!(
                            (&**pt1, &**pt2),
                            (
                                Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: inner1,
                                },
                                Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: inner2,
                                },
                            ) if **inner1 == Ty::Int(*int_ty) && **inner2 == Ty::Int(*int_ty)
                        ) && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::RefIntOrdCmp { int_ty },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if **pt1 == Ty::Int(*int_ty)
                            && **pt2 == Ty::Int(*int_ty)
                            && dst_ty == Ty::Ordering => {}
                        (CoreCallOp::ByteSliceCmp { op, by_ref }, [a, b])
                            if a == b
                                && (if *by_ref {
                                    matches!(a, Ty::Ref { mutability: Mutability::Shared, pointee }
                                        if pointee.is_shared_bytes())
                                } else {
                                    a.is_shared_bytes()
                                })
                                && match op {
                                    BinOp::Cmp => dst_ty == Ty::Ordering,
                                    BinOp::Eq
                                    | BinOp::Ne
                                    | BinOp::Lt
                                    | BinOp::Le
                                    | BinOp::Gt
                                    | BinOp::Ge => dst_ty == Ty::Bool,
                                    _ => false,
                                } => {}
                        (CoreCallOp::OrderingTest { op }, [Ty::Ordering])
                            if matches!(
                                op,
                                BinOp::Eq
                                    | BinOp::Ne
                                    | BinOp::Lt
                                    | BinOp::Le
                                    | BinOp::Gt
                                    | BinOp::Ge
                            ) && dst_ty == Ty::Bool => {}
                        (CoreCallOp::OrderingEq { .. }, [a, b])
                            if a == b
                                && matches!(a, Ty::Ref { mutability: Mutability::Shared, pointee }
                                    if **pointee == Ty::Ordering)
                                && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::SliceAsRefBytes,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_shared_bytes()
                            && dst_ty == **pointee => {}
                        (
                            CoreCallOp::ArrayAsSlice,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if matches!((&**pointee, &dst_ty),
                            (Ty::Array { elem, .. }, Ty::Ref { mutability: Mutability::Shared,
                                pointee: pt }) if matches!(&**pt, Ty::Slice { elem: e } if e == elem)
                        ) => {}
                        (
                            CoreCallOp::UnitPartialEq { .. },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if **pt1 == Ty::Unit && **pt2 == Ty::Unit && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::ScalarClone { ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if matches!(ty, Ty::Bool | Ty::Char | Ty::Int(_))
                            && **pointee == *ty
                            && dst_ty == *ty => {}
                        (CoreCallOp::UnsafeCellNew { inner }, [arg_ty])
                            if (mode == AliasingMode::TreeBorrowsV3
                                && *arg_ty == *inner
                                && is_transparent_1_wrapper(&dst_ty, inner))
                                || (mode == AliasingMode::ConcurrentV2
                                    && *arg_ty == *inner
                                    && dst_ty
                                        == Ty::UnsafeCell {
                                            inner: Box::new(inner.clone()),
                                        }) => {}
                        (
                            CoreCallOp::UnsafeCellGet { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if ((mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_1_wrapper(pointee, inner))
                            || (mode == AliasingMode::ConcurrentV2
                                && **pointee
                                    == Ty::UnsafeCell {
                                        inner: Box::new(inner.clone()),
                                    }))
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::UnsafeCellRawGet { inner },
                            [Ty::RawPtr { mutability: Mutability::Shared, pointee }],
                        ) if ((mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_1_wrapper(pointee, inner))
                            || (mode == AliasingMode::ConcurrentV2
                                && **pointee
                                    == Ty::UnsafeCell {
                                        inner: Box::new(inner.clone()),
                                    }))
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::UnsafeCellGetMut { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if ((mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_1_wrapper(pointee, inner))
                            || (mode == AliasingMode::ConcurrentV2
                                && **pointee
                                    == Ty::UnsafeCell {
                                        inner: Box::new(inner.clone()),
                                    }))
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (CoreCallOp::UnsafeCellIntoInner { inner }, [arg_ty])
                            if ((mode == AliasingMode::TreeBorrowsV3
                                && is_transparent_1_wrapper(arg_ty, inner))
                                || (mode == AliasingMode::ConcurrentV2
                                    && *arg_ty
                                        == Ty::UnsafeCell {
                                            inner: Box::new(inner.clone()),
                                        }))
                                && dst_ty == *inner => {}
                        (CoreCallOp::AtomicNew { inner }, [arg_ty])
                            if mode == AliasingMode::ConcurrentV2
                                && inner.is_atomic_elem_v2()
                                && *arg_ty == *inner
                                && dst_ty
                                    == Ty::Atomic {
                                        inner: Box::new(inner.clone()),
                                    } => {}
                        (
                            CoreCallOp::AtomicLoad { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::AtomicStore { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *val_ty == *inner
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::AtomicSwap { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *val_ty == *inner
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::AtomicCompareExchange { inner }
                            | CoreCallOp::AtomicCompareExchangeWeak { inner },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee },
                                cur_ty,
                                new_ty,
                                succ_ord,
                                fail_ord,
                            ],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *cur_ty == *inner
                            && *new_ty == *inner
                            && succ_ord.is_atomic_ordering_enum()
                            && fail_ord.is_atomic_ordering_enum()
                            && dst_ty.adt_result_payloads() == Some((inner, inner)) => {}
                        (
                            CoreCallOp::AtomicFetchAdd { inner }
                            | CoreCallOp::AtomicFetchSub { inner }
                            | CoreCallOp::AtomicFetchAnd { inner }
                            | CoreCallOp::AtomicFetchOr { inner }
                            | CoreCallOp::AtomicFetchXor { inner }
                            | CoreCallOp::AtomicFetchMax { inner }
                            | CoreCallOp::AtomicFetchMin { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && matches!(inner, Ty::Int(_))
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *val_ty == *inner
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::AtomicAsPtr { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::AtomicGetMut { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (CoreCallOp::AtomicIntoInner { inner }, [arg_ty])
                            if mode == AliasingMode::ConcurrentV2
                                && inner.is_atomic_elem_v2()
                                && *arg_ty == Ty::Atomic { inner: Box::new(inner.clone()) }
                                && dst_ty == *inner => {}
                        (CoreCallOp::AtomicFence | CoreCallOp::AtomicCompilerFence, [ord_ty])
                            if mode == AliasingMode::ConcurrentV2
                                && ord_ty.is_atomic_ordering_enum()
                                && dst_ty == Ty::Unit => {}
                        (CoreCallOp::SpinLoop, []) if dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::ResultIsOk { ok_ty, err_ty }
                            | CoreCallOp::ResultIsErr { ok_ty, err_ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if pointee.adt_result_payloads() == Some((ok_ty, err_ty))
                            && dst_ty == Ty::Bool => {}
                        // `Trusted.MirSemantics.execCoreContractOpOutcome`:
                        // the error is reference-free plain data, and the
                        // `Ok` payload is plain data or a shared reference to
                        // an array of plain data. The model does not run the
                        // `Debug` formatting of the error on the panic path,
                        // so the error must have the shape of one of the two
                        // error types the capture admits: a
                        // `core::num::TryFromIntError` (a struct of one
                        // fieldless enum) over plain data, or a
                        // `core::array::TryFromSliceError` (a struct of one
                        // `()`) over a slice-to-array conversion result.
                        (CoreCallOp::ResultUnwrap { ok_ty, err_ty }, [res_ty])
                            if res_ty.adt_result_payloads() == Some((ok_ty, err_ty))
                                && (ok_ty.is_supported_v2_data() && err_ty.is_try_from_int_error()
                                    || ok_ty.is_slice_to_array_target()
                                        && err_ty.is_try_from_slice_error())
                                && dst_ty == *ok_ty => {}
                        (CoreCallOp::CellNew { inner }, [arg_ty])
                            if mode == AliasingMode::TreeBorrowsV3
                                && *arg_ty == *inner
                                && is_transparent_2_wrapper(&dst_ty, inner) => {}
                        (
                            CoreCallOp::CellAsPtr { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::CellGetMut { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (CoreCallOp::CellIntoInner { inner }, [arg_ty])
                            if mode == AliasingMode::TreeBorrowsV3
                                && is_transparent_2_wrapper(arg_ty, inner)
                                && dst_ty == *inner => {}
                        (
                            CoreCallOp::CellGet { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && !inner.has_ref_v2()
                            && !inner.has_heap_handle_v2()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::CellSet { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && *val_ty == *inner
                            && !inner.has_ref_v2()
                            && !inner.has_heap_handle_v2()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::CellReplace { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && *val_ty == *inner
                            && !inner.has_ref_v2()
                            && !inner.has_heap_handle_v2()
                            && dst_ty == *inner => {}
                        (CoreCallOp::VecNew { elem }, [])
                            if elem.is_owned_data()
                                && dst_ty == Ty::Vec { elem: Box::new(elem.clone()) } => {}
                        (CoreCallOp::VecWithCapacity { elem }, [cap_ty])
                            if (elem.is_owned_data()
                                || (mode != AliasingMode::ConcurrentV2
                                    && elem.is_borrowing_vec_element()))
                                && *cap_ty == usize_ty
                                && dst_ty == Ty::Vec { elem: Box::new(elem.clone()) } => {}
                        (
                            CoreCallOp::CowAsBytes | CoreCallOp::CowClone,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_byte_cow()
                            && match op {
                                CoreCallOp::CowClone => dst_ty == **pointee,
                                _ => dst_ty.is_shared_bytes(),
                            } => {}
                        (
                            CoreCallOp::StringAsStr,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_owned_string()
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee }
                                if **pointee == Ty::Str) => {}
                        (
                            CoreCallOp::VecIsEmpty,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && (pointee.is_word_vec()
                                || matches!(&**pointee, Ty::Vec { elem }
                                if elem.is_path_element()))
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::VecTakeWord | CoreCallOp::VecClearWord,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_word_vec()
                            && (if matches!(op, CoreCallOp::VecTakeWord) {
                                dst_ty == **pointee
                            } else {
                                dst_ty == Ty::Unit
                            }) => {}
                        (
                            CoreCallOp::SliceFirstWord | CoreCallOp::SliceReverseWord,
                            [Ty::Ref { mutability, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&**pointee, Ty::Slice { elem } if **elem == usize_ty)
                            && (if matches!(op, CoreCallOp::SliceFirstWord) {
                                *mutability == Mutability::Shared
                                    && tb_option_input(
                                        &dst_ty,
                                        &Ty::Ref {
                                            mutability: Mutability::Shared,
                                            pointee: Box::new(usize_ty.clone()),
                                        },
                                    )
                            } else {
                                TargetLayout::current().pointer_bytes() == 8
                                    && *mutability == Mutability::Mut
                                    && dst_ty == Ty::Unit
                            }) => {}
                        (
                            CoreCallOp::OptionEqWordRef | CoreCallOp::OptionGtWordRef,
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: a },
                                Ty::Ref { mutability: Mutability::Shared, pointee: b },
                            ],
                        ) if mode != AliasingMode::ConcurrentV2
                            && a == b
                            && dst_ty == Ty::Bool
                            && match &**a {
                                Ty::Option { elem } => elem.shared_word(),
                                t => t.adt_option_payload().is_some_and(Ty::shared_word),
                            } => {}
                        (
                            CoreCallOp::DequeLen,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_range_deque()
                            && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::DequeReserve
                            | CoreCallOp::DequePushFront
                            | CoreCallOp::DequeExtend,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, arg],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_range_deque()
                            && dst_ty == Ty::Unit
                            && match op {
                                CoreCallOp::DequeReserve => *arg == usize_ty,
                                CoreCallOp::DequePushFront => arg.is_range_pair(),
                                _ => matches!(arg, Ty::Vec { elem } if elem.is_range_pair()),
                            } => {}
                        (CoreCallOp::IterChain, [a, b])
                            if mode != AliasingMode::ConcurrentV2
                                && dst_ty.is_child_chain()
                                && (a.is_child_map() || a.is_child_chain())
                                && b.is_child_map()
                                && matches!(
                                    args.as_slice(),
                                    [Operand::Move { .. }, Operand::Move { .. }]
                                )
                                && matches!((a.slice_iterator_fields(), b.slice_iterator_fields(),
                                    dst_ty.slice_iterator_fields()), (Some(x), Some(y), Some(z))
                                    if z.len() == x.len() + y.len() && z.starts_with(x) && z.ends_with(y)) =>
                            {}
                        (CoreCallOp::VecIntoIterRev, [cursor])
                            if mode != AliasingMode::ConcurrentV2
                                && cursor.reversible_item().is_some()
                                && cursor.reversible_item() == dst_ty.reversible_item() => {}
                        (
                            CoreCallOp::VecIntoIterNextBack,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.reversible_item().is_some()
                            && pointee.reversible_item() == dst_ty.adt_option_payload() => {}
                        (CoreCallOp::OptionMapToVec, [option])
                            if mode != AliasingMode::ConcurrentV2
                                && (matches!(option, Ty::Option { elem } if elem.is_shared_bytes())
                                    || mode == AliasingMode::TreeBorrowsV3
                                        && option
                                            .adt_option_payload()
                                            .is_some_and(Ty::is_shared_bytes))
                                && matches!(&dst_ty, Ty::Option { elem } if elem.is_byte_vec()) => {
                        }
                        (
                            CoreCallOp::VecExtendMove,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, other],
                        ) if mode != AliasingMode::ConcurrentV2
                            && **pointee == *other
                            && matches!(other, Ty::Vec { elem } if elem.is_spliced_child())
                            && dst_ty == Ty::Unit
                            && matches!(args.as_slice(), [_, Operand::Move { .. }]) => {}
                        (
                            CoreCallOp::OptionVecAsDeref,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&**pointee, Ty::Option { elem } if elem.is_byte_vec())
                            && (matches!(&dst_ty, Ty::Option { elem } if elem.is_shared_bytes())
                                || dst_ty
                                    .adt_option_payload()
                                    .is_some_and(Ty::is_shared_bytes)) => {}
                        (
                            CoreCallOp::OptionCloneVec,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && **pointee == dst_ty
                            && matches!(&dst_ty, Ty::Option { elem } if elem.is_byte_vec()) => {}
                        (
                            CoreCallOp::VecPop,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&**pointee, Ty::Vec { elem }
                                    if (elem.is_storage_record() || elem.is_spliced_child()
                                        || elem.is_path_element()) && (dst_ty.adt_option_payload() == Some(elem)
                                        || matches!(&dst_ty, Ty::Option { elem: e } if e == elem))) =>
                            {}
                        (
                            CoreCallOp::SliceLastMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&**pointee, Ty::Slice { elem }
                                    if (elem.is_half_open_usize_range() || elem.is_spliced_child())
                                        && matches!(dst_ty.adt_option_payload().or_else(|| match &dst_ty {
                                            Ty::Option { elem } => Some(&**elem),
                                            _ => None,
                                        }), Some(Ty::Ref { mutability: Mutability::Mut, pointee: out })
                                            if out == elem)) => {}
                        (
                            CoreCallOp::RangeLen,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && dst_ty == usize_ty
                            && matches!(&**pointee, Ty::Ref { mutability: Mutability::Mut, pointee: inner }
                                    if inner.is_half_open_usize_range()) => {}
                        (
                            CoreCallOp::SliceToVecUsize,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&**pointee, Ty::Slice { elem } if **elem == usize_ty)
                            && matches!(&dst_ty, Ty::Vec { elem } if **elem == usize_ty) => {}
                        (CoreCallOp::SliceToVecBytes, [src])
                            if mode != AliasingMode::ConcurrentV2
                                && src.is_shared_bytes()
                                && dst_ty.is_byte_vec() => {}
                        (
                            CoreCallOp::ArcCloneBytes,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && pointee.is_byte_arc()
                            && **pointee == dst_ty => {}
                        (
                            CoreCallOp::ArcServiceRef,
                            [Ty::Ref { mutability: Mutability::Shared, pointee: arc }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee }
                                if matches!(&**pointee, Ty::OpaqueHandle(l)
                                    if Some((l.id(), l.size(), l.align_log2()))
                                        == arc.service_arc_layout())) => {}
                        (
                            CoreCallOp::ArcAsBytes,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && pointee.is_byte_arc()
                            && dst_ty.is_shared_bytes() => {}
                        (
                            CoreCallOp::StrToString,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && **pointee == Ty::Str
                            && dst_ty.is_owned_string() => {}
                        (
                            CoreCallOp::RangeKeyBound { .. },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && dst_ty
                                .bound_payload()
                                .is_some_and(|x| pointee.key_range_matches(x)) => {}
                        (
                            CoreCallOp::RangeFullBound,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!(&**pointee, Ty::Struct(range)
                                    if range.synthetic.as_deref() == Some("anneal:adt:v1:core::ops::range::RangeFull")
                                        && range.layout().size() == 0
                                        && range.layout().align_log2() == 0
                                        && range.fields().is_empty())
                            && dst_ty.bound_payload().is_some_and(Ty::is_bound_key_ref) => {}
                        (CoreCallOp::BorrowKey, [src])
                            if mode != AliasingMode::ConcurrentV2
                                && src.is_bound_key_ref()
                                && *src == dst_ty => {}
                        (CoreCallOp::BoundMapBytes, [src])
                            if mode != AliasingMode::ConcurrentV2
                                && src.bound_payload().is_some_and(|t| {
                                    matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                                        if pointee.is_byte_vec())
                                })
                                && dst_ty.bound_payload().is_some_and(Ty::is_shared_bytes) => {}
                        (
                            CoreCallOp::BoundAsRef,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode != AliasingMode::ConcurrentV2
                            && matches!((pointee.bound_payload(), dst_ty.bound_payload()),
                                (Some(src), Some(Ty::Ref { mutability: Mutability::Shared, pointee: inner }))
                                if src.is_bound_input() && **inner == *src) => {}
                        (
                            CoreCallOp::VecIndexFull,
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee },
                                Ty::Struct(range),
                            ],
                        ) if mode != AliasingMode::ConcurrentV2
                            && pointee.is_byte_vec()
                            && range.is_synthetic()
                            && range.layout().size() == 0
                            && range.layout().align_log2() == 0
                            && range.fields().is_empty()
                            && dst_ty.is_shared_bytes() => {}
                        (CoreCallOp::CowFromSlice, [src])
                            if mode != AliasingMode::ConcurrentV2
                                && dst_ty.is_byte_cow()
                                && (src.is_shared_bytes()
                                    || matches!(src, Ty::Ref { mutability: Mutability::Shared, pointee }
                                        if pointee.is_byte_vec())) => {}
                        (CoreCallOp::CowIdentity, [key])
                            if mode != AliasingMode::ConcurrentV2
                                && *key == dst_ty
                                && key.is_byte_cow()
                                && matches!(&**args, [Operand::Move { .. }]) => {}
                        (CoreCallOp::CowFromVec, [Ty::Vec { elem }])
                            if mode != AliasingMode::ConcurrentV2
                                && dst_ty.is_byte_cow()
                                && elem.is_byte() => {}
                        (CoreCallOp::CowIntoOwned, [src])
                            if mode != AliasingMode::ConcurrentV2
                                && src.is_byte_cow()
                                && matches!(&dst_ty, Ty::Vec { elem } if elem.is_byte()) => {}
                        (CoreCallOp::VecLen, [Ty::Ref { pointee, .. }])
                            if matches!(&**pointee, Ty::Vec { .. }) && dst_ty == usize_ty => {}
                        // The other modes keep a `Vec` apart from raw
                        // pointers.
                        (
                            CoreCallOp::VecAsPtr { mutability, elem },
                            [Ty::Ref { mutability: self_mut, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && self_mut == mutability
                            && matches!(&**pointee, Ty::Vec { elem: e } if **e == *elem)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(elem.clone()),
                                } => {}
                        (
                            CoreCallOp::VecPushPath,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, val_ty],
                        ) if mode != AliasingMode::ConcurrentV2
                            && val_ty.is_path_element()
                            && matches!(&**pointee, Ty::Vec { elem } if **elem == *val_ty)
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::VecPush,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, val_ty],
                        ) if matches!(&**pointee, Ty::Vec { elem }
                            if **elem == *val_ty && !elem.is_path_element()
                                || (mode == AliasingMode::NoAliasingV2 && elem.is_byte_pair()
                                    && matches!(val_ty, Ty::Tuple { fields }
                                        if fields.len() == 2
                                            && fields.iter().all(Ty::is_shared_bytes))))
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::VecResize,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, len_ty, val_ty],
                        ) if matches!(&**pointee, Ty::Vec { elem } if **elem == *val_ty)
                            && *len_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::VecExtendFromSlice,
                            [
                                Ty::Ref { mutability: Mutability::Mut, pointee },
                                Ty::Ref { pointee: slice_pt, .. },
                            ],
                        ) if matches!(
                            (&**pointee, &**slice_pt),
                            (Ty::Vec { elem: ve }, Ty::Slice { elem: se }) if ve == se
                        ) && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::VecIndexRange,
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee },
                                Ty::RangeTo { elem: word } | Ty::RangeFrom { elem: word },
                            ],
                        ) if mode != AliasingMode::ConcurrentV2
                            && **word == usize_ty
                            && matches!(&**pointee, Ty::Vec { elem }
                                    if elem.is_byte_pair() && dst_ty.buffer_slice_element() == Some(elem)) =>
                            {}
                        (
                            CoreCallOp::VecIndexRange,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, idx],
                        ) if mode != AliasingMode::ConcurrentV2
                            && idx.is_half_open_usize_range()
                            && matches!(&**pointee, Ty::Vec { elem }
                                    if (elem.is_byte_pair() || elem.is_byte())
                                        && dst_ty == Ty::Ref { mutability: Mutability::Shared,
                                            pointee: Box::new(Ty::Slice { elem: elem.clone() }) }) =>
                            {}
                        (CoreCallOp::VecIndex, [Ty::Ref { pointee, .. }, idx_ty])
                            if *idx_ty == usize_ty
                                && matches!(
                                    (&**pointee, &dst_ty),
                                    (
                                        Ty::Vec { elem },
                                        Ty::Ref {
                                            mutability: Mutability::Shared,
                                            pointee: dpt,
                                        }
                                    ) if elem == dpt
                                ) => {}
                        (
                            CoreCallOp::VecIndexMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, idx_ty],
                        ) if *idx_ty == usize_ty
                            && matches!(
                                (&**pointee, &dst_ty),
                                (
                                    Ty::Vec { elem },
                                    Ty::Ref {
                                        mutability: Mutability::Mut,
                                        pointee: dpt,
                                    }
                                ) if elem == dpt
                            ) => {}
                        (CoreCallOp::VecDeref, [Ty::Ref { pointee, .. }])
                            if matches!(
                                (&**pointee, &dst_ty),
                                (
                                    Ty::Vec { elem },
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: dpt,
                                    }
                                ) if matches!(&**dpt, Ty::Slice { elem: se } if se == elem)
                            ) => {}
                        (
                            CoreCallOp::VecDerefMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if matches!(
                            (&**pointee, &dst_ty),
                            (
                                Ty::Vec { elem },
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: dpt,
                                }
                            ) if matches!(&**dpt, Ty::Slice { elem: se } if se == elem)
                        ) => {}
                        (
                            CoreCallOp::VecReserve,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, add_ty],
                        ) if matches!(&**pointee, Ty::Vec { .. })
                            && *add_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (CoreCallOp::Slice { op }, tys) if op.types_match(tys, &dst_ty) => {}
                        (CoreCallOp::Vec { op }, tys) if op.types_match(tys, &dst_ty) => {}
                        (CoreCallOp::Structural { op }, tys) if op.types_match(tys, &dst_ty) => {}
                        (CoreCallOp::BtreeSet { op }, tys) if op.types_match(tys, &dst_ty) => {}
                        (CoreCallOp::BoxFromVec, [Ty::Vec { elem }])
                            if matches!(
                                &dst_ty,
                                Ty::Box { pointee }
                                    if matches!(&**pointee, Ty::Slice { elem: se } if se == elem)
                            ) => {}
                        (CoreCallOp::BoxDeref, [Ty::Ref { pointee, .. }])
                            if matches!(
                                (&**pointee, &dst_ty),
                                (
                                    Ty::Box { pointee: inner },
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: dpt,
                                    }
                                ) if inner == dpt
                            ) => {}
                        (
                            CoreCallOp::BoxDerefMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if matches!(
                            (&**pointee, &dst_ty),
                            (
                                Ty::Box { pointee: inner },
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: dpt,
                                }
                            ) if inner == dpt
                        ) => {}
                        (CoreCallOp::BoxClone, [Ty::Ref { pointee, .. }])
                            if matches!(&**pointee, Ty::Box { .. }) && **pointee == dst_ty => {}
                        (CoreCallOp::BoxNew { pointee }, [val_ty])
                            if *val_ty == *pointee
                                && pointee.is_owned_data()
                                && dst_ty == Ty::Box { pointee: Box::new(pointee.clone()) } => {}
                        (
                            CoreCallOp::PartialEqNe { ty },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if ty.is_array_eq_elem_supported()
                            && **pt1 == *ty
                            && **pt2 == *ty
                            && dst_ty == Ty::Bool => {}
                        (CoreCallOp::ManuallyDropNew { ty }, [arg_ty])
                            if *arg_ty == *ty
                                && matches!(
                                    &dst_ty,
                                    Ty::Struct(sty) if sty.is_transparent_wrapper_of(ty)
                                ) => {}
                        (CoreCallOp::ManuallyDropIntoInner { ty }, [Ty::Struct(sty)])
                            if sty.is_transparent_wrapper_of(ty) && dst_ty == *ty => {}
                        (
                            CoreCallOp::ManuallyDropDeref { mutability, ty },
                            [Ty::Ref {
                                mutability: arg_mut,
                                pointee,
                            }],
                        ) if *arg_mut == *mutability
                            && ty.is_owned_data()
                            && matches!(
                                &**pointee,
                                Ty::Struct(sty) if sty.is_transparent_wrapper_of(ty)
                            )
                            && matches!(
                                &dst_ty,
                                Ty::Ref {
                                    mutability: dst_mut,
                                    pointee: dst_pt,
                                } if *dst_mut == *mutability && **dst_pt == *ty
                            ) => {}
                        // `MaybeUninit::<T>::{uninit, zeroed}() ->
                        // MaybeUninit<T>` and `new(val: T) ->
                        // MaybeUninit<T>`, pointer-free `T` only
                        // (`Trusted.MirSemantics.isMaybeUninitTyV2`).
                        (
                            CoreCallOp::MaybeUninitUninit { ty }
                            | CoreCallOp::MaybeUninitZeroed { ty },
                            [],
                        ) if is_maybe_uninit_ty(&dst_ty, ty) => {}
                        (CoreCallOp::MaybeUninitNew { ty }, [val_ty])
                            if *val_ty == *ty && is_maybe_uninit_ty(&dst_ty, ty) => {}
                        // `write(&mut self, val: T) -> &mut T`.
                        (
                            CoreCallOp::MaybeUninitWrite { ty },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, val_ty],
                        ) if is_maybe_uninit_ty(pointee, ty)
                            && *val_ty == *ty
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(ty.clone()),
                                } => {}
                        // `as_ptr(&self) -> *const T` and
                        // `as_mut_ptr(&mut self) -> *mut T`.
                        (
                            CoreCallOp::MaybeUninitAsPtr { ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if is_maybe_uninit_ty(pointee, ty)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(ty.clone()),
                                } => {}
                        (
                            CoreCallOp::MaybeUninitAsMutPtr { ty },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if is_maybe_uninit_ty(pointee, ty)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(ty.clone()),
                                } => {}
                        // `assume_init(self) -> T` and
                        // `assume_init_read(&self) -> T`.
                        (CoreCallOp::MaybeUninitAssumeInit { ty }, [mu_ty])
                            if is_maybe_uninit_ty(mu_ty, ty) && dst_ty == *ty => {}
                        (
                            CoreCallOp::MaybeUninitAssumeInitRead { ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if is_maybe_uninit_ty(pointee, ty) && dst_ty == *ty => {}
                        // `assume_init_ref(&self) -> &T` and
                        // `assume_init_mut(&mut self) -> &mut T`.
                        (
                            CoreCallOp::MaybeUninitAssumeInitRef { ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if is_maybe_uninit_ty(pointee, ty)
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(ty.clone()),
                                } => {}
                        (
                            CoreCallOp::MaybeUninitAssumeInitMut { ty },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if is_maybe_uninit_ty(pointee, ty)
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(ty.clone()),
                                } => {}
                        // Ordinary code gets here with a type that holds a
                        // reference, so the text names the rule.
                        (CoreCallOp::MemReplace { ty } | CoreCallOp::MemSwap { ty }, _)
                            if !(ty.is_sized_no_ref() || ty.is_owned_data()) =>
                        {
                            return Err(format!(
                                "invalid CoreCall {op:?}: `mem::replace` and `mem::swap` take \
                                 plain or owned data, with no reference or raw pointer in it"
                            ));
                        }
                        _ => {
                            return Err(format!(
                                "invalid CoreCall {op:?} arguments {arg_tys:?} -> {dst_ty:?}"
                            ));
                        }
                    }
                    // `mem::replace`, `Option::take`, and the raw-pointer/slice
                    // `CoreCallOp`s enforce `moveDefinitelyDisjoint` via
                    // `Trusted.MirSemantics.coreCallOperandsAdmittedV2`: moved
                    // operands must be unprojected and pairwise disjoint from
                    // each other and from `dst`. `mem::replace` and
                    // `Option::take` also require unprojected copy operands,
                    // and `mem::replace` on heap-owning types requires a moved
                    // or constant source so no buffer gets two owners. Lean's
                    // `coreCallOperandsAdmittedV2` further rejects indirect
                    // destinations and in-place moved indirect arguments at
                    // runtime.
                    match op {
                        CoreCallOp::MemReplace { ty } => {
                            check_move_disjoint(args, dst.local)?;
                            if ty.has_heap_handle_v2()
                                && !matches!(
                                    args.get(1),
                                    Some(Operand::Move { .. } | Operand::Constant { .. })
                                )
                            {
                                return Err(format!(
                                    "mem::replace of {ty:?}, which owns heap buffers, \
                                     requires a moved or constant source operand"
                                ));
                            }
                        }
                        CoreCallOp::ResultMapSome
                        | CoreCallOp::TryBranchResult { .. }
                        | CoreCallOp::FromResidualResult { .. }
                            if arg_tys.first().is_some_and(Ty::has_heap_handle_v2) =>
                        {
                            check_move_disjoint(args, dst.local)?;
                            if !matches!(args.first(), Some(Operand::Move { .. })) {
                                return Err(format!("{op:?} consumes a moved Result"));
                            }
                        }
                        CoreCallOp::VecPushPath => {
                            check_move_disjoint(args, dst.local)?;
                            if !matches!(args.get(1), Some(Operand::Move { .. })) {
                                return Err("path push consumes a moved cursor frame".into());
                            }
                        }
                        CoreCallOp::CowFromVec
                        | CoreCallOp::CowIntoOwned
                        | CoreCallOp::VecIntoIter
                        | CoreCallOp::VecCollectOwned
                        | CoreCallOp::SliceTake
                        | CoreCallOp::SliceTakeWhile
                        | CoreCallOp::SliceMap => {
                            check_move_disjoint(args, dst.local)?;
                            if !matches!(args.first(), Some(Operand::Move { .. })) {
                                return Err(format!("{op:?} consumes a moved input"));
                            }
                        }
                        CoreCallOp::RangeLen
                        | CoreCallOp::RangeClone
                        | CoreCallOp::SliceWindows
                        | CoreCallOp::RangeNext
                        | CoreCallOp::BoundAsRef
                        | CoreCallOp::BoundMapBytes
                        | CoreCallOp::RangeFullBound
                        | CoreCallOp::RangeKeyBound { .. }
                        | CoreCallOp::BorrowKey
                        | CoreCallOp::VecIndexFull
                        | CoreCallOp::SliceToVecBytes
                        | CoreCallOp::IterChain
                        | CoreCallOp::RangeIsEmpty
                        | CoreCallOp::OptionOrRange
                        | CoreCallOp::VecIsEmpty
                        | CoreCallOp::VecClearWord
                        | CoreCallOp::VecTakeWord
                        | CoreCallOp::SliceFirstWord
                        | CoreCallOp::SliceReverseWord
                        | CoreCallOp::OptionGtWordRef
                        | CoreCallOp::OptionEqWordRef
                        | CoreCallOp::DequeExtend
                        | CoreCallOp::DequePushFront
                        | CoreCallOp::DequeReserve
                        | CoreCallOp::DequeLen
                        | CoreCallOp::VecExtendMove
                        | CoreCallOp::OptionMapToVec
                        | CoreCallOp::VecIntoIterNextBack
                        | CoreCallOp::VecIntoIterRev
                        | CoreCallOp::OptionVecAsDeref
                        | CoreCallOp::OptionCloneVec
                        | CoreCallOp::SliceLastMut
                        | CoreCallOp::VecPop
                        | CoreCallOp::SliceToVecUsize
                        | CoreCallOp::ArcCloneBytes
                        | CoreCallOp::ArcAsBytes
                        | CoreCallOp::ArcServiceRef
                        | CoreCallOp::StrToString
                        | CoreCallOp::StringAsStr
                        | CoreCallOp::CowAsBytes
                        | CoreCallOp::CowClone
                        | CoreCallOp::CowFromSlice
                        | CoreCallOp::VecIntoIterNext
                        | CoreCallOp::SliceNext
                        | CoreCallOp::Iterator { .. }
                        | CoreCallOp::SliceCopyFromSlice { .. }
                        | CoreCallOp::SliceCopyWithin { .. }
                        | CoreCallOp::SliceSortByKey { .. }
                        | CoreCallOp::MemSwap { .. }
                        | CoreCallOp::OptionTake { .. }
                        | CoreCallOp::MaybeUninitWrite { .. } => {
                            check_move_disjoint(args, dst.local)?
                        }
                        CoreCallOp::Vec {
                            op:
                                VecOp::MemTake { .. } | VecOp::Pop | VecOp::Remove | VecOp::SwapRemove,
                        }
                        | CoreCallOp::BtreeSet { op: BTreeSetOp::Insert { .. } } => {
                            check_move_definitely_disjoint(args, dst.local)?;
                        }
                        CoreCallOp::ManuallyDropNew { ty }
                        | CoreCallOp::ManuallyDropIntoInner { ty } => {
                            if ty.has_heap_handle_v2()
                                && !matches!(
                                    args.first(),
                                    Some(
                                        Operand::Move { .. }
                                            | Operand::MovePlace { .. }
                                            | Operand::Constant { .. }
                                    )
                                )
                            {
                                return Err(format!(
                                    "ManuallyDrop op on {ty:?}, which owns heap buffers, \
                                     requires a moved or constant operand"
                                ));
                            }
                        }
                        CoreCallOp::X86 { op } => {
                            if op.accesses_memory() {
                                check_move_definitely_disjoint(args, dst.local)?;
                            }
                        }
                        CoreCallOp::PtrIsNull { .. }
                        | CoreCallOp::PtrNull { .. }
                        | CoreCallOp::PtrSliceFromRawParts { .. }
                        | CoreCallOp::PtrIsAligned { .. }
                        | CoreCallOp::PtrAlignOffset { .. }
                        | CoreCallOp::PtrReadUnaligned { .. }
                        | CoreCallOp::PtrWriteUnaligned { .. }
                        | CoreCallOp::NeonLd1 { .. }
                        | CoreCallOp::NeonSt1 { .. }
                        | CoreCallOp::PtrRead { .. }
                        | CoreCallOp::PtrWrite { .. }
                        | CoreCallOp::PtrCopy { .. }
                        | CoreCallOp::PtrCopyFrom { .. }
                        | CoreCallOp::PtrSwap { .. }
                        | CoreCallOp::PtrCopyNonoverlapping { .. }
                        | CoreCallOp::PtrCopyFromNonoverlapping { .. }
                        | CoreCallOp::NonNullNewUnchecked { .. }
                        | CoreCallOp::PtrCast { .. }
                        | CoreCallOp::SliceAsPtr { .. }
                        | CoreCallOp::SliceAsMutPtr { .. }
                        | CoreCallOp::VecAsPtr { .. }
                        | CoreCallOp::SliceFromRawParts { .. }
                        | CoreCallOp::SliceFromRawPartsMut { .. }
                        | CoreCallOp::MaybeUninitAsPtr { .. }
                        | CoreCallOp::MaybeUninitAsMutPtr { .. }
                        | CoreCallOp::MaybeUninitAssumeInitRead { .. }
                        | CoreCallOp::MaybeUninitAssumeInitRef { .. }
                        | CoreCallOp::OptionBorrow { .. }
                        | CoreCallOp::OptionExpect { .. }
                        | CoreCallOp::OptionFallback { use_default: false }
                        | CoreCallOp::MaybeUninitAssumeInitMut { .. } => {
                            check_move_definitely_disjoint(args, dst.local)?;
                        }
                        CoreCallOp::PtrOffset { .. }
                        | CoreCallOp::PtrSub { .. }
                        | CoreCallOp::PtrWrappingOffset { .. }
                        | CoreCallOp::PtrWrappingAdd { .. }
                        | CoreCallOp::PtrWrappingSub { .. }
                        | CoreCallOp::PtrByteOffset { .. }
                        | CoreCallOp::PtrByteAdd { .. }
                        | CoreCallOp::PtrByteSub { .. }
                        | CoreCallOp::PtrWrappingByteOffset { .. }
                        | CoreCallOp::PtrWrappingByteAdd { .. }
                        | CoreCallOp::PtrWrappingByteSub { .. } => {
                            check_move_definitely_disjoint(args, dst.local)?;
                        }
                        CoreCallOp::NeonDetect if !is_dead_detector(blocks, block) => {
                            return Err("a NEON detector call must be dead code".into());
                        }
                        _ => {}
                    }
                    let is_diverging_panic = matches!(op, CoreCallOp::PanicAbort);
                    match (is_diverging_panic, target) {
                        (true, None) => {}
                        (false, Some(target_block)) => {
                            check_normal_edge(block.cleanup, *target_block)?;
                        }
                        (true, Some(_)) => {
                            return Err(format!(
                                "diverging panic CoreCall {op:?} must not have a return target"
                            ));
                        }
                        (false, None) => {
                            return Err(format!(
                                "returning CoreCall {op:?} must have a return target"
                            ));
                        }
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::Call { args, dst, target, unwind, .. }
                | Terminator::CallNe { args, dst, target, unwind, .. } => {
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    let dst_ty = check_local(&local_tys, *dst, "call destination")?;
                    check_move_disjoint(args, *dst)?;
                    if let Terminator::CallNe { .. } = &block.terminator {
                        // The provided `ne` compares two `&Self` of one
                        // admitted crate-local type and returns `bool`.
                        let comparable = match arg_tys.as_slice() {
                            [Ty::Ref { pointee: l, .. }, Ty::Ref { pointee: r, .. }] => {
                                l == r
                                    && matches!(
                                        &**l,
                                        Ty::Enum(_)
                                            | Ty::Struct(_)
                                            | Ty::AdtEnum(_)
                                            | Ty::RecAdt { .. }
                                    )
                            }
                            _ => false,
                        };
                        if !comparable || *dst_ty != Ty::Bool || target.is_none() {
                            return Err(format!(
                                "invalid PartialEq::ne call {arg_tys:?} -> {dst_ty:?}"
                            ));
                        }
                    }
                    if let Some(target_block) = target {
                        check_normal_edge(block.cleanup, *target_block)?;
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::VtableCall { trait_id, args, dst, target, unwind, .. } => {
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    check_local(&local_tys, *dst, "vtable call destination")?;
                    check_move_disjoint(args, *dst)?;
                    let Some(Ty::Ref { pointee, .. }) = arg_tys.first() else {
                        return Err(format!(
                            "VtableCall receiver must be &dyn Trait, got {:?}",
                            arg_tys.first()
                        ));
                    };
                    if **pointee != (Ty::DynTrait { trait_id: *trait_id }) {
                        return Err(format!(
                            "VtableCall trait_id {trait_id} disagrees with receiver {pointee:?}"
                        ));
                    }
                    let Some(target_block) = target else {
                        return Err(
                            "diverging VtableCall without return target is unsupported".into(),
                        );
                    };
                    check_normal_edge(block.cleanup, *target_block)?;
                    check_unwind(*unwind)?;
                }
                Terminator::OsSync { eff, args, dst, target, unwind } => {
                    if mode != AliasingMode::ConcurrentV2 {
                        return Err(format!(
                            "OsSync {eff:?} requires AliasingMode::ConcurrentV2, got {mode:?}"
                        ));
                    }
                    if !dst.projection.is_empty() {
                        return Err("OsSync destination must be an unprojected local".into());
                    }
                    let dst_ty = check_local(&local_tys, dst.local, "OS sync destination")?.clone();
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    if arg_tys != eff.arg_tys() || dst_ty != Ty::Bool {
                        return Err(format!(
                            "invalid OsSync {eff:?} arguments {arg_tys:?} -> {dst_ty:?}"
                        ));
                    }
                    check_move_definitely_disjoint(args, dst.local)?;
                    let Some(target_block) = target else {
                        return Err(format!(
                            "diverging OsSync {eff:?} without return target is unsupported"
                        ));
                    };
                    check_normal_edge(block.cleanup, *target_block)?;
                    check_unwind(*unwind)?;
                }
                Terminator::CallIndirect { abi, func, args, dst, target, unwind } => {
                    if matches!(abi, AbiKind::C { unwind: true } | AbiKind::System { unwind: true })
                    {
                        return Err(format!(
                            "CallIndirect with unwinding foreign ABI ({abi:?}) is unsupported"
                        ));
                    }
                    let func_ty = check_operand(&local_tys, func)?;
                    if !matches!(func_ty, Ty::FnPtr { .. }) {
                        return Err(format!(
                            "CallIndirect callee must have FnPtr type, got {func_ty:?}"
                        ));
                    }
                    for op in args {
                        check_operand(&local_tys, op)?;
                    }
                    check_local(&local_tys, *dst, "indirect call destination")?;
                    let mut all_ops = Vec::with_capacity(1 + args.len());
                    all_ops.push(func.clone());
                    all_ops.extend(args.iter().cloned());
                    check_move_disjoint(&all_ops, *dst)?;
                    let Some(target_block) = target else {
                        return Err(
                            "diverging CallIndirect without return target is unsupported".into(),
                        );
                    };
                    check_normal_edge(block.cleanup, *target_block)?;
                    check_unwind(*unwind)?;
                }
                Terminator::CallVia { via, args, dst, target, unwind, .. } => {
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    let dst_ty = check_local(&local_tys, *dst, "call destination")?;
                    check_move_disjoint(args, *dst)?;
                    match via {
                        CallVia::PrefixCount => {
                            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || *dst_ty != word
                                || !matches!(args.as_slice(), [Operand::Move { .. }])
                                || !matches!(arg_tys.as_slice(), [it] if it.prefix_env().is_some())
                            {
                                return Err("invalid prefix Iterator::count signature".into());
                            }
                        }
                        CallVia::PathCollect { mapper, identity } => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(args.as_slice(), [Operand::Move { .. }])
                                || identity.is_empty()
                                || !matches!((arg_tys.as_slice(), dst_ty), ([map], Ty::Vec { elem })
                                    if map.path_input(*mapper, identity).is_some_and(|t| t.v2_layout() == elem.v2_layout())
                                        && elem.is_path_element())
                            {
                                return Err("invalid owning path collect".into());
                            }
                        }
                        CallVia::CollectMap => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(args.as_slice(), [Operand::Move { .. }])
                                || !matches!((arg_tys.as_slice(), dst_ty), ([map], Ty::Vec { elem })
                                    if map.is_entry_map() && elem.is_byte_pair()
                                        || map.branch_mapper().is_some() && elem.is_storage_record()
                                        || map.is_bound_iter() && elem.is_spliced_child())
                            {
                                return Err("invalid mapped collect signature".into());
                            }
                        }
                        CallVia::ChainNext { .. } => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(args.as_slice(), [Operand::Move { .. }])
                                || dst_ty.child_option().is_none()
                                || !matches!(arg_tys.as_slice(),
                                    [Ty::Ref { mutability: Mutability::Mut, pointee }]
                                    if pointee.complete_child_chain())
                            {
                                return Err(format!(
                                    "invalid chain next signature {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        CallVia::MapNext => {
                            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(args.as_slice(), [Operand::Move { .. }])
                                || !matches!(dst_ty, Ty::Option { elem } if elem.as_ref() == &word)
                                || !matches!(arg_tys.as_slice(),
                                    [Ty::Ref { mutability: Mutability::Mut, pointee }]
                                        if pointee.mapped_slice().is_some_and(|(e, _)| e.is_byte_pair()))
                            {
                                return Err("invalid mapped next signature".into());
                            }
                        }
                        CallVia::ExtendMap => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || dst_ty != &Ty::Unit
                                || !matches!(
                                    args.as_slice(),
                                    [Operand::Move { .. }, Operand::Move { .. }]
                                )
                                || !matches!(arg_tys.as_slice(),
                                    [Ty::Ref { mutability: Mutability::Mut, pointee }, it]
                                        if it.branch_mapper().is_some()
                                            && matches!(&**pointee, Ty::Vec { elem } if elem.is_spliced_child()))
                            {
                                return Err("invalid mapped Vec::extend signature".into());
                            }
                        }
                        CallVia::MappedSum => {
                            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                            if target.is_none()
                                || *dst_ty != word
                                || !matches!(args.as_slice(), [Operand::Move { .. }])
                                || !matches!(arg_tys.as_slice(), [map] if match mode {
                                    AliasingMode::TreeBorrowsV3 => map.mapped_slice().is_some(),
                                    AliasingMode::NoAliasingV2 => map.mapped_slice().is_some(),
                                    AliasingMode::ConcurrentV2 => false,
                                })
                            {
                                return Err("invalid mapped Iterator::sum signature".into());
                            }
                        }
                        CallVia::WindowsAll => {
                            if mode == AliasingMode::ConcurrentV2
                                || (mode == AliasingMode::NoAliasingV2
                                    && !matches!(args.as_slice(), [Operand::Move { .. }, _]))
                                || target.is_none()
                                || *dst_ty != Ty::Bool
                                || !matches!(arg_tys.as_slice(), [it, env]
                                    if it.window_item().is_some() && env.is_empty_env())
                            {
                                return Err("invalid Windows::all signature".into());
                            }
                        }
                        CallVia::ResultAndThen
                        | CallVia::ResultInspectErr
                        | CallVia::OptionInsertWith => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(
                                    args.as_slice(),
                                    [Operand::Move { .. }, Operand::Move { .. }]
                                )
                                || super::terminators::edit_callback(via, &arg_tys, dst_ty)
                                    .is_none()
                            {
                                return Err(format!("invalid {via:?} operands: {args:?}"));
                            }
                        }
                        CallVia::OptionNoneOr => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || *dst_ty != Ty::Bool
                                || !matches!(arg_tys.as_slice(), [opt, env] if (env.is_empty_env()
                                    && opt.leaf_ref_payload().is_some_and(|r| tb_option_input(opt, r)))
                                    || (env.is_gap_env() && tb_option_input(opt,
                                        &Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Int(IntTy { width: IntWidth::Isize, signed: false })) })))
                            {
                                return Err("invalid Option::is_none_or signature".into());
                            }
                        }
                        CallVia::OptionMapOr => {
                            let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || dst_ty != &u64_ty
                                || !matches!(arg_tys.as_slice(), [opt, fallback, env]
                                    if opt.struct_option_payload().is_some()
                                        && fallback == dst_ty && env.is_empty_env())
                            {
                                return Err("invalid Option::map_or signature".into());
                            }
                        }
                        CallVia::BoolThen => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(arg_tys.as_slice(), [Ty::Bool, env] if env.is_guard_env())
                                || !dst_ty.adt_option_payload().is_some_and(Ty::owned_lease_payload)
                            {
                                return Err("invalid bool::then guard signature".into());
                            }
                        }
                        CallVia::BoundMap => {
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(
                                    args.as_slice(),
                                    [Operand::Move { .. }, Operand::Move { .. }]
                                )
                                || !matches!(arg_tys.as_slice(), [src, env]
                                    if env.is_empty_env()
                                        && src.bound_payload().is_some_and(Ty::is_bound_key_ref))
                                || !dst_ty.is_byte_bound()
                            {
                                return Err("invalid Bound::map signature".into());
                            }
                        }
                        CallVia::OptionMap => {
                            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                            if mode == AliasingMode::ConcurrentV2
                                || target.is_none()
                                || !matches!(arg_tys.as_slice(), [opt, env]
                                    if opt.lease_map_types(dst_ty, env).is_some()
                                        || (env.is_empty_env() && opt.option_map_types(dst_ty).is_some()
                                            && (mode != AliasingMode::NoAliasingV2
                                                || dst_ty.index_option_payload() == Some(&word)
                                                || dst_ty.struct_option_payload().is_some())))
                            {
                                return Err("invalid Option::map signature".into());
                            }
                        }
                        // `<&A as PartialEq<&A>>::{eq, ne}` compares two
                        // `&&A` of one admitted crate-local type and returns
                        // `bool`.
                        CallVia::RefPartialEq { .. } => {
                            let shared_ref_pointee = |t: &Ty| match t {
                                Ty::Ref { mutability: Mutability::Shared, pointee } => {
                                    match &**pointee {
                                        Ty::Ref { mutability: Mutability::Shared, pointee } => {
                                            Some((**pointee).clone())
                                        }
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            let comparable = match arg_tys.as_slice() {
                                [l, r] => match (shared_ref_pointee(l), shared_ref_pointee(r)) {
                                    (Some(l), Some(r)) => {
                                        l == r
                                            && matches!(
                                                l,
                                                Ty::Enum(_)
                                                    | Ty::Struct(_)
                                                    | Ty::AdtEnum(_)
                                                    | Ty::RecAdt { .. }
                                            )
                                    }
                                    _ => false,
                                },
                                _ => false,
                            };
                            if !comparable || *dst_ty != Ty::Bool || target.is_none() {
                                return Err(format!(
                                    "invalid reference PartialEq call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        // `PartialOrd::{lt, le, gt, ge}` compares two `&A`
                        // of one admitted crate-local type and returns
                        // `bool`.
                        CallVia::PartialOrd { .. } => {
                            let comparable = match arg_tys.as_slice() {
                                [
                                    Ty::Ref { mutability: Mutability::Shared, pointee: l },
                                    Ty::Ref { mutability: Mutability::Shared, pointee: r },
                                ] => {
                                    l == r
                                        && matches!(
                                            **l,
                                            Ty::Enum(_)
                                                | Ty::Struct(_)
                                                | Ty::AdtEnum(_)
                                                | Ty::RecAdt { .. }
                                        )
                                }
                                _ => false,
                            };
                            if !comparable || *dst_ty != Ty::Bool || target.is_none() {
                                return Err(format!(
                                    "invalid PartialOrd comparison call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        // `Box::clone` takes `&Box<T>` and returns `Box<T>`.
                        CallVia::BoxClone { pointee } => {
                            let boxed = Ty::Box { pointee: Box::new(pointee.clone()) };
                            let self_ty = Ty::Ref {
                                mutability: Mutability::Shared,
                                pointee: Box::new(boxed.clone()),
                            };
                            if arg_tys != [self_ty] || *dst_ty != boxed || target.is_none() {
                                return Err(format!(
                                    "invalid Box::clone call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                    }
                    if let Some(target_block) = target {
                        check_normal_edge(block.cleanup, *target_block)?;
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::SysrootCall { op, args, dst, target, unwind } => {
                    if args.len() != 2 {
                        return Err(format!(
                            "sysroot numeric call expects 2 arguments, got {}",
                            args.len()
                        ));
                    }
                    let expected_ty = Ty::Int(op.ty);
                    for (idx, arg) in args.iter().enumerate() {
                        let arg_ty = check_operand(&local_tys, arg)?;
                        if arg_ty != expected_ty {
                            return Err(format!(
                                "sysroot numeric call argument {idx} type {arg_ty:?} \
                                 disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                    let dst_ty = check_local(&local_tys, *dst, "sysroot call destination")?;
                    if *dst_ty != expected_ty {
                        return Err(format!(
                            "sysroot numeric call destination type {dst_ty:?} \
                             disagrees with {expected_ty:?}"
                        ));
                    }
                    check_move_disjoint(args, *dst)?;
                    if let Some(target_block) = target {
                        check_normal_edge(block.cleanup, *target_block)?;
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::Drop { place, target, unwind } => {
                    // `Trusted.MirSemantics.evalTerminatorV2` executes a
                    // `Drop` of an unprojected local; of `*r` or `*r` followed
                    // by field and (constant) index projections with
                    // `r: &mut T` (the drop half of `*r = new`,
                    // `(*r).f = new`, and `(*r).f[i] = new`): through the
                    // handle readers for a `Vec` or `Box` pointee and
                    // `dropDerefPlaceV2` otherwise, which requires a supported
                    // leaf type with drop glue; of a field `t.i` of a tuple
                    // local, moved out as by `Operand.move`; and of field and
                    // (constant) index projections of a local (`s.f[i]`),
                    // dropped in its stack allocation (`dropLocalPlaceV2`).
                    // It faults on every other place.
                    let base = check_local(&local_tys, place.local, "drop")?;
                    match place.projection.as_slice() {
                        [] => {}
                        [PlaceElem::Deref]
                            if matches!(
                                base,
                                Ty::Ref { mutability: Mutability::Mut, pointee }
                                    if matches!(**pointee, Ty::Vec { .. } | Ty::Box { .. })
                            ) => {}
                        [PlaceElem::Deref, rest @ ..]
                            if rest.iter().all(|e| {
                                matches!(
                                    e,
                                    PlaceElem::Field { .. }
                                        | PlaceElem::Index { .. }
                                        | PlaceElem::ConstantIndex { .. }
                                )
                            }) =>
                        {
                            if !matches!(
                                base,
                                Ty::Ref { mutability: Mutability::Mut, pointee }
                                    if pointee.is_sized()
                            ) {
                                return Err(format!(
                                    "Drop through a dereference of {base:?} is unsupported; \
                                     only `&mut T` with a sized `T` is admitted"
                                ));
                            }
                            let leaf = check_place(&local_tys, place, "drop", false, true, true)?;
                            if !leaf.is_supported_v2_local() || !leaf.needs_drop_v2() {
                                return Err(format!(
                                    "Drop through a dereference to {leaf:?} is unsupported; \
                                     the dropped type must be a supported local type \
                                     with drop glue"
                                ));
                            }
                        }
                        rest if rest.iter().all(|e| {
                            matches!(
                                e,
                                PlaceElem::Field { .. }
                                    | PlaceElem::Index { .. }
                                    | PlaceElem::ConstantIndex { .. }
                                    | PlaceElem::Downcast { .. }
                            )
                        }) =>
                        {
                            // A field chain of a tuple held directly in its
                            // slot (fields and variants only) is moved out
                            // (`moveTuplePathV2` when nested) and its glue run;
                            // every other such place is dropped in the local's
                            // stack allocation (`dropLocalPlaceV2`), which
                            // needs a layout. A variant field (`(l.f as V).i`)
                            // has its glue run in place.
                            let tuple_path = matches!(base, Ty::Tuple { .. })
                                && matches!(rest.first(), Some(PlaceElem::Field { .. }))
                                && rest.iter().all(|e| {
                                    matches!(
                                        e,
                                        PlaceElem::Field { .. } | PlaceElem::Downcast { .. }
                                    )
                                })
                                && (rest.len() == 1
                                    || rest[1..]
                                        .iter()
                                        .any(|e| matches!(e, PlaceElem::Downcast { .. })));
                            if !tuple_path && base.v2_layout().is_none() {
                                return Err(format!(
                                    "Drop of a projection of {base:?} is unsupported; \
                                     the local must have a Profile v2 layout"
                                ));
                            }
                            let leaf =
                                check_place(&local_tys, place, "drop", false, false, !tuple_path)?;
                            if !leaf.is_supported_v2_local() || !leaf.needs_drop_v2() {
                                return Err(format!(
                                    "Drop of a projection of type {leaf:?} is unsupported; \
                                     the dropped type must be a supported local type \
                                     with drop glue"
                                ));
                            }
                        }
                        _ => {
                            return Err("Drop place must be an unprojected local, a local \
                                        or a dereference of `&mut T` followed by field \
                                        and index projections"
                                .into());
                        }
                    }
                    check_normal_edge(block.cleanup, *target)?;
                    check_unwind(*unwind)?;
                }
                Terminator::Ret => {
                    if block.cleanup {
                        return Err("Return terminator in cleanup block is unsupported".into());
                    }
                }
                Terminator::UnwindResume => {
                    if !block.cleanup {
                        return Err(
                            "UnwindResume terminator outside cleanup block is unsupported".into(),
                        );
                    }
                }
                Terminator::Unreachable | Terminator::Unsupported => {}
            }
            Ok(())
        };
        let has_iterator = local_tys.iter().any(Ty::contains_iterator);
        if mode == AliasingMode::NoAliasingV2 && has_iterator {
            check_sites(
                blocks,
                |stmt| super::iterators::check_statement(local_tys, stmt),
                |block| super::iterators::check_terminator(local_tys, block),
                errors.as_deref_mut(),
            )?;
        }
        check_sites(blocks, check_statement, check_terminator, errors)
    }

    pub fn with_tb_local_facts(
        mut self,
        facts: Vec<(usize, TbLocalFacts)>,
    ) -> Result<Self, String> {
        if facts.is_empty() {
            self.tb_local_facts = facts;
            return Ok(self);
        }
        if self.aliasing_mode != AliasingMode::TreeBorrowsV3 {
            return Err(
                "TbProgramMeta local facts are only valid under AliasingMode::TreeBorrowsV3"
                    .into(),
            );
        }
        let mut seen = BTreeSet::new();
        for (lid, _) in &facts {
            if *lid >= self.local_tys.len() {
                return Err(format!(
                    "TbLocalFacts local index _{lid} out of bounds for {} locals",
                    self.local_tys.len()
                ));
            }
            if !seen.insert(*lid) {
                return Err(format!("duplicate TbLocalFacts entry for local _{lid}"));
            }
        }
        self.tb_local_facts = facts;
        Ok(self)
    }

    pub fn tb_local_facts(&self) -> &[(usize, TbLocalFacts)] {
        &self.tb_local_facts
    }

    pub fn with_tb_struct_field_facts(
        mut self,
        facts: Vec<((u32, usize), TbLocalFacts)>,
    ) -> Result<Self, String> {
        if facts.is_empty() {
            self.tb_struct_field_facts = facts;
            return Ok(self);
        }
        if self.aliasing_mode != AliasingMode::TreeBorrowsV3 {
            return Err(
                "TbProgramMeta struct field facts are only valid under AliasingMode::TreeBorrowsV3"
                    .into(),
            );
        }
        let mut seen = BTreeSet::new();
        for (key, _) in &facts {
            if !seen.insert(*key) {
                return Err(format!("duplicate TbLocalFacts entry for struct field {key:?}"));
            }
        }
        self.tb_struct_field_facts = facts;
        Ok(self)
    }

    pub fn tb_struct_field_facts(&self) -> &[((u32, usize), TbLocalFacts)] {
        &self.tb_struct_field_facts
    }

    /// Records whether a local leads to a `Vec` with an `UnsafeCell` inside or
    /// around it. Refuses that next to raw-pointer locals, because no run of
    /// such a body could end (`Trusted.MirSemantics.tbCallerSafe`).
    pub fn with_tb_cell_vecs(mut self, cell_vecs: bool) -> Result<Self, String> {
        if !cell_vecs {
            return Ok(self);
        }
        if self.aliasing_mode != AliasingMode::TreeBorrowsV3 {
            return Err("TbProgramMeta is only valid under AliasingMode::TreeBorrowsV3".into());
        }
        let fake_meta_locals =
            collect_fake_ptr_metadata_locals_v2(self.arg_count, &self.local_tys, &self.blocks);
        let mut locals = self.local_tys.iter().enumerate();
        if locals.any(|(idx, ty)| ty.has_raw_ptr_tb() && !fake_meta_locals.contains(&idx)) {
            return Err("body mixes raw-pointer locals and a Vec with an UnsafeCell inside or \
                 around it, which Profile v3 Tree Borrows refuses because it does not track \
                 such cells"
                .to_string());
        }
        self.tb_cell_vecs = true;
        Ok(self)
    }

    pub fn tb_cell_vecs(&self) -> bool {
        self.tb_cell_vecs
    }

    /// Whether the body has type metadata other than the default
    /// (`Trusted.MirAst.TbTypeMeta`).
    pub fn has_tb_type_meta(&self) -> bool {
        !self.tb_local_facts.is_empty()
            || !self.tb_struct_field_facts.is_empty()
            || self.tb_cell_vecs
    }

    pub fn arg_count(&self) -> usize {
        self.arg_count
    }

    pub fn is_unsafe(&self) -> bool {
        self.is_unsafe
    }

    pub fn is_external(&self) -> bool {
        self.is_external
    }

    pub const fn abi(&self) -> AbiKind {
        self.abi
    }

    pub fn vtables(&self) -> &[VTableDesc] {
        &self.vtables
    }

    pub fn local_tys(&self) -> &[Ty] {
        &self.local_tys
    }

    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// Whether this body requires Profile v2 execution rules
    /// (`mir_profile_version = 2`).
    #[cfg(test)]
    pub fn uses_profile_v2(&self) -> bool {
        self.profile_v2_trigger().is_some()
    }

    /// The first construct in this body that requires Profile v2 execution
    /// rules, described for diagnostics, or `None` if the body stays in
    /// Profile v1.
    ///
    /// [`super::Program::try_new_with_options_and_vtables`] names this
    /// construct when it refuses a Profile v1 call, so users can find which
    /// body selected Profile v2.
    pub fn profile_v2_trigger(&self) -> Option<String> {
        if !self.target_feature.is_empty() {
            return Some("target-feature entry obligation".into());
        }
        if self.is_external {
            return Some("external stub declaration".into());
        }
        if !self.vtables.is_empty() {
            return Some("body carries trait-object vtable descriptors".into());
        }
        let v2_local = self.local_tys.iter().enumerate().find(|(_, ty)| ty.is_profile_v2());
        if let Some((idx, ty)) = v2_local {
            return Some(format!("local _{idx} has Profile v2 type {ty:?}"));
        }
        for (bb, block) in self.blocks.iter().enumerate() {
            if block.cleanup {
                return Some(format!("bb{bb}: cleanup block"));
            }
            for (idx, stmt) in block.statements.iter().enumerate() {
                match stmt {
                    Statement::AssignPlace { .. } => {
                        return Some(format!("bb{bb}[{idx}]: assignment to a projected place"));
                    }
                    // Profile v1 faults on a projected `PlaceMention`.
                    Statement::PlaceMentionPlace { .. } => {
                        return Some(format!("bb{bb}[{idx}]: projected `PlaceMention`"));
                    }
                    // Profile v1 faults on statement intrinsics.
                    Statement::IntrinsicAssume { .. } => {
                        return Some(format!("bb{bb}[{idx}]: `Intrinsic::Assume`"));
                    }
                    Statement::IntrinsicCopyNonoverlapping { .. } => {
                        return Some(format!("bb{bb}[{idx}]: `Intrinsic::CopyNonOverlapping`"));
                    }
                    Statement::SetDiscriminant { .. } => {
                        return Some(format!("bb{bb}[{idx}]: `SetDiscriminant`"));
                    }
                    Statement::Assign { value, .. } => match value {
                        Rvalue::Use { operand, .. } => {
                            if operand.is_profile_v2() {
                                return Some(format!("bb{bb}[{idx}]: `Use` of {operand:?}"));
                            }
                        }
                        Rvalue::Binary { op, left, right } => {
                            if *op == BinOp::Offset || left.is_profile_v2() || right.is_profile_v2()
                            {
                                return Some(format!(
                                    "bb{bb}[{idx}]: binary `{op:?}` of {left:?}, {right:?}"
                                ));
                            }
                        }
                        Rvalue::Unary { op, operand } => {
                            if *op == UnOp::PtrMetadata || operand.is_profile_v2() {
                                return Some(format!(
                                    "bb{bb}[{idx}]: unary `{op:?}` of {operand:?}"
                                ));
                            }
                        }
                        Rvalue::Cast { cast_kind, operand, ty } => {
                            if *cast_kind != CastKind::IntToInt
                                || operand.is_profile_v2()
                                || ty.is_profile_v2()
                            {
                                return Some(format!(
                                    "bb{bb}[{idx}]: `{cast_kind:?}` cast of {operand:?} to {ty:?}"
                                ));
                            }
                        }
                        Rvalue::Discriminant { place } => {
                            if !place.projection.is_empty() {
                                return Some(format!(
                                    "bb{bb}[{idx}]: `Discriminant` of projected {place:?}"
                                ));
                            }
                        }
                        Rvalue::UseRetag { .. }
                        | Rvalue::Ref { .. }
                        | Rvalue::AddressOf { .. }
                        | Rvalue::FakeAddressOf { .. }
                        | Rvalue::AggregateTuple { .. }
                        | Rvalue::AggregateArray { .. }
                        | Rvalue::AggregateStruct { .. }
                        | Rvalue::AggregateUnion { .. }
                        | Rvalue::AggregateRawPtr { .. }
                        | Rvalue::ReifyFnPtr { .. }
                        | Rvalue::Repeat { .. }
                        | Rvalue::AggregateRangeTo { .. }
                        | Rvalue::AggregateRangeFrom { .. }
                        | Rvalue::AggregateRange { .. }
                        | Rvalue::AggregateOption { .. }
                        | Rvalue::AggregateAdtEnum { .. }
                        | Rvalue::AggregateOrdering { .. } => {
                            return Some(format!("bb{bb}[{idx}]: rvalue {value:?}"));
                        }
                    },
                    Statement::StorageLive { .. }
                    | Statement::StorageDead { .. }
                    | Statement::PlaceMention { .. }
                    | Statement::Nop => {}
                }
            }
            match &block.terminator {
                Terminator::SwitchInt { operand, .. } => {
                    if operand.is_profile_v2() {
                        return Some(format!("bb{bb} terminator: `SwitchInt` on {operand:?}"));
                    }
                }
                // Profile v1 `evalTerminator` already models `Assert` for
                // primitive conditions with `lean-miri` correspondence
                // (`CanaryD17AssertPanicAbortClaim`); route to Profile v2 only
                // when `cond` requires Profile v2 or `msg` is an optional
                // arithmetic overflow assert outside Profile v1's domain.
                Terminator::Assert { cond, msg, unwind, .. } => {
                    if matches!(unwind, UnwindAction::Cleanup { .. })
                        || cond.is_profile_v2()
                        || !matches!(
                            msg,
                            AssertKind::DivByZero
                                | AssertKind::RemByZero
                                | AssertKind::Overflow { op: BinOp::Div | BinOp::Rem }
                                | AssertKind::BoundsCheck
                                | AssertKind::MisalignedPtrDeref
                                | AssertKind::NullPtrDeref
                        )
                    {
                        return Some(format!(
                            "bb{bb} terminator: `Assert` ({msg:?}, {unwind:?}) on {cond:?}"
                        ));
                    }
                }
                Terminator::CoreCall { op, .. } => {
                    return Some(format!("bb{bb} terminator: core call {op:?}"));
                }
                Terminator::CallNe { eq_callee, .. } => {
                    return Some(format!(
                        "bb{bb} terminator: `PartialEq::ne` via body {eq_callee}"
                    ));
                }
                Terminator::CallVia { via, callee, .. } => {
                    return Some(format!("bb{bb} terminator: `{via:?}` via body {callee}"));
                }
                Terminator::VtableCall { trait_id, slot_idx, .. } => {
                    return Some(format!(
                        "bb{bb} terminator: virtual call on trait {trait_id} slot {slot_idx}"
                    ));
                }
                Terminator::CallIndirect { .. } => {
                    return Some(format!("bb{bb} terminator: indirect fn-pointer call"));
                }
                Terminator::OsSync { eff, .. } => {
                    return Some(format!("bb{bb} terminator: OS sync {eff:?}"));
                }
                Terminator::Drop { place, .. } => {
                    return Some(format!("bb{bb} terminator: `Drop` of {place:?}"));
                }
                Terminator::UnwindResume => {
                    return Some(format!("bb{bb} terminator: `UnwindResume`"));
                }
                // Intra-crate calls and `core::num` sysroot calls are admitted
                // in both profiles unless they carry a cleanup unwind edge. A
                // `Call` whose callee is an `unsafe fn` selects Profile v2 in
                // `Program::try_new_with_options_mode_and_vtables`, where the
                // callee body executes and call-site safety preconditions are
                // discharged.
                Terminator::Call { unwind, .. } | Terminator::SysrootCall { unwind, .. } => {
                    if matches!(unwind, UnwindAction::Cleanup { .. }) {
                        return Some(format!(
                            "bb{bb} terminator: call with `UnwindAction::Cleanup`"
                        ));
                    }
                }
                Terminator::Goto { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::Unsupported => {}
            }
        }
        None
    }

    pub fn callees(&self) -> &BTreeSet<String> {
        &self.callees
    }

    /// Deterministic AST-node weight used for sharding budgets, counting local
    /// types, basic blocks, and exact `_root_.String.ofList` and
    /// `_root_.Char.ofNat` identity chunk nodes matching `lean.rs`.
    pub fn ast_nodes(&self) -> usize {
        self.identity_ast_nodes()
            + self.local_tys.iter().map(Ty::ast_nodes).sum::<usize>()
            + self.blocks.iter().map(Block::ast_nodes).sum::<usize>()
            + self.vtables.iter().map(VTableDesc::ast_nodes).sum::<usize>()
    }

    pub(super) fn identity_ast_nodes(&self) -> usize {
        let id_chars = self.identity.chars().count();
        if id_chars == 0 {
            return 1;
        }
        // Matches `lean::identity_at`: 16-char `_root_.String.ofList` chunks
        // joined by `Trusted.MirAst.stringAppend`, with one
        // `(_root_.Char.ofNat n)` term per Unicode scalar character.
        let chunks = id_chars.div_ceil(16);
        1 + (2 * chunks - 1) + 2 * id_chars
    }

    /// Record every nominal [`super::EnumTy::id`] referenced anywhere in this
    /// body.
    ///
    /// Exhaustive matching guarantees that any future statement, rvalue,
    /// operand, or terminator variant carrying a [`Ty`] must update this
    /// traversal so emitted enum keys cannot bypass collision checks.
    pub fn collect_enum_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_ty(&mut |ty| ty.collect_enum_ids(out));
    }

    /// Record every nominal [`super::types::StructLayout::id`] referenced
    /// anywhere in this body.
    pub fn collect_struct_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_ty(&mut |ty| ty.collect_struct_ids(out));
    }

    /// Collect every synthetic (non-local) struct in this body.
    pub fn collect_synthetic_structs(&self, out: &mut Vec<StructTy>) {
        self.for_each_ty(&mut |ty| ty.collect_synthetic_structs(out));
    }

    pub fn collect_synthetic_unions(&self, out: &mut Vec<super::UnionTy>) {
        self.for_each_ty(&mut |ty| ty.collect_synthetic_unions(out));
    }

    /// Collect every non-nominal keyed enum in this body
    /// ([`Ty::collect_keyed_enums`]).
    pub fn collect_keyed_enums(&self, out: &mut Vec<KeyedEnum>) {
        self.for_each_ty(&mut |ty| ty.collect_keyed_enums(out));
    }

    /// Record every `trait_id` referenced by any `DynTrait`, `DynMetadata`, or
    /// `Terminator::VtableCall` in this body, mirroring
    /// `Trusted.MirSemantics.bodyDynTraitIdsAdmittedV2`.
    pub fn collect_dyn_trait_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_ty(&mut |ty| ty.collect_dyn_trait_ids(out));
        for block in &self.blocks {
            if let Terminator::VtableCall { trait_id, .. } = &block.terminator {
                out.insert(*trait_id);
            }
        }
    }

    /// Visit every type written in this body: local types, projection field
    /// types, constant types, and the types carried by rvalues and core calls.
    pub(super) fn for_each_ty(&self, f: &mut dyn FnMut(&Ty)) {
        for vt in &self.vtables {
            f(&vt.concrete_ty);
        }
        self.for_each_body_ty(f);
    }

    /// Visit only this body's types, excluding program-wide vtables.
    pub(super) fn for_each_body_ty(&self, f: &mut dyn FnMut(&Ty)) {
        for ty in &self.local_tys {
            f(ty);
        }
        for block in &self.blocks {
            for stmt in &block.statements {
                let (place_opt, value_opt) = match stmt {
                    Statement::Assign { value, .. } => (None, Some(value)),
                    Statement::AssignPlace { place, value } => (Some(place), Some(value)),
                    Statement::PlaceMentionPlace { place }
                    | Statement::SetDiscriminant { place, .. } => (Some(place), None),
                    Statement::IntrinsicAssume { cond } => {
                        cond.for_each_ty(f);
                        (None, None)
                    }
                    Statement::IntrinsicCopyNonoverlapping {
                        elem,
                        src,
                        dst,
                        count,
                    } => {
                        f(elem);
                        src.for_each_ty(f);
                        dst.for_each_ty(f);
                        count.for_each_ty(f);
                        (None, None)
                    }
                    Statement::StorageLive { .. }
                    | Statement::StorageDead { .. }
                    | Statement::PlaceMention { .. }
                    | Statement::Nop => (None, None),
                };
                if let Some(p) = place_opt {
                    p.for_each_ty(f);
                }
                if let Some(value) = value_opt {
                    match value {
                        Rvalue::Use { operand, .. }
                        | Rvalue::UseRetag { operand }
                        | Rvalue::Unary { operand, .. } => operand.for_each_ty(f),
                        Rvalue::Binary { left, right, .. } => {
                            left.for_each_ty(f);
                            right.for_each_ty(f);
                        }
                        Rvalue::Cast { operand, ty, .. } => {
                            operand.for_each_ty(f);
                            f(ty);
                        }
                        Rvalue::Ref { place, .. }
                        | Rvalue::AddressOf { place, .. }
                        | Rvalue::FakeAddressOf { place }
                        | Rvalue::Discriminant { place } => place.for_each_ty(f),
                        Rvalue::AggregateTuple { fields } => {
                            for op in fields {
                                op.for_each_ty(f);
                            }
                        }
                        Rvalue::AggregateArray { elem_ty: ty, elems: ops }
                        | Rvalue::AggregateStruct { ty, fields: ops }
                        | Rvalue::AggregateAdtEnum { ty, fields: ops, .. } => {
                            f(ty);
                            for op in ops {
                                op.for_each_ty(f);
                            }
                        }
                        Rvalue::AggregateUnion { union_ty, val, .. } => {
                            f(union_ty);
                            val.for_each_ty(f);
                        }
                        Rvalue::AggregateRawPtr { pointee_ty, data_ptr, meta, .. } => {
                            f(pointee_ty);
                            data_ptr.for_each_ty(f);
                            meta.for_each_ty(f);
                        }
                        Rvalue::ReifyFnPtr { operand, ty, .. } => {
                            f(ty);
                            operand.for_each_ty(f);
                        }
                        Rvalue::Repeat { operand, elem_ty, .. }
                        | Rvalue::AggregateRangeTo { elem_ty, end: operand }
                        | Rvalue::AggregateRangeFrom { elem_ty, start: operand } => {
                            f(elem_ty);
                            operand.for_each_ty(f);
                        }
                        Rvalue::AggregateRange { elem_ty, start, end } => {
                            f(elem_ty);
                            start.for_each_ty(f);
                            end.for_each_ty(f);
                        }
                        Rvalue::AggregateOption { inner_ty, payload, .. } => {
                            f(inner_ty);
                            if let Some(op) = payload {
                                op.for_each_ty(f);
                            }
                        }
                        Rvalue::AggregateOrdering { .. } => {}
                    }
                }
            }
            match &block.terminator {
                Terminator::SwitchInt { operand, .. } => operand.for_each_ty(f),
                Terminator::Assert { cond, .. } => cond.for_each_ty(f),
                Terminator::CoreCall { op, args, dst, .. } => {
                    match op {
                        CoreCallOp::PtrAdd { pointee: ty, .. }
                        | CoreCallOp::PtrOffset { pointee: ty, .. }
                        | CoreCallOp::PtrSub { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingOffset { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingAdd { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingSub { pointee: ty, .. }
                        | CoreCallOp::PtrByteOffset { pointee: ty, .. }
                        | CoreCallOp::PtrByteAdd { pointee: ty, .. }
                        | CoreCallOp::PtrByteSub { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingByteOffset { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingByteAdd { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingByteSub { pointee: ty, .. }
                        | CoreCallOp::PtrIsNull { pointee: ty, .. }
                        | CoreCallOp::PtrNull { pointee: ty, .. }
                        | CoreCallOp::PtrSliceFromRawParts { elem: ty, .. }
                        | CoreCallOp::PtrIsAligned { pointee: ty, .. }
                        | CoreCallOp::PtrAlignOffset { pointee: ty, .. }
                        | CoreCallOp::PtrReadUnaligned { ty, .. }
                        | CoreCallOp::PtrWriteUnaligned { ty }
                        | CoreCallOp::PtrCopyNonoverlapping { elem: ty, .. }
                        | CoreCallOp::PtrCopyFromNonoverlapping { elem: ty }
                        | CoreCallOp::PtrRead { ty, .. }
                        | CoreCallOp::PtrWrite { ty }
                        | CoreCallOp::PtrCopy { elem: ty, .. }
                        | CoreCallOp::PtrCopyFrom { elem: ty }
                        | CoreCallOp::PtrSwap { ty }
                        | CoreCallOp::NonNullNewUnchecked { pointee: ty }
                        | CoreCallOp::MemReplace { ty }
                        | CoreCallOp::MemSwap { ty }
                        | CoreCallOp::ManuallyDropNew { ty }
                        | CoreCallOp::ManuallyDropIntoInner { ty }
                        | CoreCallOp::ManuallyDropDeref { ty, .. }
                        | CoreCallOp::MaybeUninitUninit { ty }
                        | CoreCallOp::MaybeUninitNew { ty }
                        | CoreCallOp::MaybeUninitZeroed { ty }
                        | CoreCallOp::MaybeUninitWrite { ty }
                        | CoreCallOp::MaybeUninitAsPtr { ty }
                        | CoreCallOp::MaybeUninitAsMutPtr { ty }
                        | CoreCallOp::MaybeUninitAssumeInit { ty }
                        | CoreCallOp::MaybeUninitAssumeInitRead { ty }
                        | CoreCallOp::MaybeUninitAssumeInitRef { ty }
                        | CoreCallOp::MaybeUninitAssumeInitMut { ty }
                        | CoreCallOp::DefaultVal { ty }
                        | CoreCallOp::MemSizeOf { ty }
                        | CoreCallOp::MemZeroed { ty }
                        | CoreCallOp::SimdSplat { ty }
                        | CoreCallOp::SimdFromArray { ty }
                        | CoreCallOp::SimdToArray { ty }
                        | CoreCallOp::X86MulEpu32 { ty }
                        | CoreCallOp::X86Set1Epi32 { ty }
                        | CoreCallOp::X86SetEpi64 { ty }
                        | CoreCallOp::X86SrliEpi64 { ty, .. }
                        | CoreCallOp::X86SlliEpi64 { ty, .. }
                        | CoreCallOp::X86ShuffleEpi32 { ty, .. }
                        | CoreCallOp::NeonLd1 { ty }
                        | CoreCallOp::NeonSt1 { ty }
                        | CoreCallOp::SimdAdd { ty }
                        | CoreCallOp::SimdSub { ty }
                        | CoreCallOp::SimdMul { ty }
                        | CoreCallOp::SimdDiv { ty }
                        | CoreCallOp::SimdRem { ty }
                        | CoreCallOp::SimdShl { ty }
                        | CoreCallOp::SimdShr { ty }
                        | CoreCallOp::SimdAnd { ty }
                        | CoreCallOp::SimdOr { ty }
                        | CoreCallOp::SimdXor { ty }
                        | CoreCallOp::SimdEq { ty }
                        | CoreCallOp::SimdNe { ty }
                        | CoreCallOp::SimdLt { ty }
                        | CoreCallOp::SimdLe { ty }
                        | CoreCallOp::SimdGt { ty }
                        | CoreCallOp::SimdGe { ty }
                        | CoreCallOp::MemSizeOfVal { pointee: ty }
                        | CoreCallOp::MemAlignOfVal { pointee: ty }
                        | CoreCallOp::BoxNew { pointee: ty }
                        | CoreCallOp::ArrayEq { elem: ty, .. }
                        | CoreCallOp::SliceFirstChunk { elem: ty, .. }
                        | CoreCallOp::SliceLastChunk { elem: ty, .. }
                        | CoreCallOp::SliceAsChunks { elem: ty, .. }
                        | CoreCallOp::ArrayRefTryFromSlice { elem: ty, .. }
                        | CoreCallOp::ArrayTryFromSlice { elem: ty, .. }
                        | CoreCallOp::SliceIndexRange { elem: ty, .. }
                        | CoreCallOp::SliceIndexRangeFrom { elem: ty, .. }
                        | CoreCallOp::SliceIndexRangeTo { elem: ty, .. }
                        | CoreCallOp::SliceLast { elem: ty }
                        | CoreCallOp::SliceGet { elem: ty }
                        | CoreCallOp::SliceGetRange { elem: ty }
                        | CoreCallOp::SliceCopyFromSlice { elem: ty }
                        | CoreCallOp::SliceCopyWithin { elem: ty }
                        | CoreCallOp::SliceAsChunksMut { elem: ty, .. }
                        | CoreCallOp::SliceIsEmpty { elem: ty }
                        | CoreCallOp::SliceSplitAt { elem: ty, .. }
                        | CoreCallOp::SliceAsPtr { elem: ty }
                        | CoreCallOp::SliceAsMutPtr { elem: ty }
                        | CoreCallOp::SliceFromRawParts { elem: ty }
                        | CoreCallOp::SliceFromRawPartsMut { elem: ty }
                        | CoreCallOp::OptionIsSome { inner: ty }
                        | CoreCallOp::OptionIsNone { inner: ty }
                        | CoreCallOp::OptionTake { inner: ty }
                        | CoreCallOp::OptionBorrow { inner: ty, .. }
                        | CoreCallOp::OptionExpect { inner: ty }
                        | CoreCallOp::OptionUnwrap { inner: ty }
                        | CoreCallOp::TryBranchOption { inner: ty }
                        | CoreCallOp::FromResidualOption { inner: ty }
                        | CoreCallOp::VecNew { elem: ty }
                        | CoreCallOp::VecWithCapacity { elem: ty }
                        | CoreCallOp::VecAsPtr { elem: ty, .. }
                        | CoreCallOp::PartialEqNe { ty }
                        | CoreCallOp::ScalarClone { ty }
                        | CoreCallOp::UnsafeCellNew { inner: ty }
                        | CoreCallOp::UnsafeCellGet { inner: ty }
                        | CoreCallOp::UnsafeCellRawGet { inner: ty }
                        | CoreCallOp::UnsafeCellGetMut { inner: ty }
                        | CoreCallOp::UnsafeCellIntoInner { inner: ty }
                        | CoreCallOp::AtomicNew { inner: ty }
                        | CoreCallOp::AtomicLoad { inner: ty }
                        | CoreCallOp::AtomicStore { inner: ty }
                        | CoreCallOp::AtomicSwap { inner: ty }
                        | CoreCallOp::AtomicCompareExchange { inner: ty }
                        | CoreCallOp::AtomicCompareExchangeWeak { inner: ty }
                        | CoreCallOp::AtomicFetchAdd { inner: ty }
                        | CoreCallOp::AtomicFetchSub { inner: ty }
                        | CoreCallOp::AtomicFetchAnd { inner: ty }
                        | CoreCallOp::AtomicFetchOr { inner: ty }
                        | CoreCallOp::AtomicFetchXor { inner: ty }
                        | CoreCallOp::AtomicFetchMax { inner: ty }
                        | CoreCallOp::AtomicFetchMin { inner: ty }
                        | CoreCallOp::AtomicAsPtr { inner: ty }
                        | CoreCallOp::AtomicGetMut { inner: ty }
                        | CoreCallOp::AtomicIntoInner { inner: ty }
                        | CoreCallOp::CellNew { inner: ty }
                        | CoreCallOp::CellAsPtr { inner: ty }
                        | CoreCallOp::CellGet { inner: ty }
                        | CoreCallOp::CellSet { inner: ty }
                        | CoreCallOp::CellReplace { inner: ty }
                        | CoreCallOp::CellGetMut { inner: ty }
                        | CoreCallOp::CellIntoInner { inner: ty } => f(ty),
                        CoreCallOp::TryBranchResult { ok, err }
                        | CoreCallOp::FromResidualResult { ok, err }
                        | CoreCallOp::ResultIsOk { ok_ty: ok, err_ty: err }
                        | CoreCallOp::ResultIsErr { ok_ty: ok, err_ty: err }
                        | CoreCallOp::ResultUnwrap { ok_ty: ok, err_ty: err } => {
                            f(ok);
                            f(err);
                        }
                        CoreCallOp::SliceLen
                        | CoreCallOp::SliceGetUncheckedRangeTo
                        | CoreCallOp::SliceGetUncheckedRangeFrom
                        | CoreCallOp::SliceGetUncheckedRange
                        | CoreCallOp::SliceGetUncheckedIndex
                        | CoreCallOp::NumIsMultipleOf(_)
                        | CoreCallOp::NumNextMultipleOf(_)
                        | CoreCallOp::NumDivCeil(_)
                        | CoreCallOp::NumMidpoint(_)
                        | CoreCallOp::NumCheckedAdd(_)
                        | CoreCallOp::NumCheckedMul(_)
                        | CoreCallOp::NumCheckedSub(_)
                        | CoreCallOp::NumCheckedShl(_)
                        | CoreCallOp::NumSaturatingAdd(_)
                        | CoreCallOp::NumSaturatingSub(_)
                        | CoreCallOp::NumSaturatingMul(_)
                        | CoreCallOp::NumWrappingShl(_)
                        | CoreCallOp::NumWrappingShr(_)
                        | CoreCallOp::NumRotateLeft(_)
                        | CoreCallOp::NumRotateRight(_)
                        | CoreCallOp::NumLeadingZeros(_)
                        | CoreCallOp::NumCountOnes(_)
                        | CoreCallOp::NumTrailingZeros(_)
                        | CoreCallOp::NumCountZeros(_)
                        | CoreCallOp::NumSwapBytes(_)
                        | CoreCallOp::NumReverseBits(_)
                        | CoreCallOp::NumToLe(_)
                        | CoreCallOp::NumFromLe(_)
                        | CoreCallOp::NumToBe(_)
                        | CoreCallOp::NumFromBe(_)
                        | CoreCallOp::NumNextPowerOfTwo(_)
                        | CoreCallOp::NumIsPowerOfTwo(_)
                        | CoreCallOp::NonZeroGet(_)
                        | CoreCallOp::NonZeroNew(_)
                        | CoreCallOp::NonZeroNewUnchecked(_)
                        | CoreCallOp::NumOverflowingAdd(_)
                        | CoreCallOp::NumOverflowingSub(_)
                        | CoreCallOp::NumOverflowingMul(_)
                        | CoreCallOp::CmpMin(_)
                        | CoreCallOp::CmpMax(_)
                        | CoreCallOp::CmpClamp(_)
                        | CoreCallOp::SliceSortByKey { .. }
                        | CoreCallOp::RangeInclusiveNew
                        | CoreCallOp::RangeRev
                        | CoreCallOp::OptionFallback { .. }
                        | CoreCallOp::ResultMapSome
                        | CoreCallOp::BoolThenSome
                        | CoreCallOp::RangeIntoIter
                        | CoreCallOp::RangeNext
                        | CoreCallOp::BoundAsRef
                        | CoreCallOp::BoundMapBytes
                        | CoreCallOp::RangeFullBound
                        | CoreCallOp::RangeKeyBound { .. }
                        | CoreCallOp::BorrowKey
                        | CoreCallOp::VecIndexFull
                        | CoreCallOp::SliceToVecBytes
                        | CoreCallOp::IterChain
                        | CoreCallOp::RangeIsEmpty
                        | CoreCallOp::OptionOrRange
                        | CoreCallOp::VecIsEmpty
                        | CoreCallOp::VecClearWord
                        | CoreCallOp::VecTakeWord
                        | CoreCallOp::SliceFirstWord
                        | CoreCallOp::SliceReverseWord
                        | CoreCallOp::OptionGtWordRef
                        | CoreCallOp::OptionEqWordRef
                        | CoreCallOp::DequeExtend
                        | CoreCallOp::DequePushFront
                        | CoreCallOp::DequeReserve
                        | CoreCallOp::DequeLen
                        | CoreCallOp::VecExtendMove
                        | CoreCallOp::OptionMapToVec
                        | CoreCallOp::VecIntoIterNextBack
                        | CoreCallOp::VecIntoIterRev
                        | CoreCallOp::OptionVecAsDeref
                        | CoreCallOp::OptionCloneVec
                        | CoreCallOp::SliceLastMut
                        | CoreCallOp::VecPop
                        | CoreCallOp::SliceToVecUsize
                        | CoreCallOp::ArcCloneBytes
                        | CoreCallOp::ArcAsBytes
                        | CoreCallOp::ArcServiceRef
                        | CoreCallOp::StrToString
                        | CoreCallOp::StringAsStr
                        | CoreCallOp::CowAsBytes
                        | CoreCallOp::CowClone
                        | CoreCallOp::CowFromSlice
                        | CoreCallOp::CowFromVec
                        | CoreCallOp::CowIdentity
                        | CoreCallOp::CowIntoOwned
                        | CoreCallOp::VecIntoIter
                        | CoreCallOp::VecCollectOwned
                        | CoreCallOp::VecIntoIterNext
                        | CoreCallOp::SliceTake
                        | CoreCallOp::SliceTakeWhile
                        | CoreCallOp::SliceMap
                        | CoreCallOp::RangeLen
                        | CoreCallOp::RangeClone
                        | CoreCallOp::SliceWindows
                        | CoreCallOp::SliceIter
                        | CoreCallOp::SliceIntoIter
                        | CoreCallOp::SliceEnumerate
                        | CoreCallOp::SliceZip
                        | CoreCallOp::SliceChunksExact
                        | CoreCallOp::SliceNext
                        | CoreCallOp::Iterator { .. }
                        | CoreCallOp::UsizeUncheckedSub
                        | CoreCallOp::IntToLeBytes { .. }
                        | CoreCallOp::IntFromLeBytes { .. }
                        | CoreCallOp::IntToBeBytes { .. }
                        | CoreCallOp::IntFromBeBytes { .. }
                        | CoreCallOp::IntToNeBytes { .. }
                        | CoreCallOp::IntFromNeBytes { .. }
                        | CoreCallOp::IntFrom { .. }
                        | CoreCallOp::IntTryFrom { .. }
                        | CoreCallOp::StrAsBytes
                        | CoreCallOp::X86Detect { .. }
                        | CoreCallOp::X86 { .. }
                        | CoreCallOp::NeonDetect
                        | CoreCallOp::NeonReinterpretU64U8
                        | CoreCallOp::NeonReinterpretU32U8
                        | CoreCallOp::NeonUzp1U32
                        | CoreCallOp::NeonUzp2U32
                        | CoreCallOp::NeonGetLowU32
                        | CoreCallOp::NeonMovnU64
                        | CoreCallOp::NeonShrnU64 { .. }
                        | CoreCallOp::NeonExtU64 { .. }
                        | CoreCallOp::NeonShrU64 { .. }
                        | CoreCallOp::NeonShlU64 { .. }
                        | CoreCallOp::NeonMullU32
                        | CoreCallOp::NeonMlalU32
                        | CoreCallOp::NeonMlalHighU32
                        | CoreCallOp::FmtWriteStr
                        | CoreCallOp::PtrCast { .. }
                        | CoreCallOp::VecLen
                        | CoreCallOp::VecPush
                        | CoreCallOp::VecPushPath
                        | CoreCallOp::VecResize
                        | CoreCallOp::VecExtendFromSlice
                        | CoreCallOp::VecIndex
                        | CoreCallOp::VecIndexRange
                        | CoreCallOp::VecIndexMut
                        | CoreCallOp::VecDeref
                        | CoreCallOp::VecDerefMut
                        | CoreCallOp::VecReserve
                        | CoreCallOp::BoxFromVec
                        | CoreCallOp::BoxDeref
                        | CoreCallOp::BoxDerefMut
                        | CoreCallOp::BoxClone
                        | CoreCallOp::PanicAbort
                        | CoreCallOp::RefIntPartialEq { .. }
                        | CoreCallOp::RefIntOrdCmp { .. }
                        | CoreCallOp::ByteSliceCmp { .. }
                        | CoreCallOp::OrderingTest { .. }
                        | CoreCallOp::OrderingEq { .. }
                        | CoreCallOp::ArrayAsSlice
                        | CoreCallOp::SliceAsRefBytes
                        | CoreCallOp::UnitPartialEq { .. }
                        | CoreCallOp::AtomicFence
                        | CoreCallOp::AtomicCompilerFence
                        | CoreCallOp::SpinLoop => {}
                        CoreCallOp::Slice { op } => op.types().into_iter().for_each(&mut *f),
                        CoreCallOp::Vec { op } => op.types().into_iter().for_each(&mut *f),
                        CoreCallOp::Structural { op } => op.types().into_iter().for_each(&mut *f),
                        CoreCallOp::BtreeSet { op } => op.types().into_iter().for_each(&mut *f),
                    }
                    for a in args {
                        a.for_each_ty(f);
                    }
                    dst.for_each_ty(f);
                }
                Terminator::OsSync { args, dst, .. } => {
                    for a in args {
                        a.for_each_ty(f);
                    }
                    dst.for_each_ty(f);
                }
                Terminator::Call { args, .. }
                | Terminator::CallNe { args, .. }
                | Terminator::SysrootCall { args, .. }
                | Terminator::VtableCall { args, .. } => {
                    for a in args {
                        a.for_each_ty(f);
                    }
                }
                Terminator::CallIndirect { func, args, .. } => {
                    func.for_each_ty(f);
                    for a in args {
                        a.for_each_ty(f);
                    }
                }
                Terminator::CallVia { via, args, .. } => {
                    match via {
                        CallVia::OptionMap
                        | CallVia::BoolThen
                        | CallVia::BoundMap
                        | CallVia::ResultAndThen
                        | CallVia::ResultInspectErr
                        | CallVia::OptionInsertWith
                        | CallVia::OptionNoneOr
                        | CallVia::OptionMapOr
                        | CallVia::WindowsAll
                        | CallVia::PathCollect { .. }
                        | CallVia::CollectMap
                        | CallVia::MapNext
                        | CallVia::ChainNext { .. }
                        | CallVia::ExtendMap
                        | CallVia::MappedSum
                        | CallVia::PrefixCount
                        | CallVia::RefPartialEq { .. }
                        | CallVia::PartialOrd { .. } => {}
                        CallVia::BoxClone { pointee } => f(pointee),
                    }
                    for a in args {
                        a.for_each_ty(f);
                    }
                }
                Terminator::Drop { place, .. } => place.for_each_ty(f),
                Terminator::Goto { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::UnwindResume
                | Terminator::Unsupported => {}
            }
        }
    }
}
