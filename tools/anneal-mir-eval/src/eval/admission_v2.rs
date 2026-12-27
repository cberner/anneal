// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static admission checks of Profile v2 bodies beyond per-local types,
//! mirroring `Trusted.MirSemantics.{State,Boundary}`. Every check that fails
//! makes the evaluator report `Unsupported` instead of running the body.

mod views;

use alloc::{boxed::Box, collections::BTreeSet, vec, vec::Vec};

pub(super) use views::readable as readable_local;

use super::{
    body_fake_address_of_valid_v2, body_mixes_refs_and_raw_ptrs_v2, cast_types_valid,
    discriminant_types_valid, iterators_v2::body_iterator_uses_valid_v2, layout_of_array_elem_v2,
    simd_v2::neon_transfer, storage_annotations_in_bounds,
};
use crate::{
    ir::{
        AbiKind, Block, Body, CallVia, CaptureTarget, CastKind, ConstLit, CoreCallOp, Mutability,
        Operand, Place, Program, ProjectionElem, Rvalue, Statement, Terminator, Ty, UnwindAction,
        X86Requirement,
    },
    value::{
        FaultDetail, has_fn_ptr_v2, has_heap_handle_v2, has_ptr_in_cell_v2, has_ref_to_holder_v2,
        is_byte_cow, is_byte_vec, is_owned_data_ty_v2, is_owned_key_cursor, is_rec_ty_well_formed,
        is_shared_bytes, is_supported_v2_local_ty, simd_int_elem,
    },
};

/// Whether every `Assert` condition with a statically known type is `bool`,
/// matching `Trusted.MirSemantics.assertConditionTypesValid`.
pub(super) fn assert_condition_types_valid(body: &Body) -> bool {
    body.blocks.iter().all(|bb| {
        let Terminator::Assert { cond, .. } = &bb.terminator else { return true };
        match cond {
            Operand::Constant { ty, .. } => *ty == Ty::Bool,
            _ => match cond.as_place() {
                Some((local, [], _)) => {
                    body.local_tys.get(local as usize).is_none_or(|ty| *ty == Ty::Bool)
                }
                _ => true,
            },
        }
    })
}

/// Whether `callee` may be entered through a direct call, matching
/// `Trusted.MirSemantics.bodyCallAdmittedV2`.
pub(super) fn body_call_admitted_v2(callee: &Body) -> bool {
    !callee.is_external
        && matches!(
            callee.abi,
            AbiKind::Rust | AbiKind::C { unwind: false } | AbiKind::System { unwind: false }
        )
        && !callee.blocks.is_empty()
        && callee.arg_count < callee.local_tys.len()
        && storage_annotations_in_bounds(callee)
        && discriminant_types_valid(callee)
        && cast_types_valid(callee)
        && assert_condition_types_valid(callee)
        && body_iterator_uses_valid_v2(callee)
        && locals_admitted(callee)
        && !body_mixes_refs_and_raw_ptrs_v2(callee)
        && body_fake_address_of_valid_v2(callee)
        && !body_returns_nested_ref_v2(callee)
        && !body_takes_ptr_in_cell_v2(callee)
        && callee.local_tys.iter().all(is_rec_ty_well_formed)
}

/// Whether the return type of `body` holds a reference to a place that holds
/// references, matching `Trusted.MirSemantics.bodyReturnsNestedRefV2`.
pub(super) fn body_returns_nested_ref_v2(body: &Body) -> bool {
    use crate::value::{bound_payload, is_borrowed_key, shared_pointee};
    let Some(ret) = body.local_tys.first() else { return false };
    if has_ref_to_holder_v2(ret) {
        return true;
    }
    let Some(key) = bound_payload(ret).and_then(shared_pointee) else { return false };
    is_borrowed_key(key)
        && !(body.arg_count == 1
            && body.local_tys.get(1).and_then(shared_pointee).and_then(bound_payload) == Some(key))
}

/// Whether a parameter of `body` holds a reference or an owned heap buffer in a
/// cell, matching `Trusted.MirSemantics.bodyTakesPtrInCellV2`.
pub(super) fn body_takes_ptr_in_cell_v2(body: &Body) -> bool {
    body.param_tys().is_some_and(|tys| tys.iter().any(has_ptr_in_cell_v2))
}

/// Keep the top-level and direct-call checks on the same set of local types.
pub(super) fn locals_admitted(body: &Body) -> bool {
    body.local_tys.iter().all(is_supported_v2_local_ty)
        || prefix_callback(body)
        || views::byte_view_locals(body)
}

// ---------------------------------------------------------------------------
// Function pointers
// ---------------------------------------------------------------------------

fn rvalue_operands(rv: &Rvalue) -> Vec<&Operand> {
    match rv {
        Rvalue::Use { operand, .. }
        | Rvalue::UseRetag { operand }
        | Rvalue::Unary { operand, .. }
        | Rvalue::Cast { operand, .. }
        | Rvalue::ReifyFnPtr { operand, .. }
        | Rvalue::Repeat { operand, .. }
        | Rvalue::AggregateUnion { val: operand, .. }
        | Rvalue::AggregateRangeTo { end: operand, .. }
        | Rvalue::AggregateRangeFrom { start: operand, .. } => vec![operand],
        Rvalue::Binary { left, right, .. }
        | Rvalue::AggregateRange { start: left, end: right, .. }
        | Rvalue::AggregateRawPtr { data_ptr: left, meta: right, .. } => vec![left, right],
        Rvalue::AggregateOption { payload, .. } => payload.as_deref().into_iter().collect(),
        Rvalue::AggregateTuple { fields }
        | Rvalue::AggregateArray { elems: fields, .. }
        | Rvalue::AggregateStruct { fields, .. }
        | Rvalue::AggregateAdtEnum { fields, .. }
        | Rvalue::Aggregate { fields, .. } => fields.iter().collect(),
        Rvalue::Discriminant { .. }
        | Rvalue::Ref { .. }
        | Rvalue::AddressOf { .. }
        | Rvalue::FakeAddressOf { .. }
        | Rvalue::AggregateOrdering { .. }
        | Rvalue::Unsupported => Vec::new(),
    }
}

/// The operands of `term` and, for a call, the local that it writes.
fn terminator_operands(term: &Terminator) -> (Vec<&Operand>, Option<u32>) {
    let (args, dst) = match term {
        Terminator::Call { args, dst_local, .. }
        | Terminator::CallNe { args, dst_local, .. }
        | Terminator::CallVia { args, dst_local, .. }
        | Terminator::SysrootCall { args, dst_local, .. }
        | Terminator::VtableCall { args, dst_local, .. } => (args, *dst_local),
        Terminator::CoreCall { args, dst, .. } | Terminator::OsSync { args, dst, .. } => {
            (args, dst.local)
        }
        Terminator::CallIndirect { func, args, dst_local, .. } => {
            return ([func].into_iter().chain(args).collect(), Some(*dst_local));
        }
        Terminator::SwitchInt { operand, .. } | Terminator::Assert { cond: operand, .. } => {
            return (vec![operand], None);
        }
        Terminator::Goto { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Drop { .. }
        | Terminator::Unsupported => return (Vec::new(), None),
    };
    (args.iter().collect(), Some(dst))
}

/// Every operand of `body`.
pub(crate) fn body_operands(body: &Body) -> impl Iterator<Item = &Operand> {
    body.blocks.iter().flat_map(|bb| {
        let rvalues = bb.statements.iter().filter_map(Statement::as_assign);
        rvalues
            .flat_map(|(_, _, rv)| rvalue_operands(rv))
            .chain(terminator_operands(&bb.terminator).0)
    })
}

/// Whether `body` may hold the address of a function, which has provenance but
/// no allocation. Raw pointers could take that address apart, so a body with
/// both is refused (`Trusted.MirSemantics.bodyHasFnPtrProvSourceV2`).
pub(super) fn body_has_fn_ptr_source_v2(body: &Body) -> bool {
    let is_const =
        |op: &&Operand| matches!(op, Operand::Constant { lit: ConstLit::FnPtr { .. }, .. });
    let from_rvalue = |rv: &Rvalue| {
        let made = match rv {
            Rvalue::ReifyFnPtr { .. } => true,
            Rvalue::Cast { cast_kind: CastKind::Transmute, ty, .. } => has_fn_ptr_v2(ty),
            _ => false,
        };
        made || rvalue_operands(rv).iter().any(is_const)
    };
    let from_terminator = |term: &Terminator| {
        let (operands, dst) = terminator_operands(term);
        let dst_ty = dst.and_then(|local| body.local_tys.get(local as usize));
        operands.iter().any(is_const)
            || dst_ty.is_some_and(|ty| match ty {
                Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => has_fn_ptr_v2(pointee),
                ty => has_fn_ptr_v2(ty),
            })
    };
    body.param_tys().is_some_and(|tys| tys.iter().any(has_fn_ptr_v2))
        || body.blocks.iter().any(|bb| {
            bb.statements
                .iter()
                .any(|stmt| stmt.as_assign().is_some_and(|(_, _, rv)| from_rvalue(rv)))
                || from_terminator(&bb.terminator)
        })
}

// ---------------------------------------------------------------------------
// Slice iterator state
// ---------------------------------------------------------------------------

/// Extract the child and key buffers of a single by-value record. The
/// two service references must stay opaque (`takeBufferLocalsV2`).
pub(super) fn takes_key_buffer(body: &Body) -> bool {
    let [Ty::Struct(out), Ty::Struct(owner), temps @ ..] = body.local_tys.as_slice() else {
        return false;
    };
    let [child, Ty::Vec { elem: output }] = out.fields.as_slice() else { return false };
    let [first, keys @ Ty::Vec { elem }, rest @ .., a, b] = owner.fields.as_slice() else {
        return false;
    };
    let service = |ty: &Ty| {
        matches!(ty,
        Ty::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Ty::Struct(s)
                if s.lean_id.is_some_and(|id| (3 << 32..4 << 32).contains(&id))
                    && s.layout.size > 0 && s.fields.is_empty() && s.layout.field_offsets.is_empty()))
    };
    body.arg_count == 1
        && is_byte_vec(output)
        && is_byte_cow(elem)
        && is_owned_data_ty_v2(child)
        && child.structural_eq(first)
        && rest.iter().all(|t| is_owned_data_ty_v2(t) && !has_heap_handle_v2(t))
        && ((service(a) && service(b))
            || (crate::value::is_service_field(a) && crate::value::is_service_field(b)))
        && temps
            .iter()
            .all(|t| is_supported_v2_local_ty(t) || is_owned_key_cursor(t) || keys.structural_eq(t))
}

/// The by-reference pair and extra level of borrowing for PartialEq
/// exist only while executing the prefix predicate.
pub(super) fn prefix_callback(body: &Body) -> bool {
    let [
        Ty::Bool,
        Ty::Ref { pointee: env, .. },
        Ty::Ref { mutability: Mutability::Shared, pointee: pair },
        rest @ ..,
    ] = body.local_tys.as_slice()
    else {
        return false;
    };
    body.arg_count == 2
        && crate::value::empty_env(env)
        && crate::value::is_prefix_pair(pair)
        && rest.iter().all(|t| is_supported_v2_local_ty(t) || crate::value::is_prefix_temp(t))
}

pub(super) fn child_callback(body: &Body) -> bool {
    use crate::value::{
        empty_env, is_branch_env, is_child_view, is_entry_env, is_integer_record, is_page_bound,
        is_range_pair, is_spliced_child,
    };
    let [ret, Ty::Ref { mutability, pointee: env }, item, rest @ ..] = body.local_tys.as_slice()
    else {
        return false;
    };
    if body.arg_count != 2 {
        return false;
    }
    if is_branch_env(env) {
        return item.is_usize()
            && (is_child_view(ret) || is_integer_record(ret) || is_spliced_child(ret))
            && rest.iter().all(|t| {
                is_supported_v2_local_ty(t)
                    || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                if crate::value::is_reader(pointee))
            });
    }
    rest.iter().all(is_supported_v2_local_ty)
        && match item {
            Ty::Ref { mutability: Mutability::Shared, pointee } if is_page_bound(pointee) => {
                empty_env(env) && is_child_view(ret)
            }
            Ty::Ref { mutability: Mutability::Shared, pointee } if is_range_pair(pointee) => {
                *mutability == Mutability::Mut
                    && is_entry_env(env)
                    && matches!(ret, Ty::Tuple {fields} if fields.len()==2 && fields.iter().all(is_shared_bytes))
            }
            _ => is_page_bound(item) && empty_env(env) && is_spliced_child(ret),
        }
}

pub(super) fn mapper_locals(body: &Body) -> bool {
    use crate::value::{
        empty_env, is_data_ty_v2, is_index_cursor, is_index_env, is_read_view, is_stored_pair,
    };
    let [
        ret,
        Ty::Ref { mutability, pointee: env },
        Ty::Ref { mutability: Mutability::Shared, pointee: item },
        rest @ ..,
    ] = body.local_tys.as_slice()
    else {
        return false;
    };
    if body.arg_count != 2 {
        return false;
    }
    let ordinary = |t: &Ty| {
        is_supported_v2_local_ty(t)
            || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee } if is_read_view(pointee))
    };
    if *mutability == Mutability::Shared && is_read_view(env) {
        return matches!(item.as_ref(), Ty::Slice { elem } if elem.is_usize())
            && is_data_ty_v2(ret)
            && rest.iter().all(|t| ordinary(t) || is_index_cursor(t) || is_index_env(t));
    }
    ret.is_usize()
        && ((*mutability == Mutability::Mut
            && is_index_env(env)
            && item.is_usize()
            && rest.iter().all(ordinary))
            || (empty_env(env)
                && is_stored_pair(item)
                && rest.iter().all(is_supported_v2_local_ty)))
}

/// One builder owner and private locals including the owning cursor.
pub(super) fn builds_page(body: &Body) -> bool {
    use crate::value::{is_borrowing_vec, is_pair_cursor, is_service_buffer};
    let [ret, owner, rest @ ..] = body.local_tys.as_slice() else { return false };
    (body.arg_count == 1 || body.arg_count == 2 && rest.first().is_some_and(Ty::is_usize))
        && (is_owned_data_ty_v2(ret) || views::split_result(ret))
        && is_service_buffer(owner)
        && rest.iter().all(|t| {
            is_supported_v2_local_ty(t)
                || views::view_ref(t)
                || owner.structural_eq(t)
                || views::split_tuple(t)
                || views::split_result(t)
                || is_pair_cursor(t)
                || crate::value::is_split_loan(t)
                || matches!(t, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if is_borrowing_vec(pointee) || owner.structural_eq(pointee))
                || is_borrowing_vec(t)
                || matches!(t, Ty::Ref { mutability: Mutability::Mut, pointee }
                if is_pair_cursor(pointee))
        })
}

// ---------------------------------------------------------------------------
// One raw access through an array reference
// ---------------------------------------------------------------------------

fn is_unprojected(operand: &Operand, local: u32, is_move: bool) -> bool {
    matches!(operand.as_place(), Some((l, [], m)) if l == local && m == is_move)
}

fn is_local(place: &Place, local: u32) -> bool {
    place.local == local && place.projection.is_empty()
}

/// Match `dst = op(move args..) -> [return: target, unwind continue]`.
fn call_shape<'a>(bb: &'a Block, args: &[u32], dst: u32, target: u32) -> Option<&'a CoreCallOp> {
    match &bb.terminator {
        Terminator::CoreCall {
            op,
            args: got,
            dst: got_dst,
            target: Some(got_target),
            unwind: UnwindAction::Continue,
        } if *got_target == target
            && is_local(got_dst, dst)
            && got.len() == args.len()
            && got.iter().zip(args).all(|(op, local)| is_unprojected(op, *local, true)) =>
        {
            Some(op)
        }
        _ => None,
    }
}

/// Whether `body` is the closed shape that borrows its sole array reference
/// and transfers the whole array through one unaligned raw access, matching
/// `Trusted.MirSemantics.singleArrayAccessV2`. The NEON intrinsics take the
/// element pointer, so their form (`neonArrayAccessV2`) has no block that casts
/// it.
///
/// This is the only shape in which references and raw pointers may mix, and
/// the only one in which an unaligned load of an integer or of integer lanes
/// may read bytes that carry provenance.
pub fn single_array_access_v2(body: &Body) -> bool {
    let (borrow, cast, access, done) = match body.blocks.as_slice() {
        [borrow, cast, access, done] => (borrow, Some(cast), access, done),
        [borrow, access, done] => (borrow, None, access, done),
        _ => return false,
    };
    let [ret, arr_ref @ Ty::Ref { mutability, pointee }, rest @ ..] = body.local_tys.as_slice()
    else {
        return false;
    };
    let Ty::Array { elem, len } = pointee.as_ref() else { return false };
    let m = *mutability;
    let value = match (m, rest) {
        (Mutability::Mut, [v, ..]) => v,
        _ => ret,
    };
    if !matches!(elem.as_ref(), Ty::Int(_))
        || !(matches!(value, Ty::Int(_)) || simd_int_elem(value).is_some())
        || (cast.is_none() && neon_transfer(m, value) != Some((elem.as_ref().clone(), *len)))
    {
        return false;
    }
    let same_size = match (layout_of_array_elem_v2(pointee), layout_of_array_elem_v2(value)) {
        (Some(a), Some(v)) => a.size > 0 && a.size == v.size,
        _ => false,
    };
    let raw = |ty: &Ty| Ty::RawPtr { mutability: m, pointee: Box::new(ty.clone()) };
    let slice = Ty::Ref { mutability: m, pointee: Box::new(Ty::Slice { elem: elem.clone() }) };
    let temps = [raw(elem), slice.clone(), arr_ref.clone()];
    let mut expected = Vec::new();
    if m == Mutability::Mut {
        expected.push(value.clone());
    }
    if cast.is_some() {
        expected.push(raw(value));
    }
    expected.extend(temps);
    if m == Mutability::Mut {
        expected.push(value.clone());
    }
    let signature_ok = match m {
        Mutability::Shared => body.arg_count == 1,
        Mutability::Mut => body.arg_count == 2 && *ret == Ty::Unit,
    } && rest.len() == expected.len()
        && rest.iter().zip(&expected).all(|(a, b)| a.structural_eq(b));
    if !same_size || !signature_ok || body.blocks.iter().any(|bb| bb.cleanup) {
        return false;
    }

    // Storage markers do not access the referent. The evaluator still runs
    // them and checks liveness.
    let stmts = |bb: &Block| -> Vec<Statement> {
        bb.statements
            .iter()
            .filter(|s| !matches!(s, Statement::StorageLive { .. } | Statement::StorageDead { .. }))
            .cloned()
            .collect()
    };
    // The pointer of the access, the element pointer, and the last block.
    let p = if m == Mutability::Shared { 2 } else { 3 };
    let q = if cast.is_some() { p + 1 } else { p };
    let last = body.blocks.len() as u32 - 1;
    let borrow_stmts = stmts(borrow);
    let [reborrow, unsize] = borrow_stmts.as_slice() else { return false };
    let reborrow_ok = matches!(
        reborrow.as_assign(),
        Some((dst, [], Rvalue::Ref { mutability, place }))
            if dst == q + 2
                && *mutability == m
                && place.local == 1
                && matches!(place.projection.as_slice(), [ProjectionElem::Deref])
    );
    let unsize_ok = matches!(
        unsize.as_assign(),
        Some((dst, [], Rvalue::Cast { cast_kind: CastKind::Unsize, operand, ty }))
            if dst == q + 1 && is_unprojected(operand, q + 2, true) && ty.structural_eq(&slice)
    );
    let source_ok = match (call_shape(borrow, &[q + 1], q, 1), m) {
        (Some(CoreCallOp::SliceAsPtr { elem: e }), Mutability::Shared)
        | (Some(CoreCallOp::SliceAsMutPtr { elem: e }), Mutability::Mut) => e.structural_eq(elem),
        _ => false,
    };
    let cast_ok = cast.is_none_or(|cast| {
        stmts(cast).is_empty()
            && matches!(
                call_shape(cast, &[q], p, 2),
                Some(CoreCallOp::PtrCast { mutability }) if *mutability == m
            )
    });
    let access_stmts = stmts(access);
    let access_ok = match m {
        Mutability::Shared => {
            access_stmts.is_empty()
                && match call_shape(access, &[p], 0, last) {
                    Some(CoreCallOp::PtrReadUnaligned { mutability: Mutability::Shared, ty }) => {
                        cast.is_some() && ty.structural_eq(value)
                    }
                    Some(CoreCallOp::NeonLd1 { ty }) => cast.is_none() && ty.structural_eq(value),
                    _ => false,
                }
        }
        Mutability::Mut => {
            let copies_value = match access_stmts.as_slice() {
                [stmt] => matches!(
                    stmt.as_assign(),
                    Some((dst, [], Rvalue::Use { operand, .. }))
                        if dst == q + 3 && is_unprojected(operand, 2, false)
                ),
                _ => false,
            };
            copies_value
                && match call_shape(access, &[p, q + 3], 0, last) {
                    Some(CoreCallOp::PtrWriteUnaligned { ty }) => {
                        cast.is_some() && ty.structural_eq(value)
                    }
                    Some(CoreCallOp::NeonSt1 { ty }) => cast.is_none() && ty.structural_eq(value),
                    _ => false,
                }
        }
    };
    reborrow_ok
        && unsize_ok
        && source_ok
        && cast_ok
        && access_ok
        && stmts(done).is_empty()
        && matches!(done.terminator, Terminator::Ret)
}

// ---------------------------------------------------------------------------
// Target machine and target features
// ---------------------------------------------------------------------------

/// `Trusted.MirSemantics.coversX86`: AVX-512F implies AVX2, and every caller
/// may call a baseline body.
fn covers_x86(available: Option<X86Requirement>, required: Option<X86Requirement>) -> bool {
    required <= available
}

/// `Trusted.MirSemantics.buildCoversX86`: a body has the features of the build
/// as well as its own.
fn build_covers_x86(program: &Program, body: &Body, required: Option<X86Requirement>) -> bool {
    covers_x86(body.target_feature, required) || covers_x86(program.target_feature, required)
}

/// `Trusted.MirSemantics.isX86CoreCall`: operations that no other CPU has.
/// List every new x86 operation of [`CoreCallOp`] here. The last arm treats
/// an unlisted one as portable.
fn is_x86_core_call(op: &CoreCallOp) -> bool {
    matches!(
        op,
        CoreCallOp::X86Detect { .. }
            | CoreCallOp::X86MulEpu32 { .. }
            | CoreCallOp::X86Set1Epi32 { .. }
            | CoreCallOp::X86SetEpi64 { .. }
            | CoreCallOp::X86SrliEpi64 { .. }
            | CoreCallOp::X86SlliEpi64 { .. }
            | CoreCallOp::X86ShuffleEpi32 { .. }
    )
}

/// `Trusted.MirSemantics.isNeonCoreCall`, the same list for aarch64.
pub(super) fn is_neon_core_call(op: &CoreCallOp) -> bool {
    matches!(
        op,
        CoreCallOp::NeonDetect
            | CoreCallOp::NeonLd1 { .. }
            | CoreCallOp::NeonSt1 { .. }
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
    )
}

/// `Trusted.MirSemantics.machineAdmittedV2`: a program and one of its bodies
/// ask for x86 instructions only if `x86` holds, and for NEON only if `neon`
/// holds.
fn machine_admitted_v2(x86: bool, neon: bool, program: &Program, body: &Body) -> bool {
    let calls = |listed: fn(&CoreCallOp) -> bool| {
        body.blocks
            .iter()
            .any(|bb| matches!(&bb.terminator, Terminator::CoreCall { op, .. } if listed(op)))
    };
    (x86 || covers_x86(None, program.target_feature)
        && covers_x86(None, body.target_feature)
        && !calls(is_x86_core_call))
        && (neon || !calls(is_neon_core_call))
}

/// `Trusted.MirSemantics.targetMachineAdmittedV2`: a body uses only the CPU
/// that `Program::target` names. No body is admitted for another target.
fn target_machine_admitted_v2(program: &Program, body: &Body) -> bool {
    match program.target {
        CaptureTarget::X86_64UnknownLinuxGnu => machine_admitted_v2(true, false, program, body),
        CaptureTarget::Aarch64UnknownLinuxGnu => machine_admitted_v2(false, true, program, body),
        CaptureTarget::X86_64UnknownLinuxMusl => machine_admitted_v2(true, false, program, body),
        CaptureTarget::X86_64PcWindowsMsvc => machine_admitted_v2(true, false, program, body),
        CaptureTarget::Riscv64gcUnknownLinuxGnu => machine_admitted_v2(false, false, program, body),
        CaptureTarget::X86_64AppleDarwin => machine_admitted_v2(true, false, program, body),
        CaptureTarget::Aarch64LinuxAndroid => machine_admitted_v2(false, true, program, body),
        CaptureTarget::Aarch64AppleDarwin => machine_admitted_v2(false, true, program, body),
        CaptureTarget::Aarch64PcWindowsMsvc => machine_admitted_v2(false, true, program, body),
        CaptureTarget::Aarch64BeUnknownLinuxGnu => machine_admitted_v2(false, true, program, body),
        CaptureTarget::Aarch64UnknownNoneSoftfloat => {
            machine_admitted_v2(false, false, program, body)
        }
        CaptureTarget::Armv7UnknownLinuxGnueabihf => {
            machine_admitted_v2(false, false, program, body)
        }
        CaptureTarget::S390xUnknownLinuxGnu => machine_admitted_v2(false, false, program, body),
        CaptureTarget::PowerpcUnknownLinuxGnu => machine_admitted_v2(false, false, program, body),
        CaptureTarget::Thumbv6mNoneEabi => machine_admitted_v2(false, false, program, body),
        CaptureTarget::Wasm32UnknownUnknown => machine_admitted_v2(false, false, program, body),
        CaptureTarget::Msp430NoneElf => machine_admitted_v2(false, false, program, body),
        CaptureTarget::I686UnknownLinuxGnu => machine_admitted_v2(true, false, program, body),
        CaptureTarget::X86_64UnknownLinuxGnux32 => machine_admitted_v2(true, false, program, body),
        CaptureTarget::Aarch64UnknownLinuxGnuIlp32 => {
            machine_admitted_v2(false, true, program, body)
        }
        CaptureTarget::Other => false,
    }
}

/// Whether control can pass from `term` to block `dest`, counting unwind
/// edges (`Trusted.MirSemantics.edgeToV2`).
fn edge_to(dest: usize, term: &Terminator) -> bool {
    let is = |block: u32| block as usize == dest;
    let cleanup =
        |unwind: &UnwindAction| matches!(unwind, UnwindAction::Cleanup { block } if is(*block));
    match term {
        Terminator::Goto { block } => is(*block),
        Terminator::SwitchInt { targets, otherwise, .. } => {
            is(*otherwise) || targets.iter().any(|(_, block)| is(*block))
        }
        Terminator::Assert { target, unwind, .. } | Terminator::Drop { target, unwind, .. } => {
            is(*target) || cleanup(unwind)
        }
        Terminator::Call { target, unwind, .. }
        | Terminator::CallNe { target, unwind, .. }
        | Terminator::CoreCall { target, unwind, .. }
        | Terminator::SysrootCall { target, unwind, .. }
        | Terminator::OsSync { target, unwind, .. }
        | Terminator::CallVia { target, unwind, .. }
        | Terminator::CallIndirect { target, unwind, .. }
        | Terminator::VtableCall { target, unwind, .. } => {
            cleanup(unwind) || target.is_some_and(is)
        }
        Terminator::Ret | Terminator::Unreachable | Terminator::UnwindResume => false,
        Terminator::Unsupported => true,
    }
}

/// The local, false target, and true target of
/// `switchInt(p) -> [0: no, otherwise: yes]` on an unprojected local.
fn bool_switch(term: &Terminator) -> Option<(u32, usize, usize)> {
    let Terminator::SwitchInt { operand, targets, otherwise } = term else { return None };
    let (local, [], _) = operand.as_place()? else { return None };
    match targets.as_slice() {
        [(0, no)] => Some((local, *no as usize, *otherwise as usize)),
        _ => None,
    }
}

/// `Trusted.MirSemantics.endsInFalse`, which matches a plain use only.
fn ends_in_false(stmts: &[Statement], local: u32) -> bool {
    let Some((dst, [], Rvalue::Use { operand, .. })) = stmts.last().and_then(Statement::as_assign)
    else {
        return false;
    };
    dst == local
        && matches!(
            operand,
            Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits } } if *bits == 0
        )
}

/// `Trusted.MirSemantics.unreachableCfgArm`: every way into block `idx` takes
/// the true edge of a switch on a freshly assigned `false`.
fn unreachable_cfg_arm(body: &Body, idx: usize) -> bool {
    idx != 0
        && body.blocks.iter().any(|bb| edge_to(idx, &bb.terminator))
        && body.blocks.iter().all(|pred| {
            !edge_to(idx, &pred.terminator)
                || bool_switch(&pred.terminator).is_some_and(|(local, no, yes)| {
                    yes == idx && no != idx && ends_in_false(&pred.statements, local)
                })
        })
}

/// `Trusted.MirSemantics.x86SwitchSource`: block `idx` switches on the answer
/// of the detector for `wide`, retiring at most other locals first.
fn x86_switch_source(body: &Body, idx: usize, local: u32, wide: bool) -> bool {
    let stmts = &body.blocks[idx].statements;
    if ends_in_false(stmts, local) {
        return true;
    }
    idx != 0
        && stmts
            .iter()
            .all(|s| matches!(s, Statement::StorageDead { local: dead } if *dead != local))
        && body.blocks.iter().enumerate().all(|(pred_idx, pred)| {
            !edge_to(idx, &pred.terminator)
                || match &pred.terminator {
                    Terminator::Goto { .. } => unreachable_cfg_arm(body, pred_idx),
                    Terminator::CoreCall {
                        op: CoreCallOp::X86Detect { avx512f },
                        args,
                        dst,
                        target: Some(next),
                        unwind,
                    } => {
                        args.is_empty()
                            && *next as usize == idx
                            && *avx512f == wide
                            && is_local(dst, local)
                            && !matches!(unwind, UnwindAction::Cleanup { .. })
                    }
                    _ => false,
                }
        })
}

/// `Trusted.MirSemantics.guardedBackend`: block `dest` is entered only by the
/// true edge of a switch on the detector for `wide`.
fn guarded_backend(body: &Body, dest: usize, wide: bool) -> bool {
    dest != 0
        && body.blocks.iter().enumerate().all(|(idx, pred)| {
            !edge_to(dest, &pred.terminator)
                || bool_switch(&pred.terminator).is_some_and(|(local, no, yes)| {
                    yes == dest && no != dest && x86_switch_source(body, idx, local, wide)
                })
        })
}

/// `Trusted.MirSemantics.targetCallsAdmittedV2` without its check of the
/// target machine: each direct call reaches a captured body whose target
/// features the build or the caller has or the caller has just detected.
fn target_calls_admitted_v2(program: &Program, body: &Body) -> bool {
    body.blocks.iter().enumerate().all(|(idx, bb)| match &bb.terminator {
        Terminator::Call { callee, .. } => {
            program.bodies.get(*callee as usize).is_some_and(|callee| {
                build_covers_x86(program, body, callee.target_feature)
                    || match callee.target_feature {
                        None => true,
                        Some(X86Requirement::Avx2) => guarded_backend(body, idx, false),
                        Some(X86Requirement::Avx512f) => guarded_backend(body, idx, true),
                    }
            })
        }
        Terminator::CallNe { eq_callee: callee, .. } | Terminator::CallVia { callee, .. } => {
            let covered = |id: u32| {
                program
                    .bodies
                    .get(id as usize)
                    .is_some_and(|b| build_covers_x86(program, body, b.target_feature))
            };
            covered(*callee)
                && match &bb.terminator {
                    Terminator::CallVia { via: CallVia::ChainNext { inserted }, .. } => {
                        covered(*inserted)
                    }
                    _ => true,
                }
        }
        Terminator::CallIndirect { .. } | Terminator::VtableCall { .. } => {
            program.bodies.iter().all(|b| build_covers_x86(program, body, b.target_feature))
        }
        _ => true,
    })
}

/// Check `Trusted.MirSemantics.targetCallsAdmittedV2` for `root` and every
/// body it reaches. A call through a pointer or a vtable may reach any body.
///
/// Lean requires this of every body of a verified program. The evaluator runs
/// one root at a time and checks the bodies that the root can reach.
pub(super) fn check_reachable_targets_v2(
    program: &Program,
    root: &Body,
) -> Result<(), FaultDetail> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(body) = pending.pop() {
        if !target_machine_admitted_v2(program, body) {
            return Err(FaultDetail::unsupported(
                "a reachable body needs a CPU other than the one that the program targets",
            ));
        }
        if !target_calls_admitted_v2(program, body) {
            return Err(FaultDetail::unsupported(
                "a reachable call has no captured callee, or its callee needs target features \
                 that the caller has not detected",
            ));
        }
        for bb in &body.blocks {
            // Chain::next can call either mapper. The inserted mapper has
            // its own captured body and may reach further callees.
            if let Terminator::CallVia { via: CallVia::ChainNext { inserted }, .. } = &bb.terminator
                && seen.insert(*inserted as usize)
                && let Some(callback) = program.bodies.get(*inserted as usize)
            {
                pending.push(callback);
            }
            let callees = match &bb.terminator {
                Terminator::Call { callee, .. }
                | Terminator::CallNe { eq_callee: callee, .. }
                | Terminator::CallVia { callee, .. } => {
                    let callee = *callee as usize;
                    callee..callee + 1
                }
                Terminator::CallIndirect { .. } | Terminator::VtableCall { .. } => {
                    0..program.bodies.len()
                }
                _ => continue,
            };
            for callee in callees {
                if seen.insert(callee)
                    && let Some(callee) = program.bodies.get(callee)
                {
                    pending.push(callee);
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::IntTy;

    /// A parameter may refer to a place that holds references. The result may
    /// not, not even inside an `Option`.
    #[test]
    fn the_result_refers_to_no_place_with_references() {
        let shared =
            |pointee| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) };
        let bytes = shared(Ty::Slice { elem: Box::new(Ty::Int(IntTy::U8)) });
        let nested = shared(bytes.clone());
        for (local_tys, refused) in [
            (vec![Ty::Unit, nested.clone()], false),
            (vec![Ty::Unit, nested.clone(), bytes.clone()], false),
            (vec![bytes.clone(), nested.clone()], false),
            (vec![nested.clone(), bytes.clone()], true),
            (vec![Ty::Option { elem: Box::new(nested) }, bytes], true),
        ] {
            let arg_count = local_tys.len() - 1;
            let body = Body { arg_count, local_tys, ..Body::default() };
            assert_eq!(body_returns_nested_ref_v2(&body), refused, "{body:?}");
        }
    }
}
