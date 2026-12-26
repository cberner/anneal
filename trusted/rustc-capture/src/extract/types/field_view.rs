// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Projections of a buffer owner with unused service fields.
//!
//! A sizing helper may read a vector length or an integer field without
//! reading a reference to the allocator stored alongside it. The referent
//! of such a reference is never a value in MIR. Its extent and alignment
//! still matter for the caller's memory and nested reference checks.
//!
//! A status or size query can instead copy an owned scalar field from a
//! frozen struct containing an unsupported ADT. Give each unread ADT a
//! separate identity based on the concrete owner and declaration index.
//! The representation of the ADT remains unspecified. Even a shared
//! borrow of that field is forbidden.
//!
//! This rule is local to an argument slot. In particular it cannot
//! translate the owner as a value, a call operand, a reborrow,
//! a cast target, an external signature or a nested part of another type.

use rustc_ast::Mutability;
use rustc_middle::{
    mir::{
        self,
        visit::{MutatingUseContext as Write, NonMutatingUseContext as Read, PlaceContext, Visitor},
    },
    ty::{self, TyCtxt, TypingEnv},
};

use super::{
    RecVisit, StructIdentity, core_def_path, current_aliasing_mode, local_instance_key,
    struct_ty_with_args,
};
use crate::ir;

/// A separate owner identity ensures a shared Option cannot be
/// projected out of an unrelated owner view.
const OPTION_VIEW: &str = "anneal:field-view:v1:option:";

const SCALAR_VIEW: &str = "anneal:field-view:v1:scalar:";

/// Ordinary visible fields of a frozen owner. A nested buffer
/// containing a raw pointer is outside this fragment even when its
/// type has a known layout.
pub(super) fn visible(ty: &ir::Ty, owner: &str) -> bool {
    matches!(ty, ir::Ty::Ref { .. })
        || ty.is_buffer_owner_tb()
        || (owner.starts_with(SCALAR_VIEW) && ty.byte_arc_record_offset().is_some())
        || (owner.starts_with(OPTION_VIEW) && ty.byte_arc_option(true))
        || (ty.is_owned_data() && !ty.has_heap_handle_v2()
            && !ty.has_raw_ptr_tb() && !ty.has_interior_mutability_tb())
}

/// Keep a shared reference as a pointer with its address, alignment
/// and provenance. Model its referent, or an unobserved ADT held by
/// value, as an extent of unspecified bytes. Padding need not be initialized.
pub(super) fn storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
    owner: &str,
    index: usize,
) -> Option<ir::Ty> {
    let (inner, id, indirect) = match *raw.kind() {
        ty::Ref(_, inner, Mutability::Not) => {
            let ty::Adt(adt, args) = *inner.kind() else {
                return None;
            };
            if !adt.did().is_local() || !adt.is_struct() || !args.is_empty() {
                return None;
            }
            let id = local_instance_key(tcx, inner, adt, args, "struct").ok()?;
            (inner, format!("ref:{id}"), true)
        }
        ty::Adt(adt, _) if adt.is_struct() || adt.is_enum() => {
            (raw, format!("value:{owner}:{index}"), false)
        }
        _ => return None,
    };
    let env = TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(inner)).ok()?;
    if !layout.is_sized() || layout.is_uninhabited() || layout.size.bytes() == 0 {
        return None;
    }
    let s = ir::StructTy::try_new_synthetic(
        format!("anneal:unread:v1:{id}"),
        usize::try_from(layout.size.bytes()).ok()?,
        layout.align.abi.bytes().trailing_zeros(),
        vec![],
        vec![],
    )
    .ok()?;
    let extent = ir::Ty::Struct(s);
    if indirect {
        Some(ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: Box::new(extent) })
    } else {
        Some(extent)
    }
}

fn is_service(t: &ir::Ty) -> bool {
    matches!(t, ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
        if matches!(&**pointee, ir::Ty::OpaqueHandle(_)))
}

pub(in crate::extract) fn service<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ir::Ty> {
    let ty::Ref(_, inner, Mutability::Not) = *t.kind() else {return None};
    let ty::Adt(adt, _) = *inner.kind() else {return None};
    if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3
        || !super::STUB_HANDLES.with_borrow(|m| m.contains_key(&adt.did())) {
        return None;
    }
    super::ty(tcx, t).ok().filter(is_service)
}

// Keep the offset and alignment of every unread slot. No projection,
// whole-value operation, reborrow or address of these slots is accepted.
pub(super) fn query_slot<'tcx>(
    tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>, key: &str, index: usize,
) -> Option<ir::Ty> {
    if let Some(item) = service(tcx, raw) {
        return Some(item);
    }
    let env = TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(raw)).ok()?;
    if !layout.is_sized() || layout.is_uninhabited() {
        return None;
    }
    let s = ir::StructTy::try_new_synthetic(
        format!("anneal:unread:v1:{key}:{index}"),
        usize::try_from(layout.size.bytes()).ok()?,
        layout.align.abi.bytes().trailing_zeros(), vec![], vec![],
    ).ok()?;
    Some(ir::Ty::Struct(s))
}

struct Reads<'a> {
    arg: usize,
    fields: &'a [ir::Ty],
    seen: bool,
    vector: bool,
    pairs: bool,
    option: bool,
    bounds: bool,
    read: bool,
    invalid: bool,
}

pub(in crate::extract) fn unread(field: &ir::Ty) -> bool {
    matches!(field, ir::Ty::Struct(s) if s.is_unread_storage())
        || matches!(field, ir::Ty::Ref { pointee, .. }
        if matches!(&**pointee, ir::Ty::Struct(s) if s.is_unread_storage()))
}

// Only integer records without embedded pointers, heap handles or
// interior mutability can be written to a projected vector. The outer
// record can be a pair such as (PageNumber, Checksum).
fn integers(ty: &ir::Ty) -> bool {
    matches!(ty, ir::Ty::Struct(s) if !s.fields().is_empty()
        && s.fields().iter().all(|x| matches!(x, ir::Ty::Int(_))))
}

fn record(ty: &ir::Ty) -> bool {
    matches!(ty, ir::Ty::Struct(s) if !s.fields().is_empty()
        && s.fields().iter().all(|x| matches!(x, ir::Ty::Int(_)) || integers(x)))
}

fn optional_record<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, _) = *t.kind() else { return false };
    if !super::super::calls::is_core_option(tcx, adt.did()) {
        return false;
    }
    super::ty(tcx, t).is_ok_and(|item| match &item {
        ir::Ty::Option { elem } => record(elem),
        _ => item.adt_option_payload().is_some_and(record),
    })
}

// Inspect every basic block before any lowering, including cleanup,
// disabled cfg arms and the blocks skipped by panic formatting erasure.
// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
// compiler/rustc_middle/src/mir/visit.rs:1311-1337:
// > NonMutatingUseContext
// > Consumed as part of an operand.
// > Shared borrow.
impl<'tcx> Visitor<'tcx> for Reads<'_> {
    fn visit_place(&mut self, place: &mir::Place<'tcx>, ctx: PlaceContext, _: mir::Location) {
        if place.local.as_usize() != self.arg {
            return;
        }
        self.seen = true;
        if self.bounds {
            if !(matches!(ctx, PlaceContext::NonMutatingUse(Read::SharedBorrow))
                && matches!(place.projection.as_ref(),
                    [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _)]
                        if self.fields.get(i.as_usize()).is_some_and(ir::Ty::is_byte_bound)))
            {
                self.invalid = true;
            }
            return;
        }
        if self.option {
            // The projected field itself can only be borrowed. A later
            // move, mutable or raw borrow cannot use this receiver view.
            if !(matches!(ctx, PlaceContext::NonMutatingUse(Read::SharedBorrow))
                && matches!(place.projection.as_ref(),
                    [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _)]
                        if self.fields.get(i.as_usize()).is_some_and(|t| t.byte_arc_option(true))))
            {
                self.invalid = true;
            }
            return;
        }
        // A pair writer may update its running sizes. Neither writer
        // may take a reference to a counter or copy a service handle.
        if self.pairs
            && matches!(ctx, PlaceContext::MutatingUse(Write::Store)
                | PlaceContext::NonMutatingUse(Read::Copy | Read::Move))
            && let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _)] =
                place.projection.as_ref()
            && matches!(self.fields.get(i.as_usize()), Some(ir::Ty::Int(_)))
        {
            return;
        }
        // A borrow of a service slot or of the whole owner falls through.
        if matches!(ctx, PlaceContext::MutatingUse(Write::Borrow))
            && let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _)] =
                place.projection.as_ref()
            && let Some(ir::Ty::Vec { elem }) = self.fields.get(i.as_usize())
            && (if self.pairs { elem.is_byte_pair() } else { record(elem) })
        {
            self.vector = true;
            return;
        }
        self.read = true;
        let read = matches!(
            ctx,
            PlaceContext::NonMutatingUse(
                Read::Inspect | Read::Copy | Read::Move | Read::SharedBorrow
            )
        );
        if self.vector || !read
            || !matches!(place.projection.as_ref(),
            [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _)]
                if self.fields.get(i.as_usize()).is_some_and(|f| !unread(f)))
        {
            self.invalid = true;
        }
    }

    // Any other use, including use as a local without a place, is out
    // of scope. StorageLive and StorageDead have no value operand.
    fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, _: mir::Location) {
        if local.as_usize() == self.arg && !matches!(ctx, PlaceContext::NonUse(_)) {
            self.invalid = true;
        }
    }
}

fn status<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, args) = *t.kind() else {
        return false;
    };
    if core_def_path(tcx, adt.did()).as_deref() != Some("core::result::Result") || args.len() != 2 {
        return false;
    }
    let ok = args.type_at(0);
    (ok.is_unit() || matches!(ok.kind(), ty::Uint(_) | ty::Int(_) | ty::Bool))
        && super::ty(tcx, t).is_ok_and(|t| t.is_owned_data() && !t.has_raw_ptr_tb())
}

// A local caller can hand the first argument through to another
// checked writer as a fresh reborrow. No field read, address-taking
// or use outside that one call is allowed in such a forwarding body.
// Cross-body validation requires the callee to have the same synthetic
// receiver type. It cannot be obtained by lowering an extern signature.
struct Forward {
    locals: Vec<bool>,
    borrows: Vec<(mir::Location, usize)>,
    calls: Vec<(mir::Location, usize)>,
    invalid: bool,
}

impl<'tcx> Visitor<'tcx> for Forward {
    fn visit_place(&mut self, p: &mir::Place<'tcx>, ctx: PlaceContext, loc: mir::Location) {
        let idx = p.local.as_usize();
        if self.locals[idx] {
            let ok = match ctx {
                PlaceContext::MutatingUse(Write::Borrow) => idx == 1
                    && matches!(p.projection.as_ref(), [mir::ProjectionElem::Deref])
                    && self.borrows.iter().any(|(l, _)| *l == loc),
                PlaceContext::MutatingUse(Write::Store) =>
                    p.projection.is_empty() && self.borrows.contains(&(loc, idx)),
                PlaceContext::NonMutatingUse(Read::Move) =>
                    p.projection.is_empty() && self.calls.contains(&(loc, idx)),
                _ => false,
            };
            self.invalid |= !ok;
        } else {
            self.super_place(p, ctx, loc);
        }
    }

    fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, _: mir::Location) {
        if self.locals[local.as_usize()] && !matches!(ctx, PlaceContext::NonUse(_)) {
            self.invalid = true;
        }
    }
}

fn forwards<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, idx: usize) -> bool {
    if body.arg_count != 3 || !body.local_decls[mir::RETURN_PLACE].ty.is_unit() {
        return false;
    }
    let raw = body.local_decls[mir::Local::from_usize(1)].ty;
    if !matches!(raw.kind(), ty::Ref(_, _, Mutability::Mut)) {
        return false;
    }
    if !body.local_decls.iter().skip(2).take(2).all(|d| {
        (matches!(d.ty.kind(), ty::Ref(_, _, Mutability::Not)) ||
            matches!(d.ty.kind(), ty::Adt(adt, _) if super::super::calls::is_core_option(tcx, adt.did())))
            && super::ty(tcx, d.ty).is_ok_and(|t| t.is_supported_tb_local())
    }) {
        return false;
    }
    let raw = tcx.erase_and_anonymize_regions(raw);
    let mut f = Forward {
        locals: body.local_decls.iter().map(|d| tcx.erase_and_anonymize_regions(d.ty) == raw).collect(),
        borrows: Vec::new(), calls: Vec::new(), invalid: false,
    };
    if !f.locals[idx] {
        return false;
    }
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, st) in data.statements.iter().enumerate() {
            if let mir::StatementKind::Assign(assign) = &st.kind
                && let (dst, mir::Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, source)) = &**assign
                && source.local.as_usize() == 1 && dst.local.as_usize() > body.arg_count
                && f.locals[dst.local.as_usize()]
            {
                f.borrows.push((mir::Location { block, statement_index }, dst.local.as_usize()));
            }
        }
        if let Some(term) = &data.terminator
            && let mir::TerminatorKind::Call { func: mir::Operand::Constant(c), args, .. } = &term.kind
            && let ty::FnDef(def, _) = *c.const_.ty().kind()
            && def.is_local()
            && args.len() == 3
            && let mir::Operand::Move(arg) = &args[0].node
            && arg.local.as_usize() > body.arg_count && f.locals[arg.local.as_usize()]
            && !args.iter().skip(1).any(|x| matches!(&x.node, mir::Operand::Move(p) if p.local == arg.local))
        {
            let loc = mir::Location { block, statement_index: data.statements.len() };
            f.calls.push((loc, arg.local.as_usize()));
        }
        f.visit_basic_block_data(block, data);
    }
    !f.invalid && !f.calls.is_empty() && f.locals.iter().enumerate().all(|(i, slot)| {
        !*slot || i == 1 ||
            (f.borrows.iter().filter(|(_, n)| *n == i).count() == 1 &&
             f.calls.iter().filter(|(_, n)| *n == i).count() == 1)
    })
}

/// Copy an integer from the plain sibling of one inline byte Arc.
/// All other uses of the owner, even borrowing the same integer or
/// copying an entire field, are outside this projection. The connected
/// unit must still pass check_byte_arc_calls.
struct ScalarReads<'a> {
    fields: &'a [ir::Ty],
    seen: bool,
    invalid: bool,
}

impl<'tcx> Visitor<'tcx> for ScalarReads<'_> {
    fn visit_place(&mut self, p: &mir::Place<'tcx>, ctx: PlaceContext, _: mir::Location) {
        if p.local.as_usize() != 1 {
            return;
        }
        self.seen = true;
        if matches!(ctx, PlaceContext::NonMutatingUse(Read::Copy))
            && let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _),
                mir::ProjectionElem::Field(j, _)] = p.projection.as_ref()
            && let Some(ty @ ir::Ty::Struct(s)) = self.fields.get(i.as_usize())
            && ty.byte_arc_record_offset().is_some()
            && matches!(s.fields().get(j.as_usize()), Some(ir::Ty::Int(_)))
        {
            return;
        }
        self.invalid = true;
    }

    fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, _: mir::Location) {
        if local.as_usize() == 1 && !matches!(ctx, PlaceContext::NonUse(_)) {
            self.invalid = true;
        }
    }
}

/// Keep a frozen record in full, including its authenticated handle.
/// Exactly one other argument is admitted, a fieldless enum. The
/// sibling ADTs in the enclosing struct are never accessed.
fn project_scalar<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    idx: usize,
) -> Option<ir::Ty> {
    if idx != 1 || body.arg_count != 2
        || current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3
        || !matches!(body.local_decls[mir::RETURN_PLACE].ty.kind(),
            ty::Int(_) | ty::Uint(_) | ty::Bool)
        || !matches!(super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty),
            Ok(ir::Ty::Enum(_)))
    {
        return None;
    }
    let arg = body.local_decls[mir::Local::from_usize(1)].ty;
    let ty::Ref(_, owner, Mutability::Not) = *arg.kind() else { return None };
    let ty::Adt(adt, args) = *owner.kind() else { return None };
    if !adt.did().is_local() || !adt.is_struct() || adt.repr().packed()
        || !owner.is_freeze(tcx, TypingEnv::fully_monomorphized())
    {
        return None;
    }
    let key = local_instance_key(tcx, owner, adt, args, "struct").ok()?;
    let mut visiting = vec![RecVisit { did: adt.did(), back_edge: false }];
    let projected = struct_ty_with_args(
        tcx,
        owner,
        adt,
        args,
        StructIdentity::FieldView(format!("{SCALAR_VIEW}{key}")),
        &mut visiting,
    ).ok()?;
    let ir::Ty::Struct(s) = &projected else { return None };
    if !matches!(visiting.as_slice(), [RecVisit { back_edge: false, .. }])
        || !projected.is_supported_tb_struct()
        || s.fields().len() < 2
        || s.fields().iter().filter(|t| t.byte_arc_record_offset().is_some()).count() != 1
        || !s.fields().iter().all(|t| t.byte_arc_record_offset().is_some()
            || matches!(t, ir::Ty::Struct(f) if f.is_unread_storage()))
    {
        return None;
    }
    let mut visitor = ScalarReads { fields: s.fields(), seen: false, invalid: false };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        visitor.visit_basic_block_data(block, data);
    }
    if !visitor.seen || visitor.invalid {
        return None;
    }
    Some(ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: Box::new(projected) })
}

/// Admit a projection only on the first argument. A shared query
/// returns a number, a flag, a status or an optional integer record.
/// A shared Option projection may also return an integer record.
/// A mutable query returns unit. An integer record update takes
/// integers and flat records. A byte pair update takes two shared
/// byte slices and may also update integer fields. Neither can
/// return a borrow or access hidden services.
pub(in crate::extract) fn buffer_argument<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    idx: usize,
) -> Option<ir::Ty> {
    project_argument(tcx, body, idx, false)
        .or_else(|| project_scalar(tcx, body, idx))
        .or_else(|| project_argument(tcx, body, idx, true))
}

/// A separate view for borrowing one optional frozen record. Keep
/// status-only projections independent of the otherwise unread handle.
fn project_argument<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    idx: usize,
    option: bool,
) -> Option<ir::Ty> {
    if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3 || idx == 0 || body.arg_count == 0 {
        return None;
    }
    let forward = forwards(tcx, body, idx);
    if idx != 1 && !forward {
        return None;
    }
    let raw = body.local_decls[mir::Local::from_usize(idx)].ty;
    let ty::Ref(_, owner, kind) = *raw.kind() else { return None };
    let vector = kind == Mutability::Mut;
    let pairs = vector && body.arg_count == 3 && body.local_decls.iter()
        .skip(2).take(2).all(|d| super::ty(tcx, d.ty).is_ok_and(|t| t.is_shared_bytes()));
    if option && (vector || body.arg_count != 1) {
        return None;
    }
    let query = !vector && body.arg_count == 3
        && super::ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)
            .is_ok_and(|t| t.is_owned_data() && !t.has_heap_handle_v2() && !t.has_raw_ptr_tb())
        && body.local_decls.iter().skip(2).take(2).all(|d|
            matches!(*d.ty.kind(), ty::Ref(_, _, Mutability::Not))
            && super::ty(tcx,d.ty).is_ok_and(|t| t.is_supported_tb_local()));
    let bounds = !forward && !vector && !option && idx == 1 && body.arg_count == 3
        && body.local_decls[mir::RETURN_PLACE].ty == tcx.types.bool
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty).is_ok_and(|t| {
            matches!(t, ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
                if pointee.byte_arc_move_record())
        })
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(3)].ty)
            .is_ok_and(|t| matches!(t, ir::Ty::Enum(_)));
    if !bounds && !forward && !query && !body.local_decls.iter().take(body.arg_count + 1).enumerate().all(|(i, d)| {
        if i == 0 && option {
            return matches!(d.ty.kind(), ty::Int(_) | ty::Uint(_))
                || super::ty(tcx, d.ty).is_ok_and(|t| integers(&t));
        }
        if i == 0 && vector {
            return d.ty.is_unit();
        }
        i == idx || matches!(d.ty.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool)
            || (i == 0 && optional_record(tcx, d.ty))
            || (i == 0 && status(tcx, d.ty))
            || (i > idx && pairs)
            || (i > idx && vector && super::ty(tcx, d.ty).is_ok_and(|t| integers(&t)))
    }) {
        return None;
    }
    let ty::Adt(adt, args) = *owner.kind() else {
        return None;
    };
    let env = TypingEnv::fully_monomorphized();
    if !adt.did().is_local()
        || !adt.is_struct()
        || adt.repr().packed()
        || !owner.is_freeze(tcx, env)
    {
        return None;
    }
    let key = local_instance_key(tcx, owner, adt, args, "struct").ok()?;
    let mut visiting = vec![RecVisit { did: adt.did(), back_edge: false }];
    let prefix = if bounds { "bounds:" } else if vector { "vector:" } else if query { "query:" } else if option { "option:" } else { "" };
    let projected = struct_ty_with_args(
        tcx,
        owner,
        adt,
        args,
        StructIdentity::FieldView(format!("anneal:field-view:v1:{prefix}{key}")),
        &mut visiting,
    )
    .ok()?;
    if !matches!(visiting.as_slice(), [RecVisit { back_edge: false, .. }])
        || !(((option || query) && projected.is_supported_tb_struct())
            || projected.is_buffer_owner_tb()
            || (projected.is_owned_data()
                && !projected.has_heap_handle_v2()
                && !projected.has_raw_ptr_tb()
                && !projected.has_interior_mutability_tb()))
    {
        return None;
    }
    let ir::Ty::Struct(s) = &projected else {
        return None;
    };
    if bounds && s.fields().iter().filter(|f| f.is_byte_bound()).count() != 2 {
        return None;
    }
    if query && s.fields().iter().filter(|t| is_service(t)).count() != 1 {
        return None;
    }
    if !s.fields().iter().any(unread) {
        return None;
    }
    if option
        && (s.fields().iter().filter(|f| f.byte_arc_option(true)).count() != 1
            || !s.fields().iter().all(|f| {
                f.byte_arc_option(true)
                    || (f.is_owned_data()
                        && !f.has_heap_handle_v2()
                        && !f.has_raw_ptr_tb()
                        && !f.has_interior_mutability_tb())
            }))
    {
        return None;
    }
    if vector && s.fields().iter().any(|f| unread(f) && !matches!(f, ir::Ty::Ref { .. })) {
        return None;
    }
    if forward {
        return Some(ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee: Box::new(projected) });
    }
    let mut visitor = Reads {
        arg: idx, fields: s.fields(), seen: false, invalid: false, vector: false, pairs, read: false, option, bounds,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        visitor.visit_basic_block_data(block, data);
    }
    if visitor.invalid || !visitor.seen {
        return None;
    }
    if visitor.vector != vector || (vector && visitor.read) {
        return None;
    }
    let mutability = if vector { ir::Mutability::Mut } else { ir::Mutability::Shared };
    Some(ir::Ty::Ref { mutability, pointee: Box::new(projected) })
}
