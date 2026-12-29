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
//! In Profile v2 a writer may borrow a vector of integer records.
//! It cannot read other fields. A shared query may borrow the same
//! vector or copy a width or counter. The receiver has a separate
//! identity. Only a shared query may copy a reference to an explicit
//! size service. Other service slots remain unread byte extents.
//!
//! Argument views cannot be returned by value. A separate constructor
//! can return an owner with new vectors and two unread shared services.
//! Neither view can serve as a cast target or an external signature.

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

/// An isolated Profile v2 receiver. The only visible fields are
/// counters, optional widths and owned vectors of integer records.
/// BORROWED_VIEW exposes a vector of keys or pairs. SIZE_VIEW adds a shared
/// service reference for a read-only split decision.
pub(super) const OWNED_VIEW: &str = "anneal:field-view:v1:owned:";
pub(super) const BORROWED_VIEW: &str = "anneal:field-view:v1:owned:borrowed:";

pub(super) const QUERY_VIEW: &str = "anneal:field-view:v1:query:";
pub(super) const SIZE_VIEW: &str = "anneal:field-view:v1:owned:size:";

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

/// Fresh vectors can be returned together with shared pointers to
/// services that the constructor never observes. Preserve the pointers,
/// and use storage() only for their referents. Even the ordinary field
/// view of a mutator has a different identity from this value.
pub(super) const FRESH_VIEW: &str = "anneal:field-view:v1:fresh:";

pub(in crate::extract) fn fresh_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<ir::Ty> {
    if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2 || decls.len() < 5 {
        return None;
    }
    let owner = decls[mir::RETURN_PLACE].ty;
    let ty::Adt(adt, args) = *owner.kind() else { return None };
    if !adt.did().is_local() || !adt.is_struct() || adt.has_dtor(tcx) || adt.repr().packed() {
        return None;
    }
    let a = decls[mir::Local::from_usize(1)].ty;
    let b = decls[mir::Local::from_usize(2)].ty;
    let shared = |t: ty::Ty<'tcx>| matches!(*t.kind(), ty::Ref(_, _, Mutability::Not));
    if !shared(a)
        || !shared(b)
        || (raw != a && raw != b && raw != owner)
        || super::ty(tcx, owner).is_ok()
    {
        return None;
    }
    let key = local_instance_key(tcx, owner, adt, args, "struct").ok()?;
    let view = struct_ty_with_args(
        tcx,
        owner,
        adt,
        args,
        StructIdentity::FieldView(format!("{FRESH_VIEW}{key}")),
        &mut vec![RecVisit { did: adt.did(), back_edge: false }],
    )
    .ok()?;
    let ir::Ty::Struct(s) = &view else { return None };
    let [data @ .., x, y] = s.fields() else { return None };
    if !view.is_buffer_owner_tb()
        || !view.is_fresh_buffer()
        || !data.iter().all(|t| match t {
            ir::Ty::Int(_) => true,
            ir::Ty::Option { elem } => matches!(&**elem, ir::Ty::Int(_)),
            ir::Ty::Vec { elem } => elem.is_borrowing_vec_element() || record(elem),
            _ => false,
        })
        || *x != storage(tcx, a, &key, data.len())?
        || *y != storage(tcx, b, &key, data.len() + 1)?
    {
        return None;
    }
    if raw == a {
        Some(x.clone())
    } else if raw == b {
        Some(y.clone())
    } else {
        Some(view)
    }
}

/// Move the two vectors out of the same layout accepted by a fresh
/// constructor. Neither the owner nor its two service pointers can
/// escape. In particular, borrowing, overwriting, casting, copying and
/// passing the owner (or either handle) are all excluded.
struct TakeBuffers {
    moves: [usize; 2],
    invalid: bool,
}

impl<'tcx> Visitor<'tcx> for TakeBuffers {
    fn visit_place(&mut self, p: &mir::Place<'tcx>, ctx: PlaceContext, loc: mir::Location) {
        if p.local.as_usize() != 1 {
            self.super_place(p, ctx, loc);
            return;
        }
        if let [mir::ProjectionElem::Field(field, _)] = p.projection.as_ref()
            && let Some(count) = self.moves.get_mut(field.as_usize())
            && ctx == PlaceContext::NonMutatingUse(Read::Move)
        {
            *count += 1;
        } else {
            self.invalid = true;
        }
    }

    fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, _: mir::Location) {
        if local.as_usize() == 1 && !matches!(ctx, PlaceContext::NonUse(_)) {
            self.invalid = true;
        }
    }
}

fn take_buffers<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Option<ir::Ty> {
    let owner = body.local_decls[mir::Local::from_usize(1)].ty;
    let ty::Adt(adt, args) = *owner.kind() else { return None };
    if !adt.did().is_local()
        || !adt.is_struct()
        || adt.has_dtor(tcx)
        || adt.repr().packed()
        || !owner.is_freeze(tcx, TypingEnv::fully_monomorphized())
        || super::ty(tcx, owner).is_ok()
    {
        return None;
    }
    let mut access = TakeBuffers { moves: [0; 2], invalid: false };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        access.visit_basic_block_data(block, data);
    }
    if access.invalid || access.moves != [1, 1] {
        return None;
    }
    let key = local_instance_key(tcx, owner, adt, args, "struct").ok()?;
    let view = struct_ty_with_args(
        tcx,
        owner,
        adt,
        args,
        StructIdentity::FieldView(format!("{FRESH_VIEW}{key}")),
        &mut vec![RecVisit { did: adt.did(), back_edge: false }],
    )
    .ok()?;
    let ir::Ty::Struct(s) = &view else { return None };
    let [children @ ir::Ty::Vec { elem: child }, ir::Ty::Vec { elem: key }, data @ .., _, _] =
        s.fields()
    else {
        return None;
    };
    let result = super::ty(tcx, body.local_decls[mir::RETURN_PLACE].ty).ok()?;
    (view.is_fresh_buffer() && view.is_buffer_owner_tb() && record(child)
        && key.is_byte_cow()
        && data.iter().all(|d| d.is_owned_data() && !d.has_heap_handle_v2())
        && matches!(body.local_decls[mir::RETURN_PLACE].ty.kind(), ty::Tuple(_))
        && matches!(result, ir::Ty::Struct(pair)
            if matches!(pair.fields(), [c, ir::Ty::Vec { elem }] if c == children && elem.is_byte_vec())))
        .then_some(view)
}

struct Fresh {
    protected: Vec<bool>,
    copies: Vec<mir::Location>,
    store: Option<mir::Location>,
    invalid: bool,
}

impl<'tcx> Visitor<'tcx> for Fresh {
    fn visit_terminator(&mut self, t: &mir::Terminator<'tcx>, loc: mir::Location) {
        // Return implicitly moves the result. No other terminator
        // may consume it or either service reference.
        if !matches!(t.kind, mir::TerminatorKind::Return) {
            self.super_terminator(t, loc);
        }
    }

    fn visit_place(&mut self, p: &mir::Place<'tcx>, ctx: PlaceContext, loc: mir::Location) {
        let i = p.local.as_usize();
        if !self.protected[i] {
            self.super_place(p, ctx, loc);
            return;
        }
        let allowed = match ctx {
            PlaceContext::MutatingUse(Write::Store) => {
                if i == 0 {
                    self.store == Some(loc)
                } else {
                    self.copies.contains(&loc)
                }
            }
            PlaceContext::NonMutatingUse(Read::Copy | Read::Move) => {
                i != 0 && (self.store == Some(loc) || self.copies.contains(&loc))
            }
            _ => false,
        };
        self.invalid |= !allowed || !p.projection.is_empty();
    }

    fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, _: mir::Location) {
        if self.protected[local.as_usize()] && !matches!(ctx, PlaceContext::NonUse(_)) {
            self.invalid = true;
        }
    }
}

/// Admit a single store of the aggregate to the return place. The two
/// service references can be copied between locals of the same type and
/// placed in that aggregate. Forbid projection, reborrowing, any call
/// operand, casting, dereferencing and every other use, even on dead paths.
pub(in crate::extract) fn fresh_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    idx: usize,
) -> Option<ir::Ty> {
    if idx == 1 && body.arg_count == 1 && current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
    {
        return take_buffers(tcx, body);
    }
    if !matches!(body.arg_count, 4 | 5) {
        return None;
    }
    let decls = &body.local_decls;
    let raw = decls[mir::Local::from_usize(idx)].ty;
    let field = fresh_field(tcx, decls, raw)?;
    let width = |t: ty::Ty<'tcx>| {
        matches!(*t.kind(), ty::Adt(adt, args)
        if super::super::calls::is_core_option(tcx, adt.did())
            && args.types().next() == Some(tcx.types.usize))
    };
    if decls.iter().skip(1).any(|d| d.ty == decls[mir::RETURN_PLACE].ty)
        || decls[mir::Local::from_usize(3)].ty != tcx.types.usize
        || !decls.iter().skip(4).take(body.arg_count - 3).all(|d| width(d.ty))
    {
        return None;
    }
    let a = decls[mir::Local::from_usize(1)].ty;
    let b = decls[mir::Local::from_usize(2)].ty;
    let mut f = Fresh {
        protected: decls.iter().map(|d| d.ty == a || d.ty == b).collect(),
        copies: vec![],
        store: None,
        invalid: false,
    };
    f.protected[0] = true;
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, st) in data.statements.iter().enumerate() {
            let mir::StatementKind::Assign(pair) = &st.kind else { continue };
            let (dst, rv) = &**pair;
            let loc = mir::Location { block, statement_index };
            if dst.local == mir::RETURN_PLACE {
                if !matches!(rv, mir::Rvalue::Aggregate(..)) || f.store.replace(loc).is_some() {
                    return None;
                }
            } else if f.protected[dst.local.as_usize()]
                && let mir::Rvalue::Use(mir::Operand::Move(src) | mir::Operand::Copy(src), _) = rv
                && f.protected[src.local.as_usize()]
                && decls[src.local].ty == decls[dst.local].ty
            {
                f.copies.push(loc);
            }
        }
        f.visit_basic_block_data(block, data);
    }
    (!f.invalid && f.store.is_some()).then_some(field)
}

fn is_service(t: &ir::Ty) -> bool {
    matches!(t, ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
        if matches!(&**pointee, ir::Ty::OpaqueHandle(_)))
}

// When a receiver is stored behind another reference, keep the
// enclosing recursion stack. A reader cannot make recursive fields
// disappear or restart the traversal from an empty stack.
fn shared_service<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
    accepts: fn(&super::StubUses) -> bool,
) -> Option<ir::Ty> {
    let ty::Ref(_, inner, Mutability::Not) = *t.kind() else { return None };
    let ty::Adt(adt, _) = *inner.kind() else { return None };
    if !super::STUB_HANDLES.with_borrow(|m| m.get(&adt.did()).is_some_and(accepts))
        || !inner.is_freeze(tcx, TypingEnv::fully_monomorphized())
        || adt.repr().packed()
    {
        return None;
    }
    super::ty_in_position(tcx, t, visiting, super::Position::Direct).ok().filter(is_service)
}

pub(in crate::extract) fn shared_service_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Option<ir::Ty> {
    let ty::Ref(_, inner, Mutability::Not) = *t.kind() else { return None };
    if let Some(service) = super::shared_txn_handle(tcx, inner).ok()? {
        return Some(ir::Ty::Ref {
            mutability: ir::Mutability::Shared,
            pointee: Box::new(service),
        });
    }
    shared_service(tcx, t, visiting, |u| u.byte_reader || u.shared_arg)
}

pub(in crate::extract) fn service<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ir::Ty> {
    shared_service(tcx, t, &mut Vec::new(), |u| u.size_query)
}

// Keep the offset and alignment of every unread slot. No projection,
// whole-value operation, reborrow or address of these slots is accepted.
pub(super) fn query_slot<'tcx>(
    tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>, key: &str, index: usize,
) -> Option<ir::Ty> {
    if (key.starts_with(QUERY_VIEW) || key.starts_with(SIZE_VIEW))
        && let Some(item) = service(tcx, raw)
    {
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

// Preserve the compiler's layout for unread slots. Reads rejects
// every access to these extents, including passing them as pointers.
// Only SIZE_VIEW may expose an actual service reference here.
pub(super) fn owned_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
    key: &str,
    index: usize,
    visiting: &mut Vec<RecVisit>,
) -> super::Result<ir::Ty> {
    match *raw.kind() {
        _ if raw == tcx.types.usize => return super::ty_in(tcx, raw, visiting),
        ty::Adt(def, args)
            if super::is_core_option(tcx, def.did()) && args.type_at(0) == tcx.types.usize =>
        {
            return super::ty_in(tcx, raw, visiting);
        }
        ty::Adt(def, _)
            if super::core_or_alloc_def_path(tcx, def.did()).as_deref()
                == Some("alloc::vec::Vec") =>
        {
            let t = super::ty_in(tcx, raw, visiting)?;
            if matches!(&t, ir::Ty::Vec { elem } if record(elem))
                || ((key.starts_with(BORROWED_VIEW) || key.starts_with(SIZE_VIEW))
                    && t.is_borrowing_buffer_v2())
            {
                return Ok(t);
            }
        }
        ty::Ref(_, service, Mutability::Not)
            if matches!(*service.kind(), ty::Adt(def, _)
                if def.did().is_local() && def.is_struct()) => {}
        _ => return Err(format!("unsupported sequential buffer field {raw:?}")),
    }
    query_slot(tcx, raw, key, index)
        .ok_or_else(|| format!("unsupported sequential buffer slot {raw:?}"))
}

// A shared sizing query takes counters. A single-child query can
// return an optional record by value. A writer cannot receive a second
// pointer or return anything borrowed from the owner.
fn owned_signature<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, vector: bool) -> bool {
    let result = body.local_decls[mir::RETURN_PLACE].ty;
    let mut args = body.local_decls.iter().skip(2).take(body.arg_count - 1);
    if vector {
        result.is_unit()
            && args.all(|d| {
                matches!(*d.ty.kind(), ty::Uint(_))
                    || super::ty(tcx, d.ty).is_ok_and(|t| integers(&t))
            })
    } else {
        (result == tcx.types.usize || optional_record(tcx, result))
            && args.all(|d| d.ty == tcx.types.usize)
    }
}

struct Reads<'a> {
    arg: usize,
    fields: &'a [ir::Ty],
    seen: bool,
    owned: bool,
    vector: bool,
    pairs: bool,
    keys: bool,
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
        if self.owned && !self.keys && !self.pairs {
            let [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(i, _)] =
                place.projection.as_ref()
            else {
                self.invalid = true;
                return;
            };
            match (ctx, self.fields.get(i.as_usize())) {
                (PlaceContext::NonMutatingUse(Read::Copy), Some(t))
                    if is_service(t) || matches!(t, ir::Ty::Int(_) | ir::Ty::Option { .. }) =>
                {
                    self.read = true;
                }
                (PlaceContext::NonMutatingUse(Read::SharedBorrow), Some(ir::Ty::Vec { elem }))
                    if record(elem) || elem.is_borrowing_vec_element() =>
                {
                    self.read = true;
                }
                (PlaceContext::MutatingUse(Write::Borrow), Some(ir::Ty::Vec { elem }))
                    if record(elem) =>
                {
                    self.vector = true
                }
                _ => self.invalid = true,
            }
            return;
        }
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
        // Pair and key writers update running sizes. Neither can
        // borrow a counter or copy a service handle.
        if (self.pairs || self.keys)
            && matches!(
                ctx,
                PlaceContext::MutatingUse(Write::Store)
                    | PlaceContext::NonMutatingUse(Read::Copy | Read::Move)
            )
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
            && (if self.pairs {
                elem.is_byte_pair()
            } else if self.keys {
                elem.is_byte_cow()
            } else {
                record(elem)
            })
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
    if !matches!(body.arg_count, 2 | 3) || !body.local_decls[mir::RETURN_PLACE].ty.is_unit() {
        return false;
    }
    let raw = body.local_decls[mir::Local::from_usize(1)].ty;
    if !matches!(raw.kind(), ty::Ref(_, _, Mutability::Mut)) {
        return false;
    }
    if !body.local_decls.iter().skip(2).take(body.arg_count - 1).all(|d| {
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
            && (args.len() == 3 || (body.arg_count == 2 && args.len() == 2))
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
    )
    .ok()?;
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
/// integers and flat records. A key or pair update takes one or two
/// shared byte slices and may update integer fields. A writer cannot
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
    let owned = current_aliasing_mode() == ir::AliasingMode::NoAliasingV2;
    if idx == 0
        || body.arg_count == 0
        || (owned && option)
        || (!owned && current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3)
    {
        return None;
    }
    let from_reader = body.arg_count == 2
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)
            .is_ok_and(|t| t.is_reader_ref());
    let forward = ((!owned && body.arg_count == 3)
        || from_reader
        || (body.arg_count == 3
            && super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)
                .is_ok_and(|t| t.is_shared_view_v2())))
        && forwards(tcx, body, idx);
    if idx != 1 && !forward {
        return None;
    }
    let raw = body.local_decls[mir::Local::from_usize(idx)].ty;
    let ty::Ref(_, owner, kind) = *raw.kind() else { return None };
    let vector = kind == Mutability::Mut;
    let writer = vector && body.local_decls[mir::RETURN_PLACE].ty.is_unit();
    let pairs = writer
        && body.arg_count == 3
        && body
            .local_decls
            .iter()
            .skip(2)
            .take(2)
            .all(|d| super::ty(tcx, d.ty).is_ok_and(|t| t.is_shared_bytes()));
    let keys = writer
        && body.arg_count == 2
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)
            .is_ok_and(|t| t.is_shared_bytes());
    let sizing = owned
        && !vector
        && body.arg_count == 1
        && body.local_decls[mir::RETURN_PLACE].ty == tcx.types.bool;
    let planning = owned
        && !vector
        && body.arg_count == 3
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)
            .is_ok_and(|t| t.is_shared_view_v2())
        && matches!(*body.local_decls[mir::Local::from_usize(3)].ty.kind(),
            ty::Ref(_, t, Mutability::Not) if matches!(*t.kind(),
                ty::Slice(elem) if elem == tcx.types.usize));
    if owned
        && !forward
        && !pairs
        && !keys
        && !sizing
        && !planning
        && !owned_signature(tcx, body, vector)
    {
        return None;
    }
    if option && (vector || body.arg_count != 1) {
        return None;
    }
    let query = (!owned || planning)
        && !vector
        && body.arg_count == 3
        && super::ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)
            .is_ok_and(|t| t.is_owned_data() && !t.has_heap_handle_v2() && !t.has_raw_ptr_tb())
        && body.local_decls.iter().skip(2).take(2).all(|d| {
            matches!(*d.ty.kind(), ty::Ref(_, _, Mutability::Not))
                && super::ty(tcx, d.ty).is_ok_and(|t| t.is_supported_tb_local())
        });
    let bounds = !owned
        && !forward
        && !vector
        && !option
        && idx == 1
        && body.arg_count == 3
        && body.local_decls[mir::RETURN_PLACE].ty == tcx.types.bool
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty).is_ok_and(|t| {
            matches!(t, ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
                if pointee.byte_arc_move_record())
        })
        && super::ty(tcx, body.local_decls[mir::Local::from_usize(3)].ty)
            .is_ok_and(|t| matches!(t, ir::Ty::Enum(_)));
    if !owned
        && !bounds
        && !forward
        && !query
        && !body.local_decls.iter().take(body.arg_count + 1).enumerate().all(|(i, d)| {
            if i == 0 && option {
                return matches!(d.ty.kind(), ty::Int(_) | ty::Uint(_))
                    || super::ty(tcx, d.ty).is_ok_and(|t| integers(&t));
            }
            if i == 0 && vector {
                return d.ty.is_unit();
            }
            i == idx
                || matches!(d.ty.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool)
                || (i == 0 && optional_record(tcx, d.ty))
                || (i == 0 && status(tcx, d.ty))
                || (i > idx && (pairs || keys))
                || (i > idx && vector && super::ty(tcx, d.ty).is_ok_and(|t| integers(&t)))
        })
    {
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
    // In a unit with an external byte reader a caller can alternate
    // pushing records and borrowed keys. Keep the key loan visible
    // in both callees, so all three use exactly the same receiver.
    // A standalone record update still works on an unread key slot.
    let child = owned
        && vector
        && body.arg_count == 3
        && super::STUB_HANDLES.with_borrow(|h| h.values().any(|u| u.byte_reader))
        && owned_signature(tcx, body, vector)
        && adt.non_enum_variant().fields.iter().any(|f| {
            let Ok(t) = tcx.try_normalize_erasing_regions(env, f.ty(tcx, args)) else {
                return false;
            };
            matches!(*t.kind(), ty::Adt(def, _) if super::core_or_alloc_def_path(tcx, def.did())
                .as_deref() == Some("alloc::vec::Vec"))
                && super::ty(tcx, t)
                    .is_ok_and(|v| matches!(v, ir::Ty::Vec { elem } if elem.is_byte_cow()))
        });
    let borrowing = owned
        && (keys
            || pairs
            || child
            || forward
            || (!vector
                && body.arg_count == 1
                && body.local_decls[mir::RETURN_PLACE].ty == tcx.types.usize
                && body.local_decls.iter().skip(2).any(|d| {
                    matches!(*d.ty.kind(), ty::Ref(_, t, Mutability::Not)
                if super::ty(tcx, t).is_ok_and(|slot| slot.is_borrowing_buffer_v2()))
                })));
    let prefix = if sizing {
        SIZE_VIEW
    } else if planning {
        if !query {
            return None;
        }
        "anneal:field-view:v1:"
    } else if borrowing {
        BORROWED_VIEW
    } else if owned {
        OWNED_VIEW
    } else {
        "anneal:field-view:v1:"
    };
    let kind = if bounds {
        "bounds:"
    } else if vector {
        "vector:"
    } else if query {
        "query:"
    } else if option {
        "option:"
    } else {
        ""
    };
    let projected = struct_ty_with_args(
        tcx,
        owner,
        adt,
        args,
        StructIdentity::FieldView(format!("{prefix}{kind}{key}")),
        &mut visiting,
    )
    .ok()?;
    let supported = if sizing || planning {
        projected.is_service_query_v2()
    } else if borrowing {
        projected.is_borrowing_buffer_v2()
    } else if owned {
        projected.is_owned_data()
    } else {
        ((option || query) && projected.is_supported_tb_struct())
            || projected.is_buffer_owner_tb()
            || (projected.is_owned_data()
                && !projected.has_heap_handle_v2()
                && !projected.has_raw_ptr_tb()
                && !projected.has_interior_mutability_tb())
    };
    if !supported || !matches!(visiting.as_slice(), [RecVisit { back_edge: false, .. }]) {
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
    if !owned && vector && s.fields().iter().any(|f| unread(f) && !matches!(f, ir::Ty::Ref { .. }))
    {
        return None;
    }
    if forward {
        return Some(ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee: Box::new(projected) });
    }
    let mut visitor = Reads {
        arg: idx,
        fields: s.fields(),
        seen: false,
        invalid: false,
        vector: false,
        pairs,
        keys,
        read: false,
        option,
        bounds,
        owned,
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
