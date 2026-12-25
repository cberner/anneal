// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Writes the MIR of a library function whose own body the model cannot run.
//!
//! A [`Builder`] fills one block at a time. [`Builder::call`] ends the current
//! block and continues in a new one, and a block that another one jumps to is
//! reserved first and entered later.

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_hir::LangItem;
use rustc_index::IndexVec;
use rustc_middle::{
    mir::{self, MirPhase, RuntimePhase, UnwindAction},
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_span::{Span, def_id::DefId, respan};

use super::Result;

/// The variants of `Option`: `None`, then `Some(T)`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L597-L606
pub(super) const NONE: VariantIdx = VariantIdx::ZERO;
pub(super) const SOME: VariantIdx = VariantIdx::from_u32(1);

pub(super) struct Builder<'tcx> {
    pub(super) tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    method: DefId,
    params: Vec<mir::Local>,
    span: Span,
    source_info: mir::SourceInfo,
    locals: IndexVec<mir::Local, mir::LocalDecl<'tcx>>,
    blocks: IndexVec<mir::BasicBlock, mir::BasicBlockData<'tcx>>,
    current: mir::BasicBlock,
    unwind: UnwindAction,
}

impl<'tcx> Builder<'tcx> {
    /// A body for `method` with the generic arguments `args`. It starts in its
    /// first block, with locals for the result and the parameters.
    pub(super) fn new(
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        method: DefId,
        args: ty::GenericArgsRef<'tcx>,
    ) -> Result<Self> {
        let span = tcx.def_span(method);
        let mut builder = Self {
            tcx,
            typing_env,
            method,
            params: Vec::new(),
            span,
            source_info: mir::SourceInfo::outermost(span),
            locals: IndexVec::new(),
            blocks: IndexVec::new(),
            current: mir::START_BLOCK,
            unwind: UnwindAction::Continue,
        };
        let sig = builder.signature(method, args)?;
        builder.local(sig.output());
        builder.params = sig.inputs().iter().map(|&t| builder.local(t)).collect();
        builder.reserve();
        Ok(builder)
    }

    fn signature(&self, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Result<ty::FnSig<'tcx>> {
        let sig = self.tcx.fn_sig(def).instantiate(self.tcx, args);
        self.tcx
            .try_normalize_erasing_regions(self.typing_env, sig)
            .map(|sig| self.tcx.instantiate_bound_regions_with_erased(sig))
            .map_err(|_| "its signature cannot be normalized".to_owned())
    }

    pub(super) fn params(&self) -> Vec<mir::Local> {
        self.params.clone()
    }

    pub(super) fn ty(&self, local: mir::Local) -> ty::Ty<'tcx> {
        self.locals[local].ty
    }

    pub(super) fn local(&mut self, t: ty::Ty<'tcx>) -> mir::Local {
        self.locals.push(mir::LocalDecl::new(t, self.span))
    }

    /// An empty block to [`enter`](Self::enter) later.
    pub(super) fn reserve(&mut self) -> mir::BasicBlock {
        self.blocks.push(mir::BasicBlockData::new(None, false))
    }

    pub(super) fn enter(&mut self, block: mir::BasicBlock) {
        self.current = block;
    }

    pub(super) fn current(&self) -> mir::BasicBlock {
        self.current
    }

    /// The index that the next local will get.
    pub(super) fn next_local(&self) -> mir::Local {
        self.locals.next_index()
    }

    /// Make every local since `first` live for one round of the loop that
    /// starts at `head`, ends at `last`, and leaves for `exit`.
    pub(super) fn one_round(
        &mut self,
        first: mir::Local,
        head: mir::BasicBlock,
        last: mir::BasicBlock,
        exit: mir::BasicBlock,
    ) {
        let mark = |kind: fn(mir::Local) -> mir::StatementKind<'tcx>| {
            (first..self.next_local())
                .map(|l| mir::Statement::new(self.source_info, kind(l)))
                .collect::<Vec<_>>()
        };
        let live = mark(mir::StatementKind::StorageLive);
        let dead = mark(mir::StatementKind::StorageDead);
        self.blocks[head].statements.splice(0..0, live);
        self.blocks[last].statements.extend(dead.clone());
        self.blocks[exit].statements.splice(0..0, dead);
    }

    fn statement(&mut self, kind: mir::StatementKind<'tcx>) {
        let statement = mir::Statement::new(self.source_info, kind);
        self.blocks[self.current].statements.push(statement);
    }

    pub(super) fn assign(&mut self, place: impl Into<mir::Place<'tcx>>, value: mir::Rvalue<'tcx>) {
        self.statement(mir::StatementKind::Assign(Box::new((place.into(), value))));
    }

    pub(super) fn set(&mut self, place: impl Into<mir::Place<'tcx>>, value: mir::Operand<'tcx>) {
        self.assign(place, mir::Rvalue::Use(value, mir::WithRetag::Yes));
    }

    pub(super) fn copy(&self, local: mir::Local) -> mir::Operand<'tcx> {
        mir::Operand::Copy(local.into())
    }

    pub(super) fn mov(&self, local: mir::Local) -> mir::Operand<'tcx> {
        mir::Operand::Move(local.into())
    }

    /// The payload of an `Option` in `local` that is `Some`.
    pub(super) fn payload(&self, local: mir::Local) -> Result<mir::Operand<'tcx>> {
        let (option, t) = self.option(self.ty(local))?;
        let some = self.tcx.mk_place_downcast(local.into(), option, SOME);
        Ok(mir::Operand::Move(self.tcx.mk_place_field(some, FieldIdx::ZERO, t)))
    }

    /// `Option` and its payload type, if `t` is one.
    pub(super) fn option(&self, t: ty::Ty<'tcx>) -> Result<(ty::AdtDef<'tcx>, ty::Ty<'tcx>)> {
        match *t.kind() {
            ty::Adt(adt, args) if super::super::calls::is_core_option(self.tcx, adt.did()) => {
                Ok((adt, args.type_at(0)))
            }
            _ => Err(format!("{t:?} is not an `Option`")),
        }
    }

    /// `None`, or `Some` of a field, as a value of the `Option` type `t`.
    pub(super) fn variant(
        &self,
        t: ty::Ty<'tcx>,
        payload: Option<mir::Operand<'tcx>>,
    ) -> Result<mir::Rvalue<'tcx>> {
        let (option, inner) = self.option(t)?;
        let variant = if payload.is_some() { SOME } else { NONE };
        let args = self.tcx.mk_args(&[inner.into()]);
        let kind = mir::AggregateKind::Adt(option.did(), variant, args, None, None);
        Ok(mir::Rvalue::Aggregate(Box::new(kind), payload.into_iter().collect()))
    }

    pub(super) fn tuple(&self, fields: Vec<mir::Operand<'tcx>>) -> mir::Rvalue<'tcx> {
        mir::Rvalue::Aggregate(Box::new(mir::AggregateKind::Tuple), IndexVec::from_raw(fields))
    }

    /// A new local with a tuple of `fields`.
    pub(super) fn tuple_local(&mut self, fields: Vec<mir::Operand<'tcx>>) -> mir::Local {
        let types = fields.iter().map(|f| f.ty(&self.locals, self.tcx));
        let tuple = self.local(ty::Ty::new_tup_from_iter(self.tcx, types));
        self.assign(tuple, self.tuple(fields));
        tuple
    }

    pub(super) fn borrow(
        &self,
        kind: ty::Mutability,
        place: impl Into<mir::Place<'tcx>>,
    ) -> mir::Rvalue<'tcx> {
        let kind = match kind {
            ty::Mutability::Not => mir::BorrowKind::Shared,
            ty::Mutability::Mut => mir::BorrowKind::Mut { kind: mir::MutBorrowKind::Default },
        };
        mir::Rvalue::Ref(self.tcx.lifetimes.re_erased, kind, place.into())
    }

    pub(super) fn place_ty(&self, place: mir::Place<'tcx>) -> ty::Ty<'tcx> {
        place.ty(&self.locals, self.tcx).ty
    }

    /// A new local with a reference to `place`.
    pub(super) fn reference(
        &mut self,
        kind: ty::Mutability,
        place: impl Into<mir::Place<'tcx>>,
    ) -> mir::Local {
        let place = place.into();
        let t = ty::Ty::new_ref(self.tcx, self.tcx.lifetimes.re_erased, self.place_ty(place), kind);
        let reference = self.local(t);
        self.assign(reference, self.borrow(kind, place));
        reference
    }

    /// A new local with the value of `operand`.
    pub(super) fn value(&mut self, operand: mir::Operand<'tcx>) -> mir::Local {
        let value = self.local(operand.ty(&self.locals, self.tcx));
        self.set(value, operand);
        value
    }

    pub(super) fn boolean(&self, value: bool) -> mir::Operand<'tcx> {
        let bits = mir::interpret::Scalar::from_bool(value);
        mir::Operand::const_from_scalar(self.tcx, self.tcx.types.bool, bits, self.span)
    }

    pub(super) fn usize(&self, value: u64) -> mir::Operand<'tcx> {
        let bits = mir::interpret::Scalar::from_target_usize(value, &self.tcx);
        mir::Operand::const_from_scalar(self.tcx, self.tcx.types.usize, bits, self.span)
    }

    pub(super) fn goto(&mut self, target: mir::BasicBlock) {
        self.end(mir::TerminatorKind::Goto { target });
    }

    pub(super) fn ret(&mut self) {
        self.end(mir::TerminatorKind::Return);
    }

    fn end(&mut self, kind: mir::TerminatorKind<'tcx>) {
        let terminator = mir::Terminator { source_info: self.source_info, kind };
        self.blocks[self.current].terminator = Some(terminator);
    }

    /// Go to `then` if the `bool` in `local` is true and to `otherwise` if not.
    pub(super) fn branch(
        &mut self,
        local: mir::Local,
        then: mir::BasicBlock,
        otherwise: mir::BasicBlock,
    ) {
        let targets = mir::SwitchTargets::static_if(0, otherwise, then);
        self.end(mir::TerminatorKind::SwitchInt { discr: self.mov(local), targets });
    }

    /// Go to `none` or `some`, depending on the `Option` in `option`.
    pub(super) fn branch_option(
        &mut self,
        option: mir::Local,
        none: mir::BasicBlock,
        some: mir::BasicBlock,
    ) {
        let tag = self.local(self.tcx.types.isize);
        self.assign(tag, mir::Rvalue::Discriminant(option.into()));
        let never = self.reserve();
        let cases = [(NONE.as_u32().into(), none), (SOME.as_u32().into(), some)];
        let targets = mir::SwitchTargets::new(cases.into_iter(), never);
        self.end(mir::TerminatorKind::SwitchInt { discr: self.mov(tag), targets });
        self.enter(never);
        self.end(mir::TerminatorKind::Unreachable);
    }

    /// The type that `def` returns with the generic arguments `args`.
    pub(super) fn output(&self, def: DefId, args: &[ty::GenericArg<'tcx>]) -> Result<ty::Ty<'tcx>> {
        Ok(self.signature(def, self.tcx.mk_args(args))?.output())
    }

    /// Call `def` with the generic arguments `args`, store the result in `to`,
    /// and continue in a new block.
    pub(super) fn call(
        &mut self,
        def: DefId,
        args: &[ty::GenericArg<'tcx>],
        operands: Vec<mir::Operand<'tcx>>,
        to: mir::Local,
    ) {
        let next = self.reserve();
        self.end(mir::TerminatorKind::Call {
            func: mir::Operand::function_handle(self.tcx, def, args.iter().copied(), self.span),
            args: operands.into_iter().map(|a| respan(self.span, a)).collect(),
            destination: to.into(),
            target: Some(next),
            unwind: self.unwind,
            call_source: mir::CallSource::Misc,
            fn_span: self.span,
        });
        self.enter(next);
    }

    /// Panic with `message`.
    pub(super) fn panic(&mut self, message: &str) {
        let panic = self.tcx.require_lang_item(LangItem::Panic, self.span);
        let message = super::str_constant(self.tcx, message, self.span);
        let never = self.local(self.tcx.types.never);
        self.end(mir::TerminatorKind::Call {
            func: mir::Operand::function_handle(self.tcx, panic, [], self.span),
            args: Box::new([respan(self.span, message)]),
            destination: never.into(),
            target: None,
            unwind: self.unwind,
            call_source: mir::CallSource::Misc,
            fn_span: self.span,
        });
    }

    fn drop_in(&mut self, local: mir::Local, target: mir::BasicBlock, unwind: UnwindAction) {
        self.end(mir::TerminatorKind::Drop {
            place: local.into(),
            target,
            unwind,
            replace: false,
            drop: None,
            async_fut: None,
        });
    }

    /// Drop `local`, and continue in a new block.
    pub(super) fn drop(&mut self, local: mir::Local) {
        let next = self.reserve();
        self.drop_in(local, next, self.unwind);
        self.enter(next);
    }

    /// From here on, a call or drop that unwinds drops `locals` in this order.
    pub(super) fn unwind_dropping(&mut self, locals: &[mir::Local]) {
        if locals.is_empty() {
            self.unwind = UnwindAction::Continue;
            return;
        }
        let current = self.current;
        let mut cleanup = || self.blocks.push(mir::BasicBlockData::new(None, true));
        let first = cleanup();
        self.unwind = UnwindAction::Cleanup(first);
        self.current = first;
        for &local in locals {
            let next = self.blocks.push(mir::BasicBlockData::new(None, true));
            let terminate = UnwindAction::Terminate(mir::UnwindTerminateReason::InCleanup);
            self.drop_in(local, next, terminate);
            self.current = next;
        }
        self.end(mir::TerminatorKind::UnwindResume);
        self.current = current;
    }

    pub(super) fn finish(self) -> mir::Body<'tcx> {
        let source = mir::MirSource::from_instance(ty::InstanceKind::Item(self.method));
        let scope = mir::SourceScopeData {
            span: self.span,
            parent_scope: None,
            inlined: None,
            inlined_parent_scope: None,
            local_data: mir::ClearCrossCrate::Clear,
        };
        let mut body = mir::Body::new(
            source,
            self.blocks,
            IndexVec::from_raw(vec![scope]),
            self.locals,
            IndexVec::new(),
            self.params.len(),
            Vec::new(),
            self.span,
            None,
            None,
        );
        body.phase = MirPhase::Runtime(RuntimePhase::Optimized);
        body.set_required_consts(Vec::new());
        body
    }
}
