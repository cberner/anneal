// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-time lowering of static closures to existing IR.
//!
//! A closure expression has a unique, unnameable type whose value holds only
//! its captured variables (upvars), and calling it runs the one body that
//! the closure's definition owns. When every call of a closure resolves at
//! compile time to that body, and the closure value stays within captured
//! functions or is returned by one, the closure needs no new IR:
//!
//! - its type lowers to a synthetic struct of its upvar types, with
//!   `rustc`'s verified layout ([`closure_ty`]), admitting owned-data and
//!   borrowed-reference upvars for all closure kinds and raw-pointer upvars
//!   for `FnOnce` closures;
//! - building it lowers to a struct aggregate of the upvar operands
//!   ([`closure_aggregate`]);
//! - each `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once` call whose
//!   `Self` type is the closure lowers to a direct call of the closure body
//!   (including cross-trait `Fn`-via-`FnMut` reborrows and drop-free
//!   `ClosureOnceShim` adapters), with the tupled argument untupled exactly
//!   as `rustc` and Miri do for the `rust-call` ABI ([`closure_call`]);
//! - the closure body is captured as an ordinary callee whose signature is
//!   the untupled one ([`closure_body_signature`]).
//!
//! The library bodies that [`super::expand`] adds also build closures of their
//! own, such as the one in `Iterator::position` that wraps the caller's
//! predicate. These lower to structs in the same way, and `super::expand`
//! replaces every call of one by its body.
//!
//! Every other closure use fails closed ([`check_closure_escapes`]).

use std::borrow::Cow;

use rustc_abi::{ExternAbi, FieldIdx, FieldsShape, Variants};
use rustc_hir::def::DefKind;
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir,
    ty::{self, EarlyBinder, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::{DefId, LocalDefId};

use super::{
    RawTerminator, Result,
    calls::core_or_alloc_def_path,
    canonical_def_path_with_args,
    expand::Expansion,
    generics::{generic_call_instance, is_uninstantiated_callable, item_identity},
    places::place,
    rvalues::operand,
    types::{RecVisit, current_aliasing_mode, ty_in},
};
use crate::ir;

#[cfg(test)]
mod tests;

/// The number of synthetic type parameters that `generics_of` gives a
/// closure: "The args are: closure_kind, closure_signature, upvars."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect/generics_of.rs#L322-L346
const CLOSURE_SYNTHETIC_PARAMS: usize = 3;

/// Whether `t` mentions a closure type anywhere, including inside references,
/// aggregates, and generic arguments.
pub(super) fn mentions_closure(t: ty::Ty<'_>) -> bool {
    t.walk().any(|arg| arg.as_type().is_some_and(|inner| matches!(inner.kind(), ty::Closure(..))))
}

/// Whether `def` is a closure of the sysroot `core` or `alloc`. Its generic
/// arguments include those of the library function around it, so its type does
/// not name one instantiation by itself, as that of a static closure does.
pub(super) fn is_library_closure(tcx: TyCtxt<'_>, def: DefId) -> bool {
    tcx.def_kind(def) == DefKind::Closure
        && !tcx.is_coroutine(def)
        && core_or_alloc_def_path(tcx, def).is_some()
}

/// Whether capture instantiates the function around the closure `def` of the
/// crate, for example because it has a type parameter
/// ([`is_uninstantiated_callable`]). Then each instance of the function has a
/// closure type and a closure body of its own, and the body is captured as an
/// instance too.
pub(crate) fn is_instantiated_closure(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.def_kind(def) == DefKind::Closure
        && !is_uninstantiated_callable(tcx, tcx.typeck_root_def_id_local(def).to_def_id())
}

/// As [`check_closure_def`], for a closure with only one body.
pub(crate) fn check_static_closure_def(tcx: TyCtxt<'_>, def: DefId) -> Result<LocalDefId> {
    let local = check_closure_def(tcx, def)?;
    if is_instantiated_closure(tcx, local) {
        let path = super::generics::canonical_def_path(tcx, def);
        return Err(format!("a closure in a generic function (`{path}`) is unsupported here"));
    }
    Ok(local)
}

/// Admit `def` as a static closure: a plain (non-coroutine) closure defined
/// in the local crate, nested only in other such closures inside a
/// crate-local function or method, and without `#[track_caller]`.
///
/// `generics_of` gives a closure its parent's parameters plus exactly
/// [`CLOSURE_SYNTHETIC_PARAMS`] synthetic type parameters, whose arguments are
/// fixed by type checking. So the arguments of the function around it fix its
/// type and the instantiation of its MIR body. If the function has only one
/// instance ([`is_uninstantiated_callable`]), so does the closure. A closure
/// inside a constant or static is refused.
pub(crate) fn check_closure_def(tcx: TyCtxt<'_>, def: DefId) -> Result<LocalDefId> {
    let path = super::generics::canonical_def_path(tcx, def);
    let Some(local) = def.as_local() else {
        return Err(format!("closure `{path}` is defined outside the local crate"));
    };
    let mut cur = local;
    loop {
        if tcx.def_kind(cur) != DefKind::Closure
            || tcx.is_coroutine(cur.to_def_id())
            || !matches!(
                tcx.type_of(cur).instantiate_identity().skip_norm_wip().kind(),
                ty::Closure(..)
            )
        {
            return Err(format!("`{path}` is not a plain closure"));
        }
        let gens = tcx.generics_of(cur);
        if gens.own_params.len() != CLOSURE_SYNTHETIC_PARAMS
            || gens
                .own_params
                .iter()
                .any(|param| !matches!(param.kind, ty::GenericParamDefKind::Type { .. }))
            || !tcx.predicates_of(cur).predicates.is_empty()
        {
            return Err(format!("closure `{path}` has unexpected generics"));
        }
        let parent = tcx.local_parent(cur);
        match tcx.def_kind(parent) {
            DefKind::Closure => cur = parent,
            DefKind::Fn | DefKind::AssocFn => break,
            other => {
                return Err(format!(
                    "closures outside functions (`{path}` in a {other:?}) are unsupported"
                ));
            }
        }
    }
    if tcx.codegen_fn_attrs(def).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("#[track_caller] closure `{path}` is unsupported"));
    }
    Ok(local)
}

/// `body`, the MIR of `def`, with the closure's own type arguments filled in if
/// `def` is a closure of a function without type or const parameters.
///
/// The arguments are its synthetic type parameters in one place, its promoted
/// constants: "`GenericArgs::identity_for_item(tcx, def)`". Such a constant is
/// read by a literal behind a reference, such as `&[1, 2, 3]`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/promote_consts.rs#L888-L893
pub(crate) fn with_closure_args<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &'a mir::Body<'tcx>,
) -> Cow<'a, mir::Body<'tcx>> {
    if tcx.def_kind(def) != DefKind::Closure {
        return Cow::Borrowed(body);
    }
    match *tcx.type_of(def).instantiate_identity().skip_norm_wip().kind() {
        ty::Closure(_, args) => {
            let body = EarlyBinder::bind(body.clone());
            Cow::Owned(body.instantiate(tcx, args).skip_norm_wip())
        }
        _ => Cow::Borrowed(body),
    }
}

/// Translate the closure type `t` (`ty::Closure(def, args)`) to a synthetic
/// struct of its upvar types.
///
/// `rustc` lays a closure out as a `repr(Rust)` struct of its upvars
/// (`univariant(upvar_tys, StructKind::AlwaysSized)`), and
/// `FieldsShape::Arbitrary` stores "Offsets for the first byte of each field,
/// ordered to match the source definition order". Field `k` of the struct is
/// therefore upvar `k`, which the closure body reads as `(*_1).k` (or
/// `_1.k` for a by-value environment). Size, alignment, and offsets come
/// from `tcx.layout_of`, and each upvar's model layout must agree with
/// `rustc`'s. An upvar may itself be a closure. Owned-data upvars lower via
/// [`ir::StructTy::try_new_synthetic`], and reference and raw-pointer upvars
/// via [`ir::StructTy::try_new_synthetic_ptr_or_ref`]. The body of an `Fn` or
/// `FnMut` closure `C` takes `&C` or `&mut C`, so with reference upvars that is
/// a reference to a place that holds references, which the sequential model
/// follows ([`ir::Ty::is_ref_holder_v2`]). Raw-pointer upvars need an `FnOnce`
/// closure, whose body takes `_1: C` by value, and so do reference upvars in
/// the other models. Interior-mutable (`!Freeze`), `!Unpin`, and drop-glue
/// closures stay refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/layout.rs#L565
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
pub(super) fn closure_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    def: DefId,
    _args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let library = is_library_closure(tcx, def);
    let instantiated = !library && is_instantiated_closure(tcx, check_closure_def(tcx, def)?);
    if t.has_non_region_param() || t.has_non_region_infer() || t.references_error() {
        return Err(format!("generic or erroneous closure type {t:?} is unsupported"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let t = erase(tcx, typing_env, t)?;
    let ty::Closure(_, args) = *t.kind() else {
        return Err(format!("closure type {t:?} normalized to non-closure"));
    };
    let closure_args = args.as_closure();
    let Some(closure_kind) = closure_args.kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure type {t:?} has no inferred kind"));
    };
    // The model has no drop glue for closures; a closure that owns a value
    // with drop glue (such as a captured `Vec`) stays refused.
    if t.needs_drop(tcx, typing_env) {
        return Err(format!("closures with drop glue are unsupported: {t:?}"));
    }
    // Require `Freeze` and `Unpin` unconditionally so synthetic closure
    // structs and `ClosureTemps` references (`&C` / `&mut C`) never introduce
    // unmodeled interior mutability or `!Unpin` invariants.
    if !t.is_freeze(tcx, typing_env) {
        return Err(format!("interior-mutable closures are unsupported: {t:?}"));
    }
    if !t.is_unpin(tcx, typing_env) {
        return Err(format!("!Unpin closures are unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute closure layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited closures are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected closure variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected closure field layout: {t:?}"));
    };
    let upvars = closure_args.upvar_tys();
    if offsets.len() != upvars.len() {
        return Err(format!("closure layout field count disagrees with {t:?}"));
    }
    let mut fields = Vec::with_capacity(upvars.len());
    let mut field_offsets = Vec::with_capacity(upvars.len());
    for (index, upvar) in upvars.iter().enumerate() {
        let field_ty = ty_in(tcx, upvar, visiting)?;
        if !field_ty.rec_ty_wf(None) {
            return Err(format!(
                "a recursive occurrence inside closure upvar {index} of {t:?} is unsupported"
            ));
        }
        if !field_ty.is_owned_data()
            && !field_ty.is_ptr_or_ref_struct_field_v2()
            && !field_ty.is_ref_data_v2()
        {
            return Err(format!(
                "closure upvar {index} of type {upvar:?} is outside Profile v2 struct fields: \
                 {t:?}"
            ));
        }
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("closure upvar {index} in {t:?} lacks layout"))?;
        let upvar_layout = tcx
            .layout_of(typing_env.as_query_input(upvar))
            .map_err(|err| format!("failed to compute layout for {upvar:?}: {err}"))?;
        if upvar_layout.size.bytes() != field_size as u64
            || upvar_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "closure upvar {index} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[FieldIdx::from_usize(index)].bytes())
            .map_err(|_| format!("closure upvar offset overflows usize in {t:?}"))?;
        fields.push(field_ty);
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("closure size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let key = if library {
        format!("anneal:closure:core:v1:{}", canonical_def_path_with_args(tcx, def, args))
    } else if instantiated {
        format!("anneal:closure:v1:rust-path-v1::{}", canonical_def_path_with_args(tcx, def, args))
    } else {
        format!("anneal:closure:v1:{}", item_identity(tcx, def))
    };
    let all_owned = fields.iter().all(ir::Ty::is_owned_data);
    let sty = if all_owned {
        ir::StructTy::try_new_synthetic(key, size, align_log2, field_offsets, fields)
    } else {
        ir::StructTy::try_new_synthetic_ptr_or_ref(key, size, align_log2, field_offsets, fields)
    }
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    let struct_ty = ir::Ty::Struct(sty);
    if !struct_ty.is_supported_v2_local() {
        return Err(format!(
            "closure upvars mix unsupported reference, raw-pointer, or heap-handle fields: {t:?}"
        ));
    }
    // The body of an `Fn` or `FnMut` closure takes a reference to this struct.
    // Only the sequential model follows the references stored in the struct,
    // and none follows a raw pointer there. It is also the only one that runs
    // the iterators over a `Range<usize>` in such a struct.
    let behind_ref = current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        && (struct_ty.is_ref_holder_v2() || struct_ty.is_iterator_v2());
    if !struct_ty.is_owned_data() && closure_kind != ty::ClosureKind::FnOnce && !behind_ref {
        return Err(format!(
            "upvars that hold pointers are unsupported for this {closure_kind:?} closure, whose \
             body takes the environment by reference: {t:?}"
        ));
    }
    Ok(struct_ty)
}

/// Translate `Rvalue::Aggregate(AggregateKind::Closure(def, args), upvars)`
/// to the struct aggregate of [`closure_ty`], whose operands are the upvar
/// values in field order.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1546-L1563
pub(super) fn closure_aggregate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    ops: &[mir::Operand<'tcx>],
    mut fn_ptrs: Option<&mut super::FnPtrCollector<'_, 'tcx>>,
) -> Result<ir::Rvalue> {
    let closure_raw = ty::Ty::new_closure(tcx, def, args);
    let struct_ir = super::types::ty(tcx, closure_raw)?;
    let ir::Ty::Struct(sty) = &struct_ir else {
        return Err(format!("closure {closure_raw:?} did not lower to a struct"));
    };
    if sty.fields().len() != ops.len() {
        return Err(format!("closure aggregate operand count disagrees with {closure_raw:?}"));
    }
    let mut fields = Vec::with_capacity(ops.len());
    for op in ops {
        fields.push(super::rvalues::operand_with_fn_ptrs(
            tcx,
            typing_env,
            op,
            fn_ptrs.as_deref_mut(),
        )?);
    }
    Ok(ir::Rvalue::AggregateStruct { ty: struct_ir, fields })
}

/// The body of a static closure.
pub(super) enum ClosureBody<'tcx> {
    Local(LocalDefId),
    /// See [`is_instantiated_closure`].
    Instance(ty::Instance<'tcx>),
}

/// The body of the crate's closure with the type `ty::Closure(def, args)`.
fn closure_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<ClosureBody<'tcx>> {
    let local = check_closure_def(tcx, def)?;
    if !is_instantiated_closure(tcx, local) {
        return Ok(ClosureBody::Local(local));
    }
    let path = super::generics::canonical_def_path(tcx, def);
    generic_call_instance(tcx, def, args, &path).map(ClosureBody::Instance)
}

/// A call of a static closure's body: the body and the untupled argument list
/// (environment first).
pub(super) struct ClosureCall<'tcx> {
    pub(super) callee: ClosureBody<'tcx>,
    pub(super) args: Vec<ir::Operand>,
}

/// Locals appended after a MIR body's own locals to hold untupled closure
/// Appended locals, current-block prelude statements, and synthesized
/// continuation basic blocks created when lowering untupled closure calls or
/// elaborated drop glue.
///
/// A captured `Call` takes only unprojected locals and constants as operands
/// (`Trusted.MirSemantics.moveDefinitelyDisjoint`), so the field operand
/// `move t.k` of an untupled argument is first moved into a fresh local
/// `_m`, which the call then moves. The fresh locals have no storage
/// markers, so they are live for the whole call frame, like `rustc`'s own
/// always-live temporaries (`always_storage_live_locals`), and the original
/// locals and basic blocks keep their indices.
pub(super) struct ClosureTemps<'tcx> {
    first: usize,
    tys: Vec<ir::Ty>,
    raw_tys: Vec<Option<ty::Ty<'tcx>>>,
    prelude: Vec<ir::Statement>,
    first_block: usize,
    extra_blocks: Vec<(Vec<ir::Statement>, RawTerminator, bool)>,
}

impl<'tcx> ClosureTemps<'tcx> {
    /// No temporaries or extra blocks yet, for a body with `first` locals and
    /// `first_block` basic blocks.
    pub(super) fn new(first: usize, first_block: usize) -> Self {
        Self {
            first,
            tys: Vec::new(),
            raw_tys: Vec::new(),
            prelude: Vec::new(),
            first_block,
            extra_blocks: Vec::new(),
        }
    }

    /// Append a local of type `ty` assigned from `rvalue` just before the call
    /// being lowered, and return its index.
    fn push_rvalue(&mut self, ty: ir::Ty, rvalue: ir::Rvalue) -> Result<u32> {
        let local = self.push_uninit_with_raw(ty, None)?;
        self.prelude.push(ir::Statement::Assign { local, value: rvalue });
        Ok(local)
    }

    /// Append a local of type `ty` assigned from `value` just before the call
    /// being lowered, and return its index.
    pub(super) fn push(&mut self, ty: ir::Ty, value: ir::Operand) -> Result<u32> {
        self.push_rvalue(ty, ir::Rvalue::Use { operand: value, with_retag: false })
    }

    /// Append a reference local of type `ty` created by borrowing `place` just
    /// before the call being lowered, and return its index.
    pub(super) fn push_ref(
        &mut self,
        ty: ir::Ty,
        mutability: ir::Mutability,
        place: ir::Place,
    ) -> Result<u32> {
        self.push_rvalue(ty, ir::Rvalue::Ref { mutability, place })
    }

    /// Append a local of type `ty` (recording optional `raw_ty` for Tree
    /// Borrows metadata) that no prelude statement assigns, and return its
    /// index.
    pub(super) fn push_uninit_with_raw(
        &mut self,
        ty: ir::Ty,
        raw_ty: Option<ty::Ty<'tcx>>,
    ) -> Result<u32> {
        let local = u32::try_from(self.first + self.tys.len())
            .map_err(|_| "too many locals for lowered closure/drop temporaries".to_owned())?;
        self.tys.push(ty);
        self.raw_tys.push(raw_ty);
        Ok(local)
    }

    /// Append a local of type `ty` that no prelude statement assigns, and
    /// return its index.
    pub(super) fn push_uninit(&mut self, ty: ir::Ty) -> Result<u32> {
        self.push_uninit_with_raw(ty, None)
    }

    /// Append statements to the prelude of the block currently being lowered.
    pub(super) fn push_prelude_stmts(&mut self, stmts: impl IntoIterator<Item = ir::Statement>) {
        self.prelude.extend(stmts);
    }

    /// Reserve a new synthesized basic block appended after the compiler's
    /// basic blocks, returning its block index.
    pub(super) fn reserve_block_with_cleanup(&mut self, cleanup: bool) -> Result<u32> {
        let id = u32::try_from(self.first_block + self.extra_blocks.len())
            .map_err(|_| "too many basic blocks for lowered drop glue".to_owned())?;
        self.extra_blocks.push((
            Vec::new(),
            RawTerminator::Resolved(ir::Terminator::Unreachable),
            cleanup,
        ));
        Ok(id)
    }

    pub(super) fn reserve_block(&mut self) -> Result<u32> {
        self.reserve_block_with_cleanup(false)
    }

    /// Populate a previously reserved synthesized basic block.
    pub(super) fn set_block_with_cleanup(
        &mut self,
        block_id: u32,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
        cleanup: bool,
    ) {
        let slot = (block_id as usize)
            .checked_sub(self.first_block)
            .expect("synthesized block id below first_block");
        self.extra_blocks[slot] = (stmts, term, cleanup);
    }

    pub(super) fn set_block(
        &mut self,
        block_id: u32,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
    ) {
        self.set_block_with_cleanup(block_id, stmts, term, false);
    }

    /// Append a complete synthesized basic block and return its block index.
    pub(super) fn push_block_with_cleanup(
        &mut self,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
        cleanup: bool,
    ) -> Result<u32> {
        let id = self.reserve_block_with_cleanup(cleanup)?;
        self.set_block_with_cleanup(id, stmts, term, cleanup);
        Ok(id)
    }

    pub(super) fn push_block(
        &mut self,
        stmts: Vec<ir::Statement>,
        term: RawTerminator,
    ) -> Result<u32> {
        self.push_block_with_cleanup(stmts, term, false)
    }

    /// Assignments to append to the block whose terminator was just lowered.
    pub(super) fn take_prelude(&mut self) -> Vec<ir::Statement> {
        std::mem::take(&mut self.prelude)
    }

    /// Consume the builder into its appended local IR types, optional raw
    /// `rustc` types (for Tree Borrows metadata), and synthesized basic blocks.
    pub(super) fn into_parts(
        self,
    ) -> (Vec<ir::Ty>, Vec<Option<ty::Ty<'tcx>>>, Vec<(Vec<ir::Statement>, RawTerminator, bool)>)
    {
        (self.tys, self.raw_tys, self.extra_blocks)
    }
}

/// If `callee_did` is `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once`
/// of a closure type, the closure type and the trait's closure kind.
fn fn_trait_call_on_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
) -> Option<(ty::ClosureKind, ty::Ty<'tcx>)> {
    let trait_did = tcx.trait_of_assoc(callee_did)?;
    let kind = tcx.fn_trait_kind_from_def_id(trait_did)?;
    let self_ty = generic_args.types().next()?;
    matches!(self_ty.kind(), ty::Closure(..)).then_some((kind, self_ty))
}

/// Lower a call `<C as Fn*<Args>>::call*(env, args)` whose `Self` type `C` is
/// a closure to a direct call of the closure's body, or return `None` when
/// the callee is not such a call.
///
/// Upstream `Instance::resolve_closure` (`needs_fn_once_adapter_shim`) admits
/// six `(closure_kind, trait_kind)` pairs:
///
/// - Same-kind calls (`(Fn, Fn)`, `(FnMut, FnMut)`, `(FnOnce, FnOnce)`)
///   resolve to `InstanceKind::Item(closure_def)` with `closure_args`. The
///   caller's `env` operand already has the body's `_1` type (`&C`, `&mut C`,
///   or `C`), so it is passed directly.
/// - `(Fn, FnMut)` resolves to `InstanceKind::Item(closure_def)` with
///   `closure_args`, while the caller passes `env: &mut C` and the body
///   expects `_1: &C`. Capture moves `env` into a fresh local `_m_mut: &mut C`
///   and emits a shared reborrow `_m_ref: &C = &(*_m_mut)` in [`ClosureTemps`]
///   before untupling `args`, passing `move _m_ref`.
/// - `(Fn, FnOnce)` and `(FnMut, FnOnce)` resolve to
///   `InstanceKind::ClosureOnceShim { call_once, track_caller: false }` whose
///   `args` are `[C, TupledInputs]`. Upstream `build_call_shim` borrows `self`
///   by reference, invokes the closure body, and drops `self`. Because
///   `closure_ty` requires `!C.needs_drop`, the post-call drop is a no-op;
///   capture moves `env: C` into a fresh local `_m_env: C` and borrows it
///   (`&C` for `Fn`, `&mut C` for `FnMut`) into `_m_ref` in [`ClosureTemps`],
///   passing `move _m_ref`.
///
/// Invalid kind pairs (`(FnMut, Fn)`, `(FnOnce, Fn)`, `(FnOnce, FnMut)`),
/// `track_caller: true` shims, drop-glue shims, and adapters that would form
/// an unsupported `&C`/`&mut C` local (such as a reference to a pointer-bearing
/// struct) stay refused fail-closed.
///
/// Calls through the `Fn*` traits use the `rust-call` ABI, whose last
/// argument is a tuple of the closure's parameters, while the closure body
/// takes them as separate locals after the environment (its `spread_arg` is
/// `None`). Miri's `init_fn_call` untuples a `rust-call` caller's last
/// argument into its fields (`fn_arg_project_field` keeps `Copy` arguments
/// as copies and in-place `Move` arguments in place), and codegen's
/// `fn_abi` splits it the same way. Capture admits the tuple operand only as
/// `move t` of a tuple temporary that is never borrowed
/// ([`check_tuple_temp`]): `t` is only assigned as a whole and moved as a
/// whole. No pointer to `t` or its fields can exist, and `t` is not the call's
/// destination, so the in-place argument protection and move disjointness that
/// `Trusted.MirSemantics` applies to call operands cannot be observed for `t`.
/// Its fields `t.0, t.1, ...` are then moved into fresh locals
/// ([`ClosureTemps`]) that the call moves, which passes exactly the values Miri
/// passes. A `()` constant (which must evaluate to the zero-sized unit
/// constant) and a `()` temporary pass no operands. `copy t`, a projected `t`,
/// any other constant tuple, and a tuple local with any other use are refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L305-L325
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L704-L716
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L755-L779
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L912-L939
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/shim.rs#L99-L109
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L661-L683
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L62-L71
pub(super) fn closure_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    destination: mir::Place<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    temps: &mut ClosureTemps<'tcx>,
) -> Result<Option<ClosureCall<'tcx>>> {
    enum EnvAdapter {
        Direct,
        ReborrowMutToShared,
        BorrowOwnedToRef(ir::Mutability),
    }

    let Some((trait_kind, closure_ty)) = fn_trait_call_on_closure(tcx, callee_did, generic_args)
    else {
        return Ok(None);
    };
    let ty::Closure(closure_def, closure_args) = *closure_ty.kind() else {
        return Ok(None);
    };
    let callee = closure_body(tcx, closure_def, closure_args)?;
    let path = super::generics::canonical_def_path(tcx, closure_def);
    let Some(closure_kind) = closure_args.as_closure().kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure `{path}` has no inferred kind"));
    };
    let [env, tupled] = args else {
        return Err(format!("call of closure `{path}` has {} arguments, expected 2", args.len()));
    };
    let tupled_ty = tupled.node.ty(body, tcx);
    let ty::Tuple(elems) = *tupled_ty.kind() else {
        return Err(format!("closure `{path}` argument is not a tuple: {tupled_ty:?}"));
    };
    let adapter = match (closure_kind, trait_kind) {
        (ty::ClosureKind::Fn, ty::ClosureKind::Fn)
        | (ty::ClosureKind::FnMut, ty::ClosureKind::FnMut)
        | (ty::ClosureKind::FnOnce, ty::ClosureKind::FnOnce) => EnvAdapter::Direct,
        (ty::ClosureKind::Fn, ty::ClosureKind::FnMut) => EnvAdapter::ReborrowMutToShared,
        (ty::ClosureKind::Fn, ty::ClosureKind::FnOnce) => {
            EnvAdapter::BorrowOwnedToRef(ir::Mutability::Shared)
        }
        (ty::ClosureKind::FnMut, ty::ClosureKind::FnOnce) => {
            EnvAdapter::BorrowOwnedToRef(ir::Mutability::Mut)
        }
        (ty::ClosureKind::FnMut | ty::ClosureKind::FnOnce, _) => {
            return Err(format!(
                "calling {closure_kind:?} closure `{path}` through {trait_kind:?} is unsupported"
            ));
        }
    };
    match (&adapter, ty::Instance::try_resolve(tcx, typing_env, callee_did, generic_args)) {
        (
            EnvAdapter::Direct | EnvAdapter::ReborrowMutToShared,
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args: resolved_args })),
        ) if resolved == closure_def
            && erase(tcx, typing_env, ty::Ty::new_closure(tcx, resolved, resolved_args))?
                == erase(tcx, typing_env, closure_ty)? => {}
        (
            EnvAdapter::BorrowOwnedToRef(_),
            Ok(Some(ty::Instance {
                def: ty::InstanceKind::ClosureOnceShim { call_once, track_caller },
                args: resolved_args,
            })),
        ) => {
            if call_once != callee_did || track_caller {
                return Err(format!(
                    "unsupported ClosureOnceShim for `{path}` (track_caller={track_caller})"
                ));
            }
            if closure_ty.needs_drop(tcx, typing_env) {
                return Err(format!("ClosureOnceShim for `{path}` with drop glue is unsupported"));
            }
            if resolved_args.len() != 2
                || erase(tcx, typing_env, resolved_args.type_at(0))?
                    != erase(tcx, typing_env, closure_ty)?
                || erase(tcx, typing_env, resolved_args.type_at(1))?
                    != erase(tcx, typing_env, tupled_ty)?
            {
                return Err(format!(
                    "ClosureOnceShim arguments for `{path}` disagree with call site"
                ));
            }
        }
        (_, other) => {
            return Err(format!(
                "call of closure `{path}` does not resolve to its body: {other:?}"
            ));
        }
    }
    let env_ty = env.node.ty(body, tcx);
    let expected_caller_env = tcx.closure_env_ty(closure_ty, trait_kind, tcx.lifetimes.re_erased);
    if erase(tcx, typing_env, env_ty)? != erase(tcx, typing_env, expected_caller_env)? {
        return Err(format!(
            "closure `{path}` environment operand has type {env_ty:?}, expected \
             {expected_caller_env:?}"
        ));
    }
    let mut lowered = Vec::with_capacity(1 + elems.len());
    let env_op = operand(tcx, typing_env, &env.node)?;
    match adapter {
        EnvAdapter::Direct => lowered.push(env_op),
        EnvAdapter::ReborrowMutToShared => {
            let expected_body_env =
                tcx.closure_env_ty(closure_ty, closure_kind, tcx.lifetimes.re_erased);
            let caller_env_ir = super::types::ty(tcx, expected_caller_env)?;
            let body_env_ir = super::types::ty(tcx, expected_body_env)?;
            if !body_env_ir.is_supported_v2_local() {
                return Err(format!(
                    "closure `{path}` reborrow environment type {body_env_ir:?} is unsupported"
                ));
            }
            let env_mut = temps.push(caller_env_ir, env_op)?;
            let env_ref = temps.push_ref(
                body_env_ir,
                ir::Mutability::Shared,
                ir::Place { local: env_mut, projection: vec![ir::PlaceElem::Deref] },
            )?;
            lowered.push(ir::Operand::Move { local: env_ref });
        }
        EnvAdapter::BorrowOwnedToRef(mutability) => {
            let expected_body_env =
                tcx.closure_env_ty(closure_ty, closure_kind, tcx.lifetimes.re_erased);
            let caller_env_ir = super::types::ty(tcx, expected_caller_env)?;
            let body_env_ir = super::types::ty(tcx, expected_body_env)?;
            if !body_env_ir.is_supported_v2_local() {
                return Err(format!(
                    "closure `{path}` shim environment type {body_env_ir:?} is unsupported"
                ));
            }
            let env_val = temps.push(caller_env_ir, env_op)?;
            let env_ref = temps.push_ref(
                body_env_ir,
                mutability,
                ir::Place { local: env_val, projection: Vec::new() },
            )?;
            lowered.push(ir::Operand::Move { local: env_ref });
        }
    }
    match &tupled.node {
        mir::Operand::Move(p) => {
            check_tuple_temp(body, destination, *p)
                .map_err(|reason| format!("closure `{path}` argument tuple: {reason}"))?;
            for (index, elem) in elems.iter().enumerate() {
                let field = tcx.mk_place_field(*p, FieldIdx::from_usize(index), elem);
                let value = ir::Operand::MovePlace { place: place(tcx, &field)? };
                let local = temps.push(super::types::ty(tcx, elem)?, value)?;
                lowered.push(ir::Operand::Move { local });
            }
        }
        mir::Operand::Constant(_) if elems.is_empty() => {
            if !matches!(
                operand(tcx, typing_env, &tupled.node)?,
                ir::Operand::Constant { ty: ir::Ty::Unit, lit: ir::ConstLit::ZeroSized }
            ) {
                return Err(format!("closure `{path}` argument constant is not `()`"));
            }
        }
        mir::Operand::Copy(_) | mir::Operand::Constant(_) => {
            return Err(format!("closure `{path}` argument tuple must be moved from a temporary"));
        }
        mir::Operand::RuntimeChecks(_) => {
            return Err(format!("closure `{path}` called with a runtime-checks operand"));
        }
    }
    Ok(Some(ClosureCall { callee, args: lowered }))
}

pub(super) fn erase<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<ty::Ty<'tcx>> {
    tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable type {t:?}"))
}

/// Check that no pointer to the argument tuple `tuple` of a closure call with
/// the destination `destination` can exist: `tuple` is an unprojected local,
/// neither an argument nor the destination, and `body` mentions it only to
/// mark its storage, to assign it as a whole, and to move it as a whole.
fn check_tuple_temp<'tcx>(
    body: &mir::Body<'tcx>,
    destination: mir::Place<'tcx>,
    tuple: mir::Place<'tcx>,
) -> Result<()> {
    use mir::visit::{MutatingUseContext, NonMutatingUseContext, PlaceContext};
    let t = tuple.local;
    if !tuple.projection.is_empty() || t.as_usize() <= body.arg_count || t == destination.local {
        return Err(format!("{tuple:?} is not a temporary"));
    }
    struct Uses {
        local: mir::Local,
        other: Option<(PlaceContext, mir::Location)>,
    }
    impl<'tcx> mir::visit::Visitor<'tcx> for Uses {
        // A projected place visits its local with a `Projection` context.
        fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, loc: mir::Location) {
            if local == self.local
                && !matches!(
                    ctx,
                    PlaceContext::NonUse(_)
                        | PlaceContext::MutatingUse(MutatingUseContext::Store)
                        | PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
                )
            {
                self.other.get_or_insert((ctx, loc));
            }
        }
    }
    let mut uses = Uses { local: t, other: None };
    mir::visit::Visitor::visit_body(&mut uses, body);
    match uses.other {
        Some((ctx, loc)) => Err(format!("{tuple:?} has another use ({ctx:?} at {loc:?})")),
        None => Ok(()),
    }
}

/// The signature under which the static closure `def`'s MIR `body` is
/// captured: `fn(env, p_1, ..., p_n) -> R` with the Rust ABI, where the
/// closure's own signature is `extern "rust-call" fn((p_1, ..., p_n)) -> R`
/// and `env` is `closure_env_ty` of its kind (`&C`, `&mut C`, or `C`). For a
/// closure in a generic function, `body` is that of `instance`.
///
/// `rustc` builds a closure body with the environment as local `_1` and one
/// local per parameter (`spread_arg` is `None`, which `body_inner` already
/// requires), and [`closure_call`] passes exactly these operands, so the
/// captured body is called as an ordinary Rust-ABI function. Each argument
/// local and the return local are checked against this signature. Closures
/// are never `unsafe` to call.
pub(super) fn closure_body_signature<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> Result<ty::FnSig<'tcx>> {
    check_closure_def(tcx, def.to_def_id())?;
    let path = super::generics::canonical_def_path(tcx, def);
    let closure_ty = match instance {
        Some(instance) => ty::Ty::new_closure(tcx, def.to_def_id(), instance.args),
        None => tcx.type_of(def).instantiate_identity().skip_norm_wip(),
    };
    let closure_ty = erase(tcx, typing_env, closure_ty)?;
    let ty::Closure(closure_def, closure_args) = *closure_ty.kind() else {
        return Err(format!("closure `{path}` has non-closure type {closure_ty:?}"));
    };
    if closure_def != def.to_def_id()
        || closure_ty.has_non_region_param()
        || closure_ty.has_non_region_infer()
        || closure_ty.references_error()
    {
        return Err(format!("closure `{path}` has unexpected type {closure_ty:?}"));
    }
    let closure_args = closure_args.as_closure();
    let Some(kind) = closure_args.kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure `{path}` has no inferred kind"));
    };
    let sig = tcx.instantiate_bound_regions_with_erased(closure_args.sig());
    if sig.abi() != ExternAbi::RustCall || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!("closure `{path}` has an unexpected signature {sig:?}"));
    }
    let [tupled] = sig.inputs() else {
        return Err(format!("closure `{path}` signature is not tupled: {sig:?}"));
    };
    let ty::Tuple(params) = *erase(tcx, typing_env, *tupled)?.kind() else {
        return Err(format!("closure `{path}` signature is not tupled: {sig:?}"));
    };
    let env_ty = tcx.closure_env_ty(closure_ty, kind, tcx.lifetimes.re_erased);
    let output = erase(tcx, typing_env, sig.output())?;
    if body.arg_count != 1 + params.len() {
        return Err(format!(
            "closure `{path}` body has {} arguments, expected {}",
            body.arg_count,
            1 + params.len()
        ));
    }
    let expected = std::iter::once(output).chain(std::iter::once(env_ty)).chain(params.iter());
    for (index, expected_ty) in expected.enumerate() {
        let local_ty = erase(tcx, typing_env, body.local_decls[mir::Local::from_usize(index)].ty)?;
        if local_ty != erase(tcx, typing_env, expected_ty)? {
            return Err(format!(
                "closure `{path}` local _{index} has type {local_ty:?}, expected {expected_ty:?}"
            ));
        }
    }
    Ok(tcx.mk_fn_sig_safe_rust_abi(std::iter::once(env_ty).chain(params.iter()), output))
}

/// If `t` is a plain closure value `C`, `&C`, or `&mut C`, return the inner
/// closure `DefId`. Any type that embeds a closure inside another wrapper
/// (tuple, struct, array, `Option`, raw pointer, nested ref) returns `None`.
pub(super) fn plain_closure_def(t: ty::Ty<'_>) -> Option<DefId> {
    match *t.kind() {
        ty::Closure(def, _) => Some(def),
        ty::Ref(_, pointee, _) => match *pointee.kind() {
            ty::Closure(def, _) => Some(def),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a value of type `t`, which mentions a closure, may cross a call of a
/// captured function. Every closure in `t` must have a body that capture knows:
/// that of a static closure of the crate, or one of a library body that
/// [`super::expand`] adds. A closure may be part of a larger type, such as the
/// iterator adapter `Map<I, F>`, only in the sequential model, whose entry and
/// return checks follow the references that it holds.
fn may_cross_call<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    (plain_closure_def(t).is_some() || current_aliasing_mode() == ir::AliasingMode::NoAliasingV2)
        && t.walk().filter_map(|arg| arg.as_type()).all(|inner| match *inner.kind() {
            ty::Closure(def, _) => {
                is_library_closure(tcx, def) || check_closure_def(tcx, def).is_ok()
            }
            _ => true,
        })
}

/// Whether a function may return a value of type `t`, which mentions a closure.
/// The bodies of its closures are captured with the function
/// ([`held_closures`]), so whoever calls one runs a body that is verified for
/// all arguments.
fn may_return_closure<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    current_aliasing_mode() == ir::AliasingMode::NoAliasingV2 && may_cross_call(tcx, t)
}

/// The bodies of the closures of the crate that a value of type `t` holds.
pub(super) fn held_closures<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<Vec<ClosureBody<'tcx>>> {
    t.walk()
        .filter_map(|arg| match *arg.as_type()?.kind() {
            ty::Closure(def, args) if def.is_local() => Some(closure_body(tcx, def, args)),
            _ => None,
        })
        .collect()
}

/// Whether a returning `TerminatorKind::Call` that passes, instantiates, or
/// returns a closure type targets a monomorphized crate-local generic function,
/// a trait impl method, or a crate-local function that returns the closure. The
/// body of each is one that capture itself extracts and audits.
fn is_admitted_closure_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    destination: &mir::Place<'tcx>,
) -> bool {
    let mir::Operand::Constant(const_op) = func else {
        return false;
    };
    if !matches!(const_op.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _)) {
        return false;
    }
    let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
        return false;
    };
    if crate::mir_shared::core_or_alloc_def_path(tcx, callee_did).is_some() {
        return false;
    }
    let result = destination.ty(local_decls, tcx).ty;
    let returns_closure = mentions_closure(result);
    if returns_closure && !may_return_closure(tcx, result) {
        return false;
    }
    let mut passed = args
        .iter()
        .map(|arg| arg.node.ty(local_decls, tcx))
        .chain(generic_args.iter().filter_map(|arg| arg.as_type()));
    if !passed.all(|t| !mentions_closure(t) || may_cross_call(tcx, t)) {
        return false;
    }
    let path = super::generics::canonical_def_path(tcx, callee_did);
    let Ok(inst) = crate::mono::resolve_concrete_instance(tcx, callee_did, generic_args, &path)
    else {
        return false;
    };
    matches!(inst.def, ty::InstanceKind::Item(resolved)
        if returns_closure || !is_uninstantiated_callable(tcx, resolved))
}

/// Refuse every use of a closure value in `body` other than the forms that
/// [`closure_ty`], [`closure_aggregate`], and [`closure_call`] lower, so a
/// closure never escapes into uncaptured or dynamic code and every call of it
/// is a lowered static call. A type that holds a closure names it, so a closure
/// stored inside another type keeps its one body.
///
/// - The type of the return local only mentions a closure if
///   [`may_return_closure`] holds. That of an argument local only does for the
///   environment `_1` of a closure's own body, or if `body` is a monomorphized
///   crate-local generic instance (`instance.is_some()`) and [`may_cross_call`]
///   holds.
/// - Only `Use`, `Ref`, `Discriminant`, a cast to a type that differs in
///   lifetimes alone (`CastKind::Subtype`), and the aggregate of a closure,
///   tuple, array, struct, or enum may read a value that holds a closure; every
///   other rvalue (casts, including `ClosureFnPointer` and unsizing to
///   `dyn Fn*`, raw-pointer aggregates, operators, and raw borrows) whose
///   operands or places mention a closure is refused.
/// - A call whose callee, operands, or destination mention a closure must be
///   either a returning `Fn*` trait call on a closure type (which
///   [`closure_call`] lowers or refuses) whose result has none, or a returning
///   call of a captured function ([`is_admitted_closure_call`]). Passing a
///   closure to external functions, diverging calls, tail calls, or indirect
///   calls stays refused.
pub(super) fn check_closure_escapes<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
    expansion: &Expansion<'_, 'tcx>,
) -> Result<()> {
    let body = &*expansion.body;
    let own_closure = (tcx.def_kind(def) == DefKind::Closure).then(|| def.to_def_id());
    for (index, decl) in body.local_decls.iter().enumerate().take(1 + body.arg_count) {
        if !mentions_closure(decl.ty) {
            continue;
        }
        if index == 0 {
            if may_return_closure(tcx, decl.ty) {
                continue;
            }
            return Err(format!("returning a closure ({:?}) is unsupported", decl.ty));
        }
        let is_own_env =
            index == 1 && own_closure.is_some_and(|own| plain_closure_def(decl.ty) == Some(own));
        let admitted = is_own_env || instance.is_some() && may_cross_call(tcx, decl.ty);
        if !admitted {
            return Err(format!("passing a closure ({:?}) as an argument is unsupported", decl.ty));
        }
    }
    let local_decls = &body.local_decls;
    let place_mentions = |p: &mir::Place<'tcx>| mentions_closure(p.ty(local_decls, tcx).ty);
    let operand_mentions = |op: &mir::Operand<'tcx>| mentions_closure(op.ty(local_decls, tcx));
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        for (index, stmt) in block.statements.iter().enumerate() {
            let at = |error| Err(expansion.at(bb, &format!("statement {index}"), error));
            match &stmt.kind {
                mir::StatementKind::Assign(assign) => {
                    let escapes = match &assign.1 {
                        mir::Rvalue::Use(..)
                        | mir::Rvalue::Ref(..)
                        | mir::Rvalue::Discriminant(_)
                        | mir::Rvalue::Cast(mir::CastKind::Subtype, ..) => false,
                        mir::Rvalue::Aggregate(kind, ops) => match &**kind {
                            mir::AggregateKind::Closure(..)
                            | mir::AggregateKind::Tuple
                            | mir::AggregateKind::Array(_)
                            | mir::AggregateKind::Adt(..) => false,
                            _ => ops.iter().any(operand_mentions),
                        },
                        mir::Rvalue::Repeat(op, _)
                        | mir::Rvalue::Cast(_, op, _)
                        | mir::Rvalue::UnaryOp(_, op)
                        | mir::Rvalue::WrapUnsafeBinder(op, _) => operand_mentions(op),
                        mir::Rvalue::BinaryOp(_, pair) => {
                            operand_mentions(&pair.0) || operand_mentions(&pair.1)
                        }
                        mir::Rvalue::RawPtr(_, p)
                        | mir::Rvalue::CopyForDeref(p)
                        | mir::Rvalue::Reborrow(_, _, p) => place_mentions(p),
                        mir::Rvalue::ThreadLocalRef(_) => false,
                    };
                    if escapes {
                        return at(format!("closure value escapes through {:?}", assign.1));
                    }
                }
                mir::StatementKind::Intrinsic(intrinsic) => {
                    let escapes = match &**intrinsic {
                        mir::NonDivergingIntrinsic::Assume(cond) => operand_mentions(cond),
                        mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                            operand_mentions(&cno.src)
                                || operand_mentions(&cno.dst)
                                || operand_mentions(&cno.count)
                        }
                    };
                    if escapes {
                        return at(format!("closure value escapes through {intrinsic:?}"));
                    }
                }
                _ => {}
            }
        }
        let Some(term) = &block.terminator else {
            continue;
        };
        let escapes = |func_ty: ty::Ty<'tcx>| {
            // A library body may pass a closure to a method of an iterator that
            // the caller made. If its type is unsupported, the caller can do
            // something about that, but not about the closure.
            let unsupported = match *func_ty.kind() {
                ty::FnDef(method, args)
                    if expansion.origin(bb).is_some() && tcx.trait_of_assoc(method).is_some() =>
                {
                    ty_in(tcx, args.type_at(0), &mut Vec::new()).err()
                }
                _ => None,
            };
            let error = unsupported
                .unwrap_or_else(|| format!("closure value escapes into a call of {func_ty:?}"));
            Err(expansion.at_terminator(bb, error))
        };
        match &term.kind {
            mir::TerminatorKind::Call { func, args, destination, target, .. } => {
                let func_ty = func.ty(local_decls, tcx);
                let dest_mentions = place_mentions(destination);
                if target.is_some()
                    && !dest_mentions
                    && let ty::FnDef(callee_did, generic_args) = *func_ty.kind()
                    && fn_trait_call_on_closure(tcx, callee_did, generic_args).is_some()
                {
                    continue;
                }
                if target.is_some()
                    && is_admitted_closure_call(tcx, local_decls, func, args, destination)
                {
                    continue;
                }
                // The contract of a keyed sort replaces the closure by the
                // field that it reads. The lowering reports any other key.
                if target.is_some()
                    && !dest_mentions
                    && let ty::FnDef(callee_did, generic_args) = *func_ty.kind()
                    && !matches!(
                        super::calls::sort_key_path(tcx, callee_did, generic_args),
                        Ok(None)
                    )
                {
                    continue;
                }
                if target.is_some()
                    && !dest_mentions
                    && super::calls::is_admitted_cell_map_split_closure_call(
                        tcx,
                        local_decls,
                        func,
                        args,
                    )
                {
                    continue;
                }
                if dest_mentions
                    || mentions_closure(func_ty)
                    || args.iter().any(|arg| operand_mentions(&arg.node))
                {
                    return escapes(func_ty);
                }
            }
            mir::TerminatorKind::TailCall { func, args, .. } => {
                let func_ty = func.ty(local_decls, tcx);
                if mentions_closure(func_ty) || args.iter().any(|arg| operand_mentions(&arg.node)) {
                    return escapes(func_ty);
                }
            }
            _ => continue,
        }
    }
    Ok(())
}
