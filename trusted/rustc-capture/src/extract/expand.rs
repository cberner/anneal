// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library calls that run as the callee's own MIR.
//!
//! A call of a `core` or `alloc` function normally lowers to a closed
//! [`ir::CoreCallOp`], whose meaning `Trusted.MirSemantics` states. Many safe
//! library functions need no such contract, because their bodies only branch,
//! move values, and call other functions. For the functions that
//! [`expandable`] lists, capture replaces the call by the body that `rustc`
//! generates code from (`tcx.instance_mir`), monomorphized for the call. This
//! happens before any check or lowering of the calling body, so every construct
//! of the library body meets the same checks as the crate's own MIR. A call in
//! it lowers to a contract, runs a captured crate-local body, or is replaced in
//! turn; anything else is refused.
//!
//! Some functions run another body, which does the same:
//!
//! - `fold` and `for_each` run the loop that `Iterator` provides, for the
//!   iterators whose own methods amount to it ([`runs_provided_loop`]).
//! - Searches such as `any` and `position` ([`search`]) run a loop over `next`
//!   that capture builds.
//!
//! A contract takes precedence over all of these ([`has_contract`]).
//!
//! # Undefined behavior
//!
//! Capture takes the crate's own MIR before any pass that may use its undefined
//! behavior (`-Zmir-preserve-ub`). Of a library function, the sysroot has only
//! the MIR that the optimization passes have left. A pass could have removed
//! undefined behavior, or a test that an operation needs. A check of each body
//! and an argument about each pass rule this out.
//!
//! *Undefined behavior that a pass removed.* The model would accept a program
//! that Miri refuses, because Miri runs the library before the passes. But code
//! without `unsafe` has no undefined behavior if its arguments are valid, and
//! the model tests the arguments where the crate makes them. So [`unsafe_part`]
//! refuses a body if a function that is unsafe to call has become a part of it,
//! even if no statement of that function is left. A test reads the source of
//! every function that can still run
//! (`tests::no_other_library_function_has_unsafe_code`). `mem::replace` has
//! `unsafe` code, which reads and writes through a `&mut`, and `mem::swap`
//! calls an intrinsic without a contract, which is refused.
//! `Iterator::advance_by` and `default_extend` only have functions inside them
//! that are `unsafe`, or that call one. The closures, impls, and drops of the
//! crate are calls in a library body, because the passes ran before there was a
//! crate. What a pass removed is not in the compiled program either: `rustc`
//! generates code from the same body and has no other one ([`library_body`]).
//!
//! *A test that a pass removed.* This is the argument for each pass of
//! `run_optimization_passes`:
//!
//! - `UnreachableEnumBranching`, `UnreachablePropagation`, and
//!   `SimplifyConstCondition` remove branches that no valid value takes. They
//!   leave an `unreachable`, or "record reachable and unreachable targets as
//!   `Assume` statements in MIR". `InstSimplify` marks a call that cannot
//!   unwind with `UnwindAction::Unreachable`. The model tests all three.
//! - `ReferencePropagation`, `ScalarReplacementOfAggregates`, `GVN`,
//!   `JumpThreading`, and `EarlyOtherwiseBranch` replace a place, a value, or
//!   the result of a test by one that must be equal. The body may then name a
//!   field of an enum without the test that the source makes. MIR allows this,
//!   but the model does not, so [`variants::check`] refuses such a body.
//! - `DeadStoreElimination` turns the copy of an argument into a move, which
//!   the callee uses in place. The model refuses this for a local in memory.
//! - `LowerSliceLenCalls`, `RemoveZsts`, `RemoveUnneededDrops`,
//!   `SsaRangePropagation`, `MatchBranchSimplification`, `SingleUseConsts`,
//!   `SimplifyComparisonIntegral`, `CopyProp`, and `DestinationPropagation`
//!   write operations that need no test, such as constants, comparisons, and
//!   conversions of integers, or drop what has no effect. `SimplifyCfg`,
//!   `SimplifyLocals`, `RemoveNoopLandingPads`, and `CriticalCallEdges` only
//!   tidy up.
//! - `Inline` and `ForceInline` put in the body of a function, with the
//!   operations that its source has.
//! - The others do not run in an optimized build. `CheckAlignment`,
//!   `CheckNull`, and `CheckEnums` need `-Zub-checks`, `EnumSizeOpt` needs
//!   `-Zunsound-mir-opts`, and `DataflowConstProp` and
//!   `MultipleReturnTerminators` need a higher level. `RemoveStorageMarkers` is
//!   for other builds. `StripDebugInfo`, `ReorderBasicBlocks`, and
//!   `ReorderLocals` would change no operation.
//!
//! Every operation that such a body can have can also be in the crate's own
//! MIR, in an `unsafe` block. So it has a rule in the model that tests what it
//! needs, or no lowering. A test that the library makes only under
//! `-Zub-checks` is off, as in the compiled program. It is no part of how the
//! library was built, but an operand of the body (`RuntimeChecks`) with the
//! value that the crate's own flags give it, and capture requires flags that
//! turn it off.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L672-L770
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/unreachable_prop.rs#L92-L93
//!
//! # The checks of a call
//!
//! The model tests some properties of the arguments of a call. A replaced call
//! has no such step:
//!
//! - A call that passes a place in memory is unsupported. Capture replaces a
//!   call only if no pointer to a place that it passes can exist
//!   ([`in_place::check`]).
//! - The memory that a `&mut` argument leads to must be disjoint from that of
//!   the other arguments (`spansPairwiseDisjoint`). Capture assumes this of the
//!   library call. A contract gets its arguments without the test as well, and
//!   the reason is the same: a function can make two such references only with
//!   `unsafe` code, from a raw pointer or by a `transmute`, and the default
//!   model has no rule for either. A call in the library body of a closure or
//!   of a function of the crate stays a call, with the test.
//! - The Tree Borrows and concurrent models also protect the memory of the
//!   references during the call. They keep every call.
//!
//! The replacement is the one that `rustc`'s MIR inliner makes. It gives every
//! local and block of the callee a new index in the caller, and "If there are
//! any locals without storage markers, give them storage only for the duration
//! of the call." It differs in always passing the arguments and the result
//! through fresh locals, as a call does, and in leaving out the blocks of the
//! callee that never run ([`splice`]).
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/inline.rs#L867-L1051

use std::{borrow::Cow, collections::BTreeMap};

use rustc_abi::{ExternAbi, FieldIdx};
use rustc_hir::def::DefKind;
use rustc_index::IndexVec;
use rustc_middle::{
    mir::{
        self, MirPhase, RuntimePhase, UnwindAction,
        visit::{MutVisitor, PlaceContext, Visitor},
    },
    ty::{self, EarlyBinder, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::{Span, def_id::DefId, respan};

use super::{
    Result,
    calls::{
        core_call_op, core_def_path, core_or_alloc_def_path, direct_core_call_callee,
        slice_iter_local,
    },
    closures::is_library_closure,
    codegen_attrs_for_def, drops,
    rvalues::eval_mir_const,
    types::{current_aliasing_mode, ty},
};
use crate::ir;

mod build;
mod in_place;
mod loops;
mod search;
#[cfg(test)]
mod tests;
mod variants;

use loops::Pass;
use search::Search;

/// A body with this many blocks takes no more library bodies. Library bodies
/// nest, and each one adds blocks, so this also ends the replacement for a
/// function that calls itself.
const MAX_BLOCKS: usize = 4096;

/// One replaced call.
struct Site {
    /// The path of the library function.
    path: String,
    /// The block of the crate's own body that the call came from.
    own_block: mir::BasicBlock,
    /// The replaced call whose body contains this call, if any.
    parent: Option<usize>,
}

/// A body with its expandable library calls replaced. The blocks and locals of
/// the original body keep their indices, and all others are appended.
pub(super) struct Expansion<'a, 'tcx> {
    pub(super) body: Cow<'a, mir::Body<'tcx>>,
    own_blocks: usize,
    own_locals: usize,
    sites: Vec<Site>,
    /// The site that added block `own_blocks + i`.
    block_sites: Vec<usize>,
    /// The site that added local `own_locals + i`. A call in the crate's own
    /// body can also add locals without being replaced
    /// ([`function_item_call`]).
    local_sites: Vec<Option<usize>>,
    /// Why the body of the library function that a block calls could not
    /// replace the call.
    kept: BTreeMap<mir::BasicBlock, String>,
}

impl Expansion<'_, '_> {
    fn site(&self, bb: mir::BasicBlock) -> Option<usize> {
        bb.as_usize().checked_sub(self.own_blocks).map(|i| self.block_sites[i])
    }

    /// The library functions whose bodies block `bb` came from, outermost
    /// first, and the block of the original body that called the first one.
    pub(super) fn origin(&self, bb: mir::BasicBlock) -> Option<(mir::BasicBlock, String)> {
        self.call_path(self.site(bb))
    }

    /// As [`Self::origin`], for the local `local`.
    pub(super) fn local_origin(&self, local: mir::Local) -> Option<(mir::BasicBlock, String)> {
        self.call_path(self.local_sites[local.as_usize().checked_sub(self.own_locals)?])
    }

    fn call_path(&self, mut site: Option<usize>) -> Option<(mir::BasicBlock, String)> {
        let own_block = self.sites[site?].own_block;
        let mut path = String::new();
        while let Some(i) = site {
            let callee = &self.sites[i].path;
            path = if path.is_empty() { callee.clone() } else { format!("{callee} -> {path}") };
            site = self.sites[i].parent;
        }
        Some((own_block, path))
    }

    /// Prefix `error` with the place it is about. An error in a library body
    /// names that body, because the block numbers of the expanded body mean
    /// nothing to the reader.
    pub(super) fn at(&self, bb: mir::BasicBlock, what: &str, error: String) -> String {
        match self.origin(bb) {
            Some(origin) => Self::in_library(origin, error),
            None => format!("{bb:?} {what}: {error}"),
        }
    }

    /// As [`Self::at`], for an error about the terminator of `bb`. If that
    /// calls a library function whose body could not replace the call, this
    /// adds the reason.
    pub(super) fn at_terminator(&self, bb: mir::BasicBlock, error: String) -> String {
        self.at(bb, "terminator", self.with_reason(bb, error))
    }

    /// `error` with the reason that [`Self::at_terminator`] adds.
    pub(super) fn with_reason(&self, bb: mir::BasicBlock, error: String) -> String {
        match self.kept.get(&bb) {
            Some(reason) => format!("{error}; its body could not replace the call: {reason}"),
            None => error,
        }
    }

    /// As [`Self::at`], for an error about the type of `local`.
    pub(super) fn at_local(&self, local: mir::Local, error: String) -> String {
        match self.local_origin(local) {
            Some(origin) => Self::in_library(origin, error),
            None => error,
        }
    }

    fn in_library((own, path): (mir::BasicBlock, String), error: String) -> String {
        format!("{own:?} terminator: in library function `{path}`: {error}")
    }
}

/// Whether a call of the sysroot function `def`, whose path is `path`, runs its
/// body instead of a contract. The body must be safe to call and must not look
/// inside a type that the model represents by other fields, such as a slice
/// iterator (`super::calls::slice_iter_local`).
///
/// - The inherent methods of `Option` and `Result`.
/// - The conversions `impl<T, U: From<T>> Into<U> for T`,
///   `impl<T> From<T> for T`, and `impl From<bool> for $Int`.
/// - The provided methods of `Iterator`, which reach the iterator only through
///   its other methods, and the closures and the `ControlFlow` methods with
///   which they are written.
/// - The impls of `Fn`, `FnMut`, and `FnOnce` for `&F` and `&mut F`, which call
///   `F`.
fn expandable(tcx: TyCtxt<'_>, def: DefId, path: &str) -> bool {
    if matches!(path, "<T as core::convert::Into<U>>::into" | "<T as core::convert::From<T>>::from")
        || is_library_closure(tcx, def)
        || matches!(
            library_module(tcx, def).as_deref(),
            Some("core::ops::control_flow" | "core::ops::function::impls")
        )
    {
        return true;
    }
    if tcx.trait_of_assoc(def).is_some() {
        return is_iterator_method(tcx, def);
    }
    let Some(imp) = tcx.impl_of_assoc(def) else { return false };
    let self_ty = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
    match tcx.impl_opt_trait_ref(imp) {
        None => matches!(*self_ty.kind(), ty::Adt(adt, _) if matches!(
            core_def_path(tcx, adt.did()).as_deref(),
            Some("core::option::Option" | "core::result::Result")
        )),
        Some(of) => {
            let of = of.instantiate_identity().skip_norm_wip();
            self_ty.is_integral()
                && tcx.is_lang_item(of.def_id, rustc_hir::LangItem::From)
                && of.args.types().nth(1).is_some_and(|t| t.is_bool())
        }
    }
}

/// Whether `method` is a method of the trait `Iterator` itself.
fn is_iterator_method(tcx: TyCtxt<'_>, method: DefId) -> bool {
    tcx.trait_of_assoc(method).and_then(|of| core_def_path(tcx, of)).as_deref()
        == Some("core::iter::traits::iterator::Iterator")
}

/// The path of the module that defines `def`.
fn library_module(tcx: TyCtxt<'_>, mut def: DefId) -> Option<String> {
    while tcx.def_kind(def) != DefKind::Mod {
        def = tcx.opt_parent(def)?;
    }
    core_or_alloc_def_path(tcx, def)
}

/// Whether `t` is `core::slice::Iter` or `core::slice::IterMut`.
fn is_slice_iter<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(iter, _) if matches!(
        core_def_path(tcx, iter.did()).as_deref(),
        Some("core::slice::iter::Iter" | "core::slice::iter::IterMut")
    ))
}

/// Whether the method `method` of `Iterator` runs the body that the trait
/// provides even if the iterator type `t` overrides it, because the two do the
/// same ([`Pass::is_loop`]).
fn runs_provided_loop<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    method: DefId,
    t: ty::Ty<'tcx>,
) -> bool {
    matches!(tcx.item_name(method).as_str(), "fold" | "for_each")
        && Pass::FOLD.is_loop(tcx, typing_env, t)
}

/// Whether the call lowers to a [`ir::CoreCallOp`] with operand and result
/// types that the model admits for it. Some contracts cover only part of the
/// types their function can be called with: `Option::is_none` has one for an
/// integer payload and none for a `Vec`.
///
/// `calls::terminator` lowers some library calls in other ways. In the default
/// profile, [`expandable`] lists none of these functions.
fn has_contract<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    signature: impl Iterator<Item = ty::Ty<'tcx>>,
) -> bool {
    let Ok(op) = core_call_op(tcx, typing_env, def, generic_args) else { return false };
    let local_ty = |t| Ok(slice_iter_local(tcx, t)?.map_or_else(|| ty(tcx, t), Ok)?);
    let Ok(tys) = signature.map(local_ty).collect::<Result<Vec<_>>>() else { return false };
    admits(op, &tys, |local| ir::Operand::Move { local })
}

/// Whether the model admits the operation on locals of exactly these types, the
/// result first. No contract of a function that [`expandable`] lists asks how
/// `operand` reads the locals.
fn admits(op: ir::CoreCallOp, tys: &[ir::Ty], operand: fn(u32) -> ir::Operand) -> bool {
    let args = (1..tys.len() as u32).map(operand).collect();
    let call = ir::Terminator::CoreCall {
        op,
        args,
        dst: ir::Place { local: 0, projection: Vec::new() },
        target: Some(1),
        unwind: ir::UnwindAction::Unreachable,
    };
    let block = |terminator| ir::Block { statements: Vec::new(), terminator, cleanup: false };
    let blocks = [block(call), block(ir::Terminator::Ret)];
    ir::Body::operation_errors(tys.len() - 1, tys, &blocks, current_aliasing_mode()).is_empty()
}

/// The function item that `func` names, if its generic arguments are concrete.
/// A call in a generic body whose arguments still mention its parameters has no
/// single callee, and the compiler cannot resolve one.
fn concrete_callee<'tcx>(func: &mir::Operand<'tcx>) -> Option<(DefId, ty::GenericArgsRef<'tcx>)> {
    let ty::FnDef(def, generic_args) = *func.constant()?.const_.ty().kind() else { return None };
    (!generic_args.has_non_region_param() && !generic_args.has_non_region_infer())
        .then_some((def, generic_args))
}

/// A library function whose body replaces a call.
struct Library<'tcx> {
    callee: ty::Instance<'tcx>,
    /// The function, or the closure that an adapter calls.
    def: DefId,
    path: String,
    /// The loop to run instead of the body of `def`.
    search: Option<Search>,
}

/// The library function that the call ending block `bb` runs, if capture
/// expands it. `None` leaves the call to the ordinary lowering, which refuses
/// it when no contract applies.
fn expandable_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    bb: mir::BasicBlock,
) -> Option<Library<'tcx>> {
    let block = &body.basic_blocks[bb];
    let mir::TerminatorKind::Call { func, args, destination, target: Some(_), .. } =
        &block.terminator.as_ref()?.kind
    else {
        return None;
    };
    if block.is_cleanup {
        return None;
    }
    let (def, generic_args) = concrete_callee(func)?;
    core_or_alloc_def_path(tcx, def)?;
    let mut callee = ty::Instance::try_resolve(tcx, typing_env, def, generic_args).ok()??;
    let mut resolved = match callee.def {
        ty::InstanceKind::Item(resolved) => resolved,
        // "`<[FnMut/Fn closure] as FnOnce>::call_once`. The `DefId` is the ID
        // of the `call_once` method in `FnOnce`." The adapter borrows the
        // closure and calls its body.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L119-L125
        ty::InstanceKind::ClosureOnceShim { .. } => match *generic_args.type_at(0).kind() {
            ty::Closure(closure, _) => closure,
            _ => return None,
        },
        _ => return None,
    };
    // `None` for an impl or a closure in the captured crate, which is a
    // captured body.
    let mut path = core_or_alloc_def_path(tcx, resolved)?;
    let mut search = None;
    if is_iterator_method(tcx, def) {
        let t = generic_args.type_at(0);
        search = Search::of(tcx, typing_env, def, t);
        if search.is_some() || runs_provided_loop(tcx, typing_env, def, t) {
            callee = ty::Instance::new_raw(def, generic_args);
            resolved = def;
            path = core_or_alloc_def_path(tcx, def)?;
        }
    }
    if !expandable(tcx, resolved, &path) {
        return None;
    }
    let result = destination.ty(body, tcx).ty;
    let signature = std::iter::once(result).chain(args.iter().map(|arg| arg.node.ty(body, tcx)));
    (!has_contract(tcx, typing_env, def, generic_args, signature)).then_some(Library {
        callee,
        def: resolved,
        path,
        search,
    })
}

/// Whether `body` is what the last MIR pass returns for an ordinary function.
fn is_optimized_function(body: &mir::Body<'_>) -> bool {
    body.phase == MirPhase::Runtime(RuntimePhase::Optimized)
        && body.injection_phase.is_none()
        && body.tainted_by_errors.is_none()
        && body.coroutine.is_none()
}

/// Whether `def` is unsafe to call. A closure never is.
fn is_unsafe_fn(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !tcx.is_closure_like(def) && tcx.fn_sig(def).skip_binder().safety().is_unsafe()
}

/// The functions whose bodies the inliner has put into `body`. Each one has a
/// scope that names it, and no pass removes a scope:
///
/// > // Mark the outermost callee scope as an inlined one.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/inline.rs#L1257-L1276
fn parts(body: &mir::Body<'_>) -> impl Iterator<Item = DefId> {
    body.source_scopes.iter().filter_map(|scope| Some(scope.inlined?.0.def_id()))
}

/// A part of `body` that is unsafe to call. A caller has to establish what such
/// a function needs, and a pass may have removed what the function does without
/// it.
///
/// `fmt::Arguments::new` is no such part. It makes the message of an `assert!`,
/// which `Iterator::collect` has under "`if cfg!(debug_assertions)`" only.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/iterator.rs#L2081-L2088
// RUSTC-WORKAROUND(#176): the sysroot has library MIR only after the
// optimization passes.
fn unsafe_part(tcx: TyCtxt<'_>, body: &mir::Body<'_>) -> Option<DefId> {
    let message =
        |def| core_def_path(tcx, def).is_some_and(|p| p == "core::fmt::Arguments::<'a>::new");
    parts(body).find(|&def| is_unsafe_fn(tcx, def) && !message(def))
}

/// The body to run for `library`, monomorphized and with panics reported as
/// [`plain_panics`] describes: the one that `rustc` generates code from, that
/// of the trait ([`runs_provided_loop`]), or one that capture builds
/// ([`Search`]).
fn library_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    library: &Library<'tcx>,
) -> Result<mir::Body<'tcx>> {
    let &Library { callee, def, .. } = library;
    if let Some(search) = library.search {
        return search.body(tcx, typing_env, def, callee.args);
    }
    // As for a captured function, an intrinsic need not run its body, and a
    // codegen attribute may make the call run other code. The caller location
    // of a `#[track_caller]` function is only read by the
    // `caller_location` intrinsic, which has no contract.
    if tcx.intrinsic(def).is_some() || !tcx.is_mir_available(def) {
        return Err("it has no MIR body".into());
    }
    codegen_attrs_for_def(tcx, def, true)?;
    if is_unsafe_fn(tcx, def) {
        return Err("it is unsafe to call".into());
    }
    // "Returns the possibly-auto-generated MIR of a [`ty::InstanceKind`]."
    // Code generation reads the same query, so this is the body that runs. It
    // is in 'The "runtime MIR" dialect, used for CTFE, optimizations, and
    // codegen', like the crate's own body. The dialect lists no difference in
    // meaning between the phase of that body, `PostCleanup`, and `Optimized`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1752-L1770
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L65-L142
    let body = tcx.instance_mir(callee.def);
    if !is_optimized_function(body) {
        return Err("its MIR is not an ordinary optimized body".into());
    }
    if let Some(part) = unsafe_part(tcx, body) {
        let path = core_or_alloc_def_path(tcx, part).unwrap_or_else(|| tcx.def_path_str(part));
        return Err(format!("its MIR holds the body of the unsafe `{path}`"));
    }
    let mut body = callee
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            typing_env,
            EarlyBinder::bind(body.clone()),
        )
        .map_err(|_| "its MIR cannot be monomorphized".to_owned())?;
    if body.has_non_region_param() || body.has_non_region_infer() || body.references_error() {
        return Err("its MIR is still generic or erroneous".into());
    }
    let mut promoted = OverriddenPromoted { tcx, typing_env, callee, found: false };
    promoted.visit_body(&body);
    if promoted.found {
        return Err("it uses a promoted constant of an overridden method".into());
    }
    plain_panics(tcx, &mut body);
    fieldless_aggregates(tcx, typing_env, &mut body);
    Ok(body)
}

/// Finds a constant that the compiler would evaluate in another body than
/// `callee`: a promoted constant of the method that a trait provides, for a
/// type that overrides the method ([`runs_provided_loop`]). The compiler looks
/// it up in the body that the method resolves to.
struct OverriddenPromoted<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    callee: ty::Instance<'tcx>,
    found: bool,
}

impl<'tcx> Visitor<'tcx> for OverriddenPromoted<'tcx> {
    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, _: mir::Location) {
        if let mir::Const::Unevaluated(uv, _) = constant.const_
            && uv.promoted.is_some()
            && uv.def == self.callee.def_id()
        {
            let resolved = ty::Instance::try_resolve(self.tcx, self.typing_env, uv.def, uv.args);
            self.found |= resolved != Ok(Some(self.callee));
        }
    }
}

/// Write each constant that is a variant without fields, of an enum with
/// payloads, as the aggregate that makes it. `rustc` evaluates `None` to a
/// constant when it optimizes a library body, while the crate's own MIR builds
/// the value.
///
/// The compiler "Tries to destructure an `mir::Const` ADT or array into its
/// variant index and its field values", reading the variant with its
/// interpreter. "This should only be used for pretty printing", because it does
/// not insist on reading the fields. A constant with fields stays as it is.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/hooks/mod.rs#L53-L56
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/const_eval/mod.rs#L30-L65
fn fieldless_aggregates<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mut mir::Body<'tcx>,
) {
    for block in body.basic_blocks_mut() {
        for stmt in &mut block.statements {
            let mir::StatementKind::Assign(assign) = &mut stmt.kind else { continue };
            let mir::Rvalue::Use(mir::Operand::Constant(constant), _) = &assign.1 else { continue };
            let t = constant.const_.ty();
            let ty::Adt(adt, args) = *t.kind() else { continue };
            if adt.is_enum()
                && !adt.is_payloadfree()
                && let Ok(value) = eval_mir_const(tcx, typing_env, constant.const_, constant.span)
                && let Some(parts) = tcx.try_destructure_mir_constant_for_user_output(value, t)
                && let (Some(variant), []) = (parts.variant, parts.fields)
            {
                let kind = mir::AggregateKind::Adt(adt.did(), variant, args, None, None);
                assign.1 = mir::Rvalue::Aggregate(Box::new(kind), IndexVec::new());
            }
        }
    }
}

/// Report the panics of `Option` and `Result` methods as calls of
/// `core::panicking::panic`, which has a contract.
///
/// `unwrap` and `expect` panic through three private functions:
///
/// > const fn unwrap_failed() -> ! {
/// >     panic("called `Option::unwrap()` on a `None` value")
/// > }
/// > ...
/// > const fn expect_failed(msg: &str) -> ! {
/// >     panic_display(&msg)
/// > }
///
/// > fn unwrap_failed(msg: &str, error: &dyn fmt::Debug) -> ! {
/// >     panic!("{msg}: {error:?}");
/// > }
///
/// The model gives a panic no message, so each is the panic `panic(msg)` as
/// long as formatting the message has no effect of its own. Displaying a
/// string has none. Formatting the error has none when [`debug_is_plain`]
/// holds. The call for any other error stays as it is, and has no lowering.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L2247-L2262
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L1866-L1873
fn plain_panics<'tcx>(tcx: TyCtxt<'tcx>, body: &mut mir::Body<'tcx>) {
    let Some(panic_fn) = tcx.lang_items().panic_fn() else { return };
    for bb in body.basic_blocks.indices() {
        let block = &body.basic_blocks[bb];
        let Some(term) = &block.terminator else { continue };
        let mir::TerminatorKind::Call { func, args, target: None, fn_span, .. } = &term.kind else {
            continue;
        };
        let span = *fn_span;
        let Some((_, _, path)) = direct_core_call_callee(tcx, func) else { continue };
        let message = match (path.as_str(), &**args) {
            ("core::option::unwrap_failed", []) => {
                str_constant(tcx, "called `Option::unwrap()` on a `None` value", span)
            }
            ("core::option::expect_failed", [message]) => message.node.clone(),
            ("core::result::unwrap_failed", [message, error]) => {
                let message = message.node.clone();
                let Some((index, erased)) = plain_error(tcx, body, bb, &error.node) else {
                    continue;
                };
                // The erased reference to the error is now unused.
                body.local_decls[erased].ty = tcx.types.unit;
                body.basic_blocks_mut()[bb].statements[index].make_nop(true);
                message
            }
            _ => continue,
        };
        if let Some(mir::Terminator {
            kind: mir::TerminatorKind::Call { func, args, .. }, ..
        }) = &mut body.basic_blocks_mut()[bb].terminator
        {
            *func = mir::Operand::function_handle(tcx, panic_fn, [], span);
            *args = Box::new([respan(span, message)]);
        }
    }
}

fn str_constant<'tcx>(tcx: TyCtxt<'tcx>, text: &str, span: Span) -> mir::Operand<'tcx> {
    let alloc_id = tcx.allocate_bytes_dedup(text.as_bytes(), mir::interpret::CTFE_ALLOC_SALT);
    let value = mir::ConstValue::Slice { alloc_id, meta: text.len() as u64 };
    let str_ref = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.str_);
    let const_ = mir::Const::Val(value, str_ref);
    mir::Operand::Constant(Box::new(mir::ConstOperand { span, user_ty: None, const_ }))
}

/// If `error` is a `&dyn Debug` that block `bb` makes for its call alone, from
/// a reference to a type for which [`debug_is_plain`] holds, the index of the
/// statement that makes it and the local that holds it.
fn plain_error<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    bb: mir::BasicBlock,
    error: &mir::Operand<'tcx>,
) -> Option<(usize, mir::Local)> {
    let erased = error.place()?.as_local()?;
    let statements = body.basic_blocks[bb].statements.iter().enumerate();
    let (index, source) = statements.rev().find_map(|(index, stmt)| {
        let mir::StatementKind::Assign(assign) = &stmt.kind else { return None };
        let unsize = ty::adjustment::PointerCoercion::Unsize;
        match &assign.1 {
            mir::Rvalue::Cast(mir::CastKind::PointerCoercion(coercion, _), source, _)
                if assign.0.as_local() == Some(erased) && *coercion == unsize =>
            {
                Some((index, source.ty(body, tcx)))
            }
            _ => None,
        }
    })?;
    let made_at = mir::Location { block: bb, statement_index: index };
    if is_used_elsewhere(body, erased, [made_at, body.terminator_loc(bb)]) {
        return None;
    }
    let ty::Ref(_, error_ty, ty::Mutability::Not) = *source.kind() else { return None };
    debug_is_plain(tcx, error_ty).then_some((index, erased))
}

/// Whether `body` uses `local` anywhere but at `known`.
fn is_used_elsewhere(body: &mir::Body<'_>, local: mir::Local, known: [mir::Location; 2]) -> bool {
    struct Uses {
        local: mir::Local,
        known: [mir::Location; 2],
        found: bool,
    }
    impl Visitor<'_> for Uses {
        fn visit_local(&mut self, local: mir::Local, cx: PlaceContext, at: mir::Location) {
            self.found |= local == self.local && cx.is_use() && !self.known.contains(&at);
        }
    }
    let mut uses = Uses { local, known, found: false };
    uses.visit_body(body);
    uses.found
}

/// Whether formatting a value of type `t` with `Debug` runs only `core` code
/// that reads the value and writes to the formatter: the primitive scalars and
/// the `core` error types that derive `Debug` over them.
fn debug_is_plain(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Never => true,
        ty::Tuple(fields) => fields.is_empty(),
        ty::Adt(adt, _) => matches!(
            core_def_path(tcx, adt.did()).as_deref(),
            Some(
                "core::convert::Infallible"
                    | "core::num::error::TryFromIntError"
                    | "core::array::TryFromSliceError"
            )
        ),
        _ => false,
    }
}

/// Call a function item directly instead of through `FnOnce`, `FnMut` or `Fn`,
/// as in `opt.map(u64::from)`. Such a call resolves to the compiler's shim for
/// "`<fn() as FnTrait>::call_*` (generated `FnTrait` implementation for `fn()`
/// pointers)". Its body takes the function out of the receiver, moves each
/// field out of the argument tuple, and calls the function: "`FnPtr` call has
/// no receiver. Args are untupled below." A function item has no contents, so
/// nothing is read from the receiver. A call through a function pointer stays
/// as it is, since the pointer decides which function runs.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L104-L107
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/shim.rs#L914-L950
fn function_item_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    bb: mir::BasicBlock,
) -> Option<FunctionItemCall<'tcx>> {
    let term = &body.basic_blocks[bb].terminator.as_ref()?.kind;
    let mir::TerminatorKind::Call { func, args, target: Some(_), fn_span, .. } = term else {
        return None;
    };
    let (method, generic_args) = concrete_callee(func)?;
    tcx.fn_trait_kind_from_def_id(tcx.trait_of_assoc(method)?)?;
    let self_ty = generic_args.types().next()?;
    let ty::FnDef(item, item_args) = *self_ty.kind() else { return None };
    let shim = ty::Instance::try_resolve(tcx, typing_env, method, generic_args).ok()??;
    if !matches!(shim.def, ty::InstanceKind::FnPtrShim(m, t) if m == method && t == self_ty) {
        return None;
    }
    let [_, tuple] = &**args else { return None };
    let args = tuple_fields(tcx, body, &tuple.node).ok()?;
    Some(FunctionItemCall {
        func: mir::Operand::function_handle(tcx, item, item_args, *fn_span),
        args,
    })
}

/// The fields of the argument tuple of a call through `Fn`, `FnMut` or
/// `FnOnce`, as the arguments of the function that it calls.
///
/// "The caller provides the arguments wrapped up in a tuple", while "the
/// closure body expects the arguments (here, `a`, `b`, and `c`) as distinct
/// arguments. (This is the "rust-call" ABI hack.)" Each field is moved out of
/// the tuple if the call moves the tuple, and copied if it copies it.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/inline.rs#L1063-L1085
fn tuple_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    tuple: &mir::Operand<'tcx>,
) -> Result<Vec<mir::Operand<'tcx>>> {
    let ty::Tuple(elems) = *tuple.ty(body, tcx).kind() else {
        return Err("its arguments are not a tuple".into());
    };
    let fields = |place| {
        let field = move |(i, t)| tcx.mk_place_field(place, FieldIdx::from_usize(i), t);
        elems.iter().enumerate().map(field)
    };
    match *tuple {
        mir::Operand::Move(place) => Ok(fields(place).map(mir::Operand::Move).collect()),
        mir::Operand::Copy(place) => Ok(fields(place).map(mir::Operand::Copy).collect()),
        mir::Operand::Constant(_) if elems.is_empty() => Ok(Vec::new()),
        _ => Err("its argument tuple is a constant".into()),
    }
}

/// A direct call of `func` with the arguments `args`.
struct FunctionItemCall<'tcx> {
    func: mir::Operand<'tcx>,
    args: Vec<mir::Operand<'tcx>>,
}

impl<'tcx> FunctionItemCall<'tcx> {
    /// Make the call that ends block `bb` this one. A captured call takes only
    /// whole locals, so each argument first moves into a local of its own.
    fn apply(self, tcx: TyCtxt<'tcx>, body: &mut mir::Body<'tcx>, bb: mir::BasicBlock) {
        let source_info = body.basic_blocks[bb].terminator().source_info;
        let mut direct = Vec::with_capacity(self.args.len());
        for arg in self.args {
            let t = arg.ty(body, tcx);
            let local = body.local_decls.push(mir::LocalDecl::new(t, source_info.span));
            let value = mir::Rvalue::Use(arg, mir::WithRetag::Yes);
            let assign = mir::StatementKind::Assign(Box::new((local.into(), value)));
            let statement = mir::Statement::new(source_info, assign);
            body.basic_blocks_mut()[bb].statements.push(statement);
            direct.push(respan(source_info.span, mir::Operand::Move(local.into())));
        }
        let term = body.basic_blocks_mut()[bb].terminator_mut();
        if let mir::TerminatorKind::Call { func, args, .. } = &mut term.kind {
            *func = self.func;
            *args = direct.into_boxed_slice();
        }
    }
}

/// Gives a library body the local indices and source position of the call it
/// replaces.
struct Renumber<'tcx> {
    tcx: TyCtxt<'tcx>,
    first_local: usize,
    source_info: mir::SourceInfo,
}

impl Renumber<'_> {
    fn local(&self, local: mir::Local) -> mir::Local {
        mir::Local::from_usize(self.first_local + local.as_usize())
    }
}

impl<'tcx> MutVisitor<'tcx> for Renumber<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_local(&mut self, local: &mut mir::Local, _: PlaceContext, _: mir::Location) {
        *local = self.local(*local);
    }

    fn visit_source_info(&mut self, source_info: &mut mir::SourceInfo) {
        *source_info = self.source_info;
    }
}

/// Replace the call that ends block `bb` of `body` by the blocks of `callee`,
/// if this keeps the meaning of the call ([`in_place::check`]) and if the model
/// gives the blocks the meaning that MIR does ([`variants::check`]).
///
/// Local `_i` of the callee becomes local `n + i` of the caller, where `n` is
/// the caller's number of locals, and the callee's blocks follow the caller's.
/// The call's block stores the arguments in the callee's argument locals and
/// jumps to the callee's first block. Each `return` jumps to one new block,
/// which moves the callee's `_0` into the destination and continues where the
/// call did. The locals that the callee gives no storage markers, among them
/// `_0` and the arguments, are live from the call to that block.
///
/// A call through `Fn`, `FnMut` or `FnOnce` passes its arguments as one tuple.
/// The callee takes the tuple whole if the compiler marks the parameter
/// (`spread_arg`), as in `impl FnMut<A> for &mut F`. Otherwise, as for the body
/// of a closure, it takes the fields ([`tuple_fields`]). The MIR inliner splits
/// the tuple in the same case, `ExternAbi::RustCall` and
/// `callee_body.spread_arg.is_none()`.
///
/// An unwinding call or assertion of the callee continues with the action of
/// the replaced call once the callee's own cleanup has run.
///
/// Two kinds of blocks are left out:
///
/// - Under `-Cpanic=abort`, the callee's cleanup blocks. No edge into one is
///   ever taken (`drops::validate_dead_cleanup_blocks`).
/// - The blocks behind a switch whose operand is constant for these generic
///   arguments, such as a check that only runs for a zero-sized type or under
///   `-Zub-checks`. Code generation skips them with the same traversal: "Such
///   a traversal is mostly useful because it lets us skip lowering the `false`
///   side of `if <T as Trait>::CONST`, as well as [`Operand::RuntimeChecks`]."
///   The edges of the switch into them lead to an `unreachable` block instead,
///   so the model would report undefined behavior if one were taken.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/inline.rs#L1053-L1127
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/traversal.rs#L290-L305
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L277
fn splice<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mut mir::Body<'tcx>,
    bb: mir::BasicBlock,
    instance: ty::Instance<'tcx>,
    mut callee: mir::Body<'tcx>,
) -> Result<()> {
    let term = body.basic_blocks[bb].terminator.clone().ok_or("missing terminator")?;
    let mir::TerminatorKind::Call { func, args, destination, target: Some(target), unwind, .. } =
        term.kind
    else {
        return Err("not a returning call".into());
    };
    let mut args: Vec<_> = args.into_iter().map(|arg| arg.node).collect();
    let rust_call = func.ty(body, tcx).fn_sig(tcx).abi() == ExternAbi::RustCall;
    match callee.spread_arg {
        Some(spread) if !rust_call || spread.as_usize() != args.len() => {
            return Err("it spreads an argument that the call does not pass as a tuple".into());
        }
        Some(_) => {}
        None if rust_call => {
            let tuple = args.pop().ok_or("the call passes no argument tuple")?;
            args.extend(tuple_fields(tcx, body, &tuple)?);
        }
        None => {}
    }
    let Some(consts) = callee.required_consts.take() else {
        return Err("its required constants are unknown".into());
    };
    if args.len() != callee.arg_count {
        return Err("its MIR takes another number of arguments".into());
    }
    in_place::check(tcx, body, bb)?;
    variants::check(tcx, typing_env, &callee)?;
    let source_info = term.source_info;
    let mut renumber = Renumber { tcx, first_local: body.local_decls.len(), source_info };

    let abort = !tcx.sess.panic_strategy().unwinds();
    if abort {
        drops::validate_dead_cleanup_blocks(&callee.basic_blocks)?;
    }
    let reachable = mir::traversal::mono_reachable_as_bitset(&callee, tcx, instance);
    let mut next_block = body.basic_blocks.len();
    let mut new_blocks: IndexVec<mir::BasicBlock, Option<mir::BasicBlock>> = IndexVec::new();
    for (id, block) in callee.basic_blocks.iter_enumerated() {
        let kept = reachable.contains(id) && !(abort && block.is_cleanup);
        new_blocks.push(kept.then(|| mir::BasicBlock::from_usize(next_block)));
        next_block += usize::from(kept);
    }
    let return_block = mir::BasicBlock::from_usize(next_block);
    let untaken_block = mir::BasicBlock::from_usize(next_block + 1);
    let mut untaken = false;
    let edge =
        |b: mir::BasicBlock| new_blocks[b].ok_or("a live edge enters a block that never runs");
    let unwind_edge = |action: UnwindAction| {
        Ok::<_, String>(match action {
            _ if abort => UnwindAction::Unreachable,
            UnwindAction::Continue => unwind,
            UnwindAction::Cleanup(b) => UnwindAction::Cleanup(edge(b)?),
            UnwindAction::Unreachable | UnwindAction::Terminate(_) => action,
        })
    };

    let mut unmarked = vec![true; callee.local_decls.len()];
    let mut blocks = Vec::with_capacity(callee.basic_blocks.len() + 1);
    for (id, data) in std::mem::take(callee.basic_blocks_mut()).into_iter_enumerated() {
        if new_blocks[id].is_none() {
            continue;
        }
        let mut data = data;
        data.drop_debuginfo();
        for stmt in &data.statements {
            if let mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l) =
                stmt.kind
            {
                unmarked[l.as_usize()] = false;
            }
        }
        let term = data.terminator.as_mut().ok_or("missing terminator")?;
        match &mut term.kind {
            mir::TerminatorKind::Goto { target } => *target = edge(*target)?,
            mir::TerminatorKind::SwitchInt { targets, .. } => {
                for target in targets.all_targets_mut() {
                    *target = new_blocks[*target].unwrap_or_else(|| {
                        untaken = true;
                        untaken_block
                    });
                }
            }
            mir::TerminatorKind::Drop { target, unwind, .. }
            | mir::TerminatorKind::Assert { target, unwind, .. } => {
                *target = edge(*target)?;
                *unwind = unwind_edge(*unwind)?;
            }
            mir::TerminatorKind::Call { target, unwind, .. } => {
                if let Some(target) = target {
                    *target = edge(*target)?;
                }
                *unwind = unwind_edge(*unwind)?;
            }
            // Before the visitor below, which must not rename the `_0` that a
            // `return` reads.
            mir::TerminatorKind::Return => {
                term.kind = mir::TerminatorKind::Goto { target: return_block };
            }
            mir::TerminatorKind::UnwindResume => {
                term.kind = match unwind {
                    UnwindAction::Cleanup(target) => mir::TerminatorKind::Goto { target },
                    UnwindAction::Continue => mir::TerminatorKind::UnwindResume,
                    UnwindAction::Unreachable => mir::TerminatorKind::Unreachable,
                    UnwindAction::Terminate(reason) => mir::TerminatorKind::UnwindTerminate(reason),
                };
            }
            mir::TerminatorKind::UnwindTerminate(_) | mir::TerminatorKind::Unreachable => {}
            other => return Err(format!("unsupported terminator {other:?}")),
        }
        renumber.visit_basic_block_data(id, &mut data);
        blocks.push(data);
    }

    let statement = |kind| mir::Statement::new(source_info, kind);
    let assign = |place: mir::Place<'tcx>, value| {
        let value = mir::Rvalue::Use(value, mir::WithRetag::Yes);
        statement(mir::StatementKind::Assign(Box::new((place, value))))
    };
    let unmarked: Vec<_> = callee
        .local_decls
        .indices()
        .filter(|l| unmarked[l.as_usize()])
        .map(|l| renumber.local(l))
        .collect();
    let mut entry: Vec<_> =
        unmarked.iter().map(|&l| statement(mir::StatementKind::StorageLive(l))).collect();
    for (param, arg) in callee.args_iter().zip(args) {
        entry.push(assign(renumber.local(param).into(), arg));
    }
    let mut exit =
        vec![assign(destination, mir::Operand::Move(renumber.local(mir::RETURN_PLACE).into()))];
    exit.extend(unmarked.iter().rev().map(|&l| statement(mir::StatementKind::StorageDead(l))));

    let first = edge(mir::START_BLOCK)?;
    let terminator = |kind| Some(mir::Terminator { source_info, kind });
    let goto = |target| terminator(mir::TerminatorKind::Goto { target });
    let mut last = mir::BasicBlockData::new(goto(target), false);
    last.statements = exit;
    blocks.push(last);
    if untaken {
        let unreachable = terminator(mir::TerminatorKind::Unreachable);
        blocks.push(mir::BasicBlockData::new(unreachable, false));
    }

    // Nothing below fails, so a refused callee leaves `body` unchanged.
    for decl in callee.local_decls {
        let mut own = mir::LocalDecl::new(decl.ty, source_info.span);
        own.source_info = source_info;
        own.mutability = decl.mutability;
        body.local_decls.push(own);
    }
    // "Constants that are required to evaluate successfully for this MIR to be
    // well-formed." They are now this body's.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L265-L271
    body.required_consts.get_or_insert_default().extend(consts);
    let own_blocks = body.basic_blocks_mut();
    own_blocks[bb].statements.extend(entry);
    own_blocks[bb].terminator = goto(first);
    own_blocks.extend(blocks);
    Ok(())
}

/// Replace every call in `body` that [`expandable_call`] selects, including
/// those in the bodies that this adds.
///
/// A call whose replacement fails stays in the body, and the ordinary lowering
/// then refuses it.
pub(super) fn expand_library_calls<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &'a mir::Body<'tcx>,
) -> Expansion<'a, 'tcx> {
    let own_blocks = body.basic_blocks.len();
    let own_locals = body.local_decls.len();
    let mut expansion = Expansion {
        body: Cow::Borrowed(body),
        own_blocks,
        own_locals,
        sites: Vec::new(),
        block_sites: Vec::new(),
        local_sites: Vec::new(),
        kept: BTreeMap::new(),
    };
    // The other two models protect the arguments of a call while it runs.
    if current_aliasing_mode() != ir::AliasingMode::NoAliasingV2 {
        return expansion;
    }
    let mut next = 0;
    while next < expansion.body.basic_blocks.len() && expansion.body.basic_blocks.len() < MAX_BLOCKS
    {
        let bb = mir::BasicBlock::from_usize(next);
        next += 1;
        if let Some(call) = function_item_call(tcx, typing_env, &expansion.body, bb) {
            if let Err(reason) = in_place::check(tcx, &expansion.body, bb) {
                expansion.kept.insert(bb, reason);
                continue;
            }
            call.apply(tcx, expansion.body.to_mut(), bb);
            let added = expansion.body.local_decls.len() - own_locals;
            expansion.local_sites.resize(added, expansion.site(bb));
        }
        let Some(library) = expandable_call(tcx, typing_env, &expansion.body, bb) else {
            continue;
        };
        let spliced = library_body(tcx, typing_env, &library).and_then(|callee| {
            splice(tcx, typing_env, expansion.body.to_mut(), bb, library.callee, callee)
        });
        if let Err(reason) = spliced {
            expansion.kept.insert(bb, reason);
            continue;
        }
        let parent = expansion.site(bb);
        let own_block = parent.map_or(bb, |site| expansion.sites[site].own_block);
        let added = expansion.body.basic_blocks.len() - own_blocks;
        expansion.block_sites.resize(added, expansion.sites.len());
        let added = expansion.body.local_decls.len() - own_locals;
        expansion.local_sites.resize(added, Some(expansion.sites.len()));
        expansion.sites.push(Site { path: library.path, own_block, parent });
    }
    // The limit ended the loop before it came to these calls.
    for next in next..expansion.body.basic_blocks.len() {
        let bb = mir::BasicBlock::from_usize(next);
        if expandable_call(tcx, typing_env, &expansion.body, bb).is_some() {
            let blocks = expansion.body.basic_blocks.len();
            let reason = format!("the function has grown to {blocks} blocks by other calls");
            expansion.kept.insert(bb, reason);
        }
    }
    expansion
}
