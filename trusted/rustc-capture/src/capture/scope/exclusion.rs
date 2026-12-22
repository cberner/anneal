// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--exclude-trait` resolution: the [`ExclusionIndex`] of excluded traits
//! and the local definitions beneath their impls, plus its trait-, type-, and
//! predicate-level checks.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::ControlFlow;

use rustc_hir as hir;
use rustc_hir::def::DefKind;
use rustc_hir::intravisit;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{Symbol, sym};

use crate::mir_shared::core_or_alloc_def_path;
use crate::{Failure, extract, ir};

use super::admit_safe_impl;

/// The most distinct instances of generic crate-local functions that capture
/// reaches through calls (transitive instantiation) before failing closed.
pub(in crate::capture) const MAX_CALLED_INSTANCES: usize = 512;

/// The deepest chain of calls of generic crate-local functions, each
/// instantiated by its caller, that capture follows before failing closed.
pub(in crate::capture) const MAX_INSTANTIATION_DEPTH: u32 = 32;

/// Resolved `--exclude-trait` state for `--scope crate` capture.
///
/// Holds both the resolved sysroot `core` trait `DefId`s and the full local
/// exclusion set (every admitted `Impl { of_trait: true }` for an excluded
/// trait plus every local definition nested beneath one via the parent chain).
#[derive(Default)]
pub(in crate::capture) struct ExclusionIndex {
    pub(in crate::capture) excluded_traits: HashMap<DefId, ir::ExcludedTrait>,
    pub(in crate::capture) excluded_defs: HashMap<LocalDefId, ir::ExcludedTrait>,
}

/// Resolve each allowlisted `--exclude-trait` entry to its `DefId` in the
/// authenticated sysroot `core` crate via `tcx.diagnostic_items(core_krate)`
/// ("Returns the diagnostic items defined in a crate.") rather than by string-
/// matching paths.
///
/// The three allowlisted traits carry pinned `#[rustc_diagnostic_item]`
/// attributes in sysroot `core` (intervening attributes elided):
/// - `#[rustc_diagnostic_item = "Debug"]` ... `pub trait Debug: PointeeSized`
/// - `#[rustc_diagnostic_item = "Display"]` ...
///   `pub trait Display: PointeeSized`
/// - `#[rustc_diagnostic_item = "Error"]` ...
///   `pub trait Error: Debug + Display`
///
/// Pinning the lookup to `extract::sysroot_core_crate(tcx)` (the external
/// sysroot `core` defining `LangItem::Sized`) ensures no local crate or
/// shadowed module can spoof a diagnostic item.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L1051-L1053
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L1185-L1187
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/error.rs#L56-L59
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L2222-L2227
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/diagnostic_items.rs#L8-L13
pub(in crate::capture) fn resolve_excluded_traits(
    tcx: TyCtxt<'_>,
    requested: &BTreeSet<ir::ExcludedTrait>,
) -> Result<HashMap<DefId, ir::ExcludedTrait>, Failure> {
    if requested.is_empty() {
        return Ok(HashMap::new());
    }
    let Some(core_krate) = extract::sysroot_core_crate(tcx) else {
        return Err(Failure::unsupported(
            "--exclude-trait requires the authenticated sysroot `core` crate",
        ));
    };
    let diag_items = tcx.diagnostic_items(core_krate);
    let mut resolved = HashMap::new();
    for &tr in requested {
        let diag_sym = match tr {
            ir::ExcludedTrait::Debug => sym::Debug,
            ir::ExcludedTrait::Display => sym::Display,
            ir::ExcludedTrait::Error => Symbol::intern("Error"),
        };
        let Some(&trait_did) = diag_items.name_to_id.get(&diag_sym) else {
            return Err(Failure::unsupported(format!(
                "excluded trait `{}` diagnostic item `{}` not found in sysroot core",
                tr.as_str(),
                diag_sym
            )));
        };
        if trait_did.is_local()
            || trait_did.krate != core_krate
            || tcx.def_kind(trait_did) != DefKind::Trait
        {
            return Err(Failure::unsupported(format!(
                "excluded trait `{}` resolved to unexpected definition `{}`",
                tr.as_str(),
                tcx.def_path_str(trait_did)
            )));
        }
        resolved.insert(trait_did, tr);
    }
    Ok(resolved)
}

/// Walk the local `DefId` parent chain via `tcx.opt_local_parent`
/// ("self.opt_parent(id.to_def_id()).map(DefId::expect_local)") to classify
/// every definition nested inside an excluded trait impl: assoc fns/consts/tys,
/// closures, and anon/inline consts in their bodies.
///
/// Short-circuits to `None` as soon as any ancestor on the path up to (but not
/// including) the excluded impl satisfies [`is_unexcludable_nested_def`], so
/// methods or items nested inside a coherence-global inner `impl` (or `static`,
/// `extern`, or exported macro) can never inherit exclusion from an enclosing
/// excluded trait impl.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L365-L367
pub(in crate::capture) fn find_excluded_ancestor(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    excluded_impls: &HashMap<LocalDefId, ir::ExcludedTrait>,
) -> Option<ir::ExcludedTrait> {
    let mut cur = Some(def);
    while let Some(id) = cur {
        if let Some(&tr) = excluded_impls.get(&id) {
            return Some(tr);
        }
        if is_unexcludable_nested_def(tcx, id, tcx.def_kind(id)) {
            return None;
        }
        cur = tcx.opt_local_parent(id);
    }
    None
}

/// Reject crate-wide or link-time escape hatches nested inside an excluded
/// trait impl (`global_asm!`, `extern` blocks, nested `impl` blocks, `static`
/// items, exported macros, or
/// `#[no_mangle]`/`#[export_name]`/`#[link_section]`/`#[linkage]`), keeping
/// them and all of their descendants in the required census instead of silently
/// excluding them.
///
/// Excluded code is never extracted, so it must also be unable to act without
/// a call edge from verified code. An `unsafe fn`, or a body containing a
/// user-written `unsafe` block or inline assembly (which can, for example,
/// register an `.init_array` constructor that runs before `main`), is
/// therefore unexcludable as well (see [`body_has_user_unsafe_or_asm`]).
pub(in crate::capture) fn is_unexcludable_nested_def(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind) -> bool {
    match kind {
        DefKind::GlobalAsm
        | DefKind::ForeignMod
        | DefKind::ForeignTy
        | DefKind::Impl { .. }
        | DefKind::Static { .. } => true,
        DefKind::Macro(..) => {
            tcx.effective_visibilities(()).is_exported(def) || tcx.visibility(def).is_public()
        }
        DefKind::Fn | DefKind::AssocFn => {
            let attrs = tcx.codegen_fn_attrs(def);
            attrs.symbol_name.is_some()
                || attrs.link_section.is_some()
                || attrs.linkage.is_some()
                || attrs.import_linkage.is_some()
                || !attrs.foreign_item_symbol_aliases.is_empty()
                || attrs.flags.contains(CodegenFnAttrFlags::NO_MANGLE)
                || tcx.fn_sig(def).instantiate_identity().skip_binder().safety().is_unsafe()
                || body_has_user_unsafe_or_asm(tcx, def)
        }
        DefKind::Closure
        | DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::AnonConst
        | DefKind::InlineConst => body_has_user_unsafe_or_asm(tcx, def),
        _ => false,
    }
}

/// Finds a user-written `unsafe` block or inline assembly (`asm!` or
/// `naked_asm!`) in one HIR body. Nested closures and inline or anonymous
/// constants own separate bodies and are checked as their own definitions.
///
/// Compiler-generated `unsafe` blocks are allowed: `format_args!` lowering and
/// derives emit them (`UnsafeSource::CompilerGenerated`), and source code
/// cannot produce that variant.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L2257-L2266
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_lowering/src/format.rs#L511-L516
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/deriving/mod.rs#L101-L114
pub(in crate::capture) struct UserUnsafeOrAsmVisitor;

impl<'v> intravisit::Visitor<'v> for UserUnsafeOrAsmVisitor {
    type Result = ControlFlow<()>;

    fn visit_block(&mut self, b: &'v hir::Block<'v>) -> Self::Result {
        if matches!(b.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_block(self, b)
    }

    fn visit_expr(&mut self, ex: &'v hir::Expr<'v>) -> Self::Result {
        if matches!(ex.kind, hir::ExprKind::InlineAsm(_)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_expr(self, ex)
    }
}

/// Whether `def` owns a HIR body containing a user-written `unsafe` block or
/// inline assembly ([`UserUnsafeOrAsmVisitor`]).
pub(in crate::capture) fn body_has_user_unsafe_or_asm(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.hir_maybe_body_owned_by(def).is_some_and(|body| {
        intravisit::Visitor::visit_body(&mut UserUnsafeOrAsmVisitor, body).is_break()
    })
}

/// Build the full exclusion index for `--scope crate`.
///
/// Every candidate `Impl { of_trait: true }` whose trait matches an excluded
/// diagnostic item must still pass [`admit_safe_impl`]; unsafe, negative,
/// default, or const impls and impls with unmodeled attributes stay outside the
/// exclusion set so whole-crate admission refuses them.
pub(in crate::capture) fn build_exclusion_index(
    tcx: TyCtxt<'_>,
    requested: &BTreeSet<ir::ExcludedTrait>,
) -> Result<ExclusionIndex, Failure> {
    if requested.is_empty() {
        return Ok(ExclusionIndex::default());
    }
    let excluded_traits = resolve_excluded_traits(tcx, requested)?;
    let mut excluded_impls = HashMap::new();
    for def in tcx.iter_local_def_id() {
        if tcx.def_kind(def) != (DefKind::Impl { of_trait: true }) {
            continue;
        }
        let trait_did =
            tcx.impl_trait_header(def).trait_ref.instantiate_identity().skip_norm_wip().def_id;
        if let Some(&tr) = excluded_traits.get(&trait_did)
            && admit_safe_impl(tcx, def, true).is_ok()
        {
            excluded_impls.insert(def, tr);
        }
    }
    let mut excluded_defs = HashMap::new();
    for def in tcx.iter_local_def_id() {
        if let Some(tr) = find_excluded_ancestor(tcx, def, &excluded_impls) {
            excluded_defs.insert(def, tr);
        }
    }
    Ok(ExclusionIndex { excluded_traits, excluded_defs })
}

/// Whether the impls of the excludable traits for `ty`, and all that they call
/// on a value of `ty`, belong to sysroot `core` and `alloc`.
///
/// A local impl of a non-local trait must meet two conditions: "All type
/// parameters in `Self` must be \"covered\" by some local type constructor" and
/// "Some local type must appear in `Self`". So no local impl applies to a type
/// that names no local type. That is not enough, because a value can hide the
/// type of what it refers to, as `&dyn Debug`, `fmt::Arguments` and
/// `io::Error` do. Hence this accepts a closed set of types: scalars, strings
/// and `!`, and references, arrays, slices, tuples and `core` or `alloc` types
/// built from accepted types. Every field of such a type must be accepted too,
/// where a pattern type counts as its base type. `in_field` marks a type found
/// there. The set is smaller than it could be: it has no function pointers, for
/// example, although their impl only prints an address.
///
/// A raw pointer is refused in a field, since the impl for the enclosing type
/// could read through it. Elsewhere it is accepted for any pointee, because
/// `impl<T: PointeeSized> Debug for *const T` runs `Pointer::fmt(self, f)`,
/// which prints the address and, for a wide pointer,
/// `core::ptr::metadata(*self)`, a `usize` or a `DynMetadata`.
///
/// `Vec` and `Box` hold their contents by raw pointers. Each method of their
/// impls calls the same method on `&**self`, as `fmt::Debug::fmt(&**self, f)`
/// does. That uses only the impls for their arguments, so their fields need no
/// check.
///
/// `seen` holds the types under inspection and those accepted. It stops the
/// recursion for a type that refers to itself.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/coherence/orphan.rs#L280-L283
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L2996-L3008
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L3064-L3075
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L4309-L4314
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/boxed.rs#L2226-L2238
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/boxed.rs#L2421-L2436
fn has_only_sysroot_impls<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: ty::Ty<'tcx>,
    in_field: bool,
    seen: &mut HashSet<(ty::Ty<'tcx>, bool)>,
) -> bool {
    let Ok(ty) = tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(ty)) else {
        return false;
    };
    if !seen.insert((ty, in_field)) {
        return true;
    }
    let mut accepted = |ty, in_field| has_only_sysroot_impls(tcx, typing_env, ty, in_field, seen);
    match *ty.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => true,
        ty::RawPtr(..) => !in_field,
        ty::Ref(_, inner, _) | ty::Array(inner, _) | ty::Slice(inner) | ty::Pat(inner, _) => {
            accepted(inner, in_field)
        }
        ty::Tuple(fields) => fields.iter().all(|field| accepted(field, in_field)),
        ty::Adt(adt, args) => {
            let Some(path) = core_or_alloc_def_path(tcx, adt.did()) else { return false };
            args.types().all(|arg| accepted(arg, in_field))
                && (matches!(path.as_str(), "alloc::vec::Vec" | "alloc::boxed::Box")
                    || adt
                        .all_fields()
                        .all(|field| accepted(field.ty(tcx, args).skip_norm_wip(), true)))
        }
        _ => false,
    }
}

impl ExclusionIndex {
    pub(in crate::capture) fn is_empty(&self) -> bool {
        self.excluded_traits.is_empty()
    }

    pub(in crate::capture) fn excluded_for_local(&self, def: LocalDefId) -> Option<ir::ExcludedTrait> {
        self.excluded_defs.get(&def).copied()
    }

    pub(in crate::capture) fn check_def_id(
        &self,
        tcx: TyCtxt<'_>,
        def_id: DefId,
        context: &str,
    ) -> extract::Result<()> {
        if let Some(local) = def_id.as_local()
            && let Some(&tr) = self.excluded_defs.get(&local)
        {
            return Err(format!(
                "{context} references excluded item `{}` (excluded by `{}`)",
                tcx.def_path_str(def_id),
                tr.as_str()
            ));
        }
        if let Some(&tr) = self.excluded_traits.get(&def_id) {
            return Err(format!(
                "{context} references excluded trait `{}`",
                tr.as_str()
            ));
        }
        Ok(())
    }

    /// Check whether a trait `principal_did` is itself excluded or has an
    /// excluded supertrait, using `rustc_trait_selection::traits::supertraits`
    /// ("elaborate(cx, [trait_ref.upcast(cx)]).filter_only_self()
    /// .filter_to_traits()").
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L346-L351
    pub(in crate::capture) fn check_trait_or_supertraits<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        principal_did: DefId,
        context: &str,
    ) -> extract::Result<()> {
        if let Some(&tr) = self.excluded_traits.get(&principal_did) {
            return Err(format!(
                "{context} references `dyn {}` (excluded trait)",
                tr.as_str()
            ));
        }
        for super_ref in rustc_trait_selection::traits::supertraits(
            tcx,
            ty::Binder::dummy(ty::TraitRef::identity(tcx, principal_did)),
        ) {
            let super_did = super_ref.def_id();
            if let Some(&tr) = self.excluded_traits.get(&super_did) {
                return Err(format!(
                    "{context} references `dyn {}`, whose supertrait `{}` is excluded",
                    tcx.def_path_str(principal_did),
                    tr.as_str()
                ));
            }
        }
        Ok(())
    }

    /// Check a `ty::FnDef` or `ty::Closure` type against the exclusion set.
    ///
    /// Resolves monomorphic trait/function items with `Instance::try_resolve`
    /// (`"Ok(Some(instance))"` or `Ok(None)`/`Err(ErrorGuaranteed)`), inspects
    /// `tcx.trait_of_assoc` ("If the given DefId is an associated item of a
    /// trait, returns the DefId of the trait; otherwise, returns None."),
    /// checks `tcx.codegen_select_candidate` so default methods inherited by an
    /// empty excluded trait impl (such as `core::error::Error::source`) fail
    /// closed when `Self` selects a local excluded impl, and for non-local
    /// `FnDef`s elaborates `tcx.predicates_of(def_id).instantiate(tcx, args)`
    /// via `rustc_trait_selection::traits::elaborate` so external callees with
    /// excluded-trait bounds (or supertrait bounds, e.g. `Result::unwrap`) fail
    /// closed for a type whose impl can reach an excluded one. The predicates
    /// of a non-local resolved instance are elaborated too, so the same holds
    /// for a blanket impl bounded on an excluded trait.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L489-L505
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1962-L1969
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L423-L425
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L1580-L1585
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L84-L87
    pub(in crate::capture) fn check_fn_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        fn_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        match *fn_ty.kind() {
            ty::FnDef(def_id, args) => {
                self.check_def_id(tcx, def_id, context)?;
                let excluded_assoc_trait = tcx
                    .trait_of_assoc(def_id)
                    .and_then(|trait_did| self.excluded_traits.get(&trait_did).map(|&tr| (trait_did, tr)));
                let is_concrete = !fn_ty.has_non_region_param()
                    && !fn_ty.has_non_region_infer()
                    && !fn_ty.references_error();
                if is_concrete {
                    match ty::Instance::try_resolve(tcx, typing_env, def_id, args) {
                        Ok(Some(instance)) => {
                            self.check_def_id(tcx, instance.def_id(), context)?;
                            // A non-local trait method can resolve to a
                            // blanket impl whose bounds name an excluded
                            // trait that `def_id`'s own predicates do not
                            // (e.g. `<E as ToString>::to_string` resolves
                            // through the `ToString` blanket impl for
                            // every `T: Display`), so elaborate the
                            // resolved item's predicates too.
                            if let ty::InstanceKind::Item(item_did) = instance.def
                                && item_did != def_id
                                && !item_did.is_local()
                            {
                                self.check_nonlocal_predicates(
                                    tcx,
                                    typing_env,
                                    item_did,
                                    instance.args,
                                    context,
                                )?;
                            }
                        }
                        Ok(None) | Err(_) => {
                            if let Some((_, tr)) = excluded_assoc_trait {
                                return Err(format!(
                                    "{context} references unresolvable item `{}` of excluded trait `{}`",
                                    tcx.def_path_str(def_id),
                                    tr.as_str()
                                ));
                            }
                        }
                    }
                    if let Some((trait_did, _)) = excluded_assoc_trait {
                        let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, args);
                        match tcx.codegen_select_candidate(typing_env.as_query_input(trait_ref)) {
                            Ok(ImplSource::UserDefined(data)) => {
                                self.check_def_id(tcx, data.impl_def_id, context)?;
                            }
                            Ok(_) => {}
                            Err(_) => {
                                return Err(format!(
                                    "{context} failed to select impl for excluded trait item `{}`",
                                    tcx.def_path_str(def_id)
                                ));
                            }
                        }
                    }
                } else if let Some((_, tr)) = excluded_assoc_trait {
                    return Err(format!(
                        "{context} references polymorphic item `{}` of excluded trait `{}`",
                        tcx.def_path_str(def_id),
                        tr.as_str()
                    ));
                }
                if !def_id.is_local() {
                    self.check_nonlocal_predicates(tcx, typing_env, def_id, args, context)?;
                }
                Ok(())
            }
            ty::Closure(def_id, _) => self.check_def_id(tcx, def_id, context),
            _ => Ok(()),
        }
    }

    /// Elaborate `tcx.predicates_of(def_id).instantiate(tcx, args)` (which
    /// includes the predicates of `def_id`'s parent impl or trait) for a
    /// non-local item, and refuse a bound `T: Trait` on an excluded trait
    /// unless [`has_only_sysroot_impls`] holds for `T`. A bound on a subtrait
    /// needs no case of its own, because elaboration adds its supertraits.
    ///
    /// The item sees `T` only through its bounds, so it can call the impl of
    /// `Trait` for `T` and what that impl calls. `assert_eq!` on two `usize`
    /// calls `core::panicking::assert_failed::<usize, usize>`, which formats
    /// them with impls of `core`. On a local type it runs a local impl.
    pub(in crate::capture) fn check_nonlocal_predicates<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        def_id: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        let instantiated = tcx.predicates_of(def_id).instantiate(tcx, args);
        let clauses = instantiated
            .predicates
            .into_iter()
            .map(|pred| pred.skip_norm_wip());
        for clause in rustc_trait_selection::traits::elaborate(tcx, clauses) {
            let kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
            if let ty::ClauseKind::Trait(trait_pred) = kind
                && let Some(&tr) = self.excluded_traits.get(&trait_pred.def_id())
                && !has_only_sysroot_impls(
                    tcx,
                    typing_env,
                    trait_pred.self_ty(),
                    false,
                    &mut HashSet::new(),
                )
            {
                return Err(format!(
                    "{context} (non-local callee `{}` trait bound) may run an excluded impl of `{}` for `{}`",
                    tcx.def_path_str(def_id),
                    tr.as_str(),
                    trait_pred.self_ty()
                ));
            }
        }
        Ok(())
    }

    /// Check all types nested in `ty` (via `ty.walk()`) for direct references
    /// to excluded `FnDef`s, `Closure`s, local ADTs nested in excluded impls,
    /// or `dyn <ExcludedTrait>` trait objects.
    pub(in crate::capture) fn check_ty_mentions<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        for arg in ty.walk() {
            let Some(nested) = arg.as_type() else {
                continue;
            };
            match *nested.kind() {
                ty::FnDef(..) | ty::Closure(..) => {
                    self.check_fn_ty(tcx, typing_env, nested, context)?;
                }
                ty::Adt(adt, _) => {
                    self.check_def_id(tcx, adt.did(), context)?;
                }
                ty::Dynamic(preds, ..) => {
                    if let Some(principal_did) = preds.principal_def_id() {
                        self.check_trait_or_supertraits(tcx, principal_did, context)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
