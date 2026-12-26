// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate coverage of functions and constants with type or const
//! parameters.
//!
//! Such a definition has no code of its own: "Every generic function can
//! produce from zero to N artifacts, depending on the sets of type arguments it
//! is instantiated with." Whole-crate scope therefore captures instances of a
//! generic function rather than its definition. A program contains each
//! instance that
//! - a captured body calls or refers to, which extraction finds;
//! - an impl inherits from a trait of the crate ([`inherited_methods`]);
//! - rustc compiles for the crate's other functions, for example because the
//!   standard library calls a generic impl ([`GenericIndex::used_instances`]);
//!   or
//! - downstream crates use with arguments that they do not choose: a generic
//!   function that they can instantiate names it, itself or through a constant,
//!   or it is behind an `impl Trait` of the crate
//!   ([`GenericIndex::downstream_use`]).
//!
//! These are all the instances of a definition unless a downstream crate can
//! choose other arguments for it. The census lists the instances of each
//! definition and says whether there can be others. In that case, and if a
//! function has no instance, the definition is not marked as selected, and the
//! receipt names it as unverified.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L4-L13

use std::{
    collections::{BTreeMap, BTreeSet, HashSet, VecDeque},
    ops::ControlFlow,
};

use rustc_hir as hir;
use rustc_hir::{LangItem, def::DefKind, intravisit};
use rustc_middle::{
    hir::nested_filter,
    middle::privacy::Level,
    mir::{
        self,
        interpret::{ErrorHandled, GlobalAlloc, Scalar},
        visit::{TyContext, Visitor as MirVisitor},
    },
    mono::{CollectionMode, MonoItem},
    ty::{self, TyCtxt, TypeSuperVisitable, TypeVisitable, TypeVisitableExt, TypingEnv},
};
use rustc_privacy::DefIdVisitor;
use rustc_span::{
    DUMMY_SP,
    def_id::{DefId, LocalDefId},
};

use super::{ExclusionIndex, MAX_CALLED_INSTANCES, MAX_INSTANTIATION_DEPTH, StubIndex, callable};
use crate::{extract, ir};

#[cfg(test)]
mod tests;

/// Whether `def` is a function, a closure, or a constant that rustc compiles or
/// evaluates separately for each set of arguments: it has a body, and it or its
/// impl or trait has a type or const parameter. Such a parameter includes the
/// `Self` of a trait. Lifetimes do not count, because they select no code. A
/// closure has the parameters of the function around it.
pub(in crate::capture) fn is_generic_item(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    kind: DefKind,
    has_body: bool,
) -> bool {
    if kind == DefKind::Closure {
        let function = tcx.typeck_root_def_id_local(def);
        let kind = tcx.def_kind(function);
        return callable(kind) && is_generic_item(tcx, function, kind, has_body);
    }
    (callable(kind) || is_const(kind))
        && has_body
        && tcx.generics_of(def).requires_monomorphization(tcx)
}

fn is_const(kind: DefKind) -> bool {
    matches!(kind, DefKind::Const { .. } | DefKind::AssocConst { .. })
}

/// Check the parts of a generic function's definition that matter even if
/// capture sees no instance of it.
///
/// The checks of its body and signature run on each instance, as they do for
/// any other function. A downstream crate can compile instances that capture
/// never sees, however, and verified code must not depend on what those do
/// without a call. So the definition must have no attribute that gives its
/// instances a symbol, a section, or a linkage of their own, and no inline
/// assembly, which can for example register an `.init_array` constructor.
pub(in crate::capture) fn admit_generic_callable(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> extract::Result<()> {
    extract::codegen_attrs(tcx, def)?;
    if intravisit::Visitor::visit_body(&mut AsmVisitor(tcx), tcx.hir_body_owned_by(def)).is_break()
    {
        return Err("inline assembly is unsupported in generic functions".into());
    }
    Ok(())
}

/// Finds inline assembly in a body or in the closures and constants in it.
struct AsmVisitor<'tcx>(TyCtxt<'tcx>);

impl<'tcx> intravisit::Visitor<'tcx> for AsmVisitor<'tcx> {
    type MaybeTyCtxt = TyCtxt<'tcx>;
    type NestedFilter = nested_filter::OnlyBodies;
    type Result = ControlFlow<()>;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.0
    }

    fn visit_expr(&mut self, ex: &'tcx hir::Expr<'tcx>) -> Self::Result {
        if matches!(ex.kind, hir::ExprKind::InlineAsm(_)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_expr(self, ex)
    }
}

/// Each provided method that an impl inherits from a trait of the crate, with
/// the arguments that the impl fixes. A method that has type or const
/// parameters of its own is left out, as are the methods of a generic impl and
/// what belongs to an excluded item.
///
/// The impl's type has the method as if the impl defined it, so capture covers
/// it like a method that the impl does define, called or not. rustc selects the
/// same methods if it "will [...] instantiate default implementations of trait
/// methods, something that otherwise is only done on demand"
/// (`create_mono_items_for_default_impls`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L149-L154
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1732-L1800
pub(in crate::capture) fn inherited_methods<'tcx>(
    tcx: TyCtxt<'tcx>,
    exclusion_index: &ExclusionIndex,
) -> extract::Result<Vec<(DefId, ty::GenericArgsRef<'tcx>)>> {
    let is_excluded = |def| exclusion_index.excluded_for_local(def).is_some();
    let mut methods = Vec::new();
    for def in tcx.iter_local_def_id() {
        if tcx.def_kind(def) != (DefKind::Impl { of_trait: true }) || is_excluded(def) {
            continue;
        }
        let Some(trait_ref) = fixed_trait_ref(tcx, def)? else { continue };
        for method in tcx.provided_trait_methods(trait_ref.def_id) {
            if !is_excluded(method.def_id.expect_local())
                && let Some(args) = inherited_args(tcx, def, trait_ref, method.def_id)
            {
                methods.push((method.def_id, args));
            }
        }
    }
    Ok(methods)
}

/// The trait of the crate that the impl `def` implements, with the arguments
/// that the impl fixes. There is none if the trait is from another crate, if
/// the impl has a type or const parameter, or if its bounds never hold.
fn fixed_trait_ref(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> extract::Result<Option<ty::TraitRef<'_>>> {
    if tcx.generics_of(def).requires_monomorphization(tcx) {
        return Ok(None);
    }
    let impl_def = def.to_def_id();
    let args = ty::GenericArgs::for_item(tcx, impl_def, erase_lifetime(tcx));
    let trait_ref = tcx.impl_trait_ref(def).instantiate(tcx, args).skip_norm_wip();
    if !trait_ref.def_id.is_local()
        || tcx.instantiate_and_check_impossible_predicates((impl_def, args))
    {
        return Ok(None);
    }
    let env = TypingEnv::fully_monomorphized();
    tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(trait_ref))
        .map(Some)
        .map_err(|_| format!("failed to normalize the impl of `{trait_ref}`"))
}

/// The arguments with which the impl `def` of `trait_ref` inherits `item`,
/// which has a default. There are none if the impl overrides the item, if the
/// item has type or const parameters of its own, or if the impl's type does not
/// satisfy the item's bounds, such as `where Self: Sized` for a slice.
fn inherited_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    trait_ref: ty::TraitRef<'tcx>,
    item: DefId,
) -> Option<ty::GenericArgsRef<'tcx>> {
    if tcx.impl_item_implementor_ids(def).contains_key(&item)
        || tcx.generics_of(item).own_requires_monomorphization()
    {
        return None;
    }
    let args = trait_ref.args.extend_to(tcx, item, erase_lifetime(tcx));
    (!tcx.instantiate_and_check_impossible_predicates((item, args))).then_some(args)
}

/// Arguments for an item that has only lifetime parameters. If it had another,
/// the parameter would stand for itself, and capture would refuse the instance
/// as not concrete.
fn erase_lifetime<'tcx>(
    tcx: TyCtxt<'tcx>,
) -> impl FnMut(&ty::GenericParamDef, &[ty::GenericArg<'tcx>]) -> ty::GenericArg<'tcx> {
    move |param, _| match param.kind {
        ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
        _ => tcx.mk_param_from_def(param),
    }
}

/// The generic functions and constants of a crate in whole-crate scope.
#[derive(Default)]
pub(in crate::capture) struct GenericIndex {
    /// Each definition by its index, and whether `--exclude-trait` leaves it
    /// out of the claim.
    items: BTreeMap<u32, (LocalDefId, bool)>,
}

/// How downstream crates can instantiate the crate's generic definitions.
#[derive(Default)]
pub(in crate::capture) struct DownstreamUse<'tcx> {
    /// The definitions that a downstream crate may instantiate with arguments
    /// that it chooses.
    pub(in crate::capture) open: HashSet<LocalDefId>,
    /// What a downstream crate uses whatever those arguments are: instances of
    /// generic functions, and any function that a constant points to.
    pub(in crate::capture) fixed: Vec<ty::Instance<'tcx>>,
}

impl GenericIndex {
    /// Index the generic definitions of the crate. Stubs are left out, because
    /// `--assume-stub` refuses generic ones.
    pub(in crate::capture) fn new(
        tcx: TyCtxt<'_>,
        body_owners: &BTreeSet<u32>,
        exclusion_index: &ExclusionIndex,
        stub_index: &StubIndex,
    ) -> Self {
        let mut items = BTreeMap::new();
        for def in tcx.iter_local_def_id() {
            let key = def.local_def_index.as_u32();
            if is_generic_item(tcx, def, tcx.def_kind(def), body_owners.contains(&key))
                && !stub_index.is_stubbed(def)
            {
                items.insert(key, (def, exclusion_index.excluded_for_local(def).is_some()));
            }
        }
        Self { items }
    }

    pub(in crate::capture) fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    fn contains(&self, def: LocalDefId) -> bool {
        self.items.contains_key(&def.local_def_index.as_u32())
    }

    /// The generic definition with index `key` that the claim covers through
    /// its instances, if there is one.
    pub(in crate::capture) fn covered(&self, key: u32) -> Option<LocalDefId> {
        self.items.get(&key).filter(|(_, excluded)| !excluded).map(|(def, _)| *def)
    }

    /// The generic functions, and the closures in them, that the claim covers
    /// through their instances.
    pub(in crate::capture) fn covered_callables(
        &self,
        tcx: TyCtxt<'_>,
    ) -> impl Iterator<Item = LocalDefId> {
        self.items
            .keys()
            .filter_map(|&key| self.covered(key))
            .filter(move |&def| !is_const(tcx.def_kind(def)))
    }

    /// The instances of covered generic functions among what rustc compiles
    /// for the crate, for its functions that are not generic, and for `roots`.
    ///
    /// rustc collects what it compiles by walking from "the public non-generic
    /// syntactic items in the source code" to the items that each of them uses.
    /// This repeats the walk with the query that rustc uses for it, which also
    /// follows calls through the standard library, drop glue, and vtables. It
    /// adds the functions that rustc has no reason to compile here, such as
    /// private functions that are never called and `#[inline]` functions, which
    /// downstream crates compile. What remains are the functions that rustc
    /// adds itself, such as the one that calls `main`, so the walk also starts
    /// from every function in the crate's codegen units.
    ///
    /// The query reads `optimized_mir`, which steals the MIR that capture
    /// extracts from, so call this after the other functions are extracted.
    ///
    /// A function whose instance uses a larger instance of the same function
    /// would keep the walk going forever. rustc reports that only for what it
    /// compiles, so this has the same limit ([`is_endless`]).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L52-L68
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1302-L1365
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1690-L1720
    pub(in crate::capture) fn used_instances<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body_owners: &BTreeSet<u32>,
        roots: impl IntoIterator<Item = ty::Instance<'tcx>>,
    ) -> extract::Result<Vec<ty::Instance<'tcx>>> {
        let functions = |item: &MonoItem<'tcx>| match *item {
            MonoItem::Fn(instance) => Some(instance),
            MonoItem::Static(_) | MonoItem::GlobalAsm(_) => None,
        };
        let compiled = tcx
            .collect_and_partition_mono_items(())
            .codegen_units
            .iter()
            .flat_map(|unit| unit.items().keys().filter_map(functions));
        let not_generic = tcx
            .iter_local_def_id()
            .filter(|def| {
                callable(tcx.def_kind(*def))
                    && body_owners.contains(&def.local_def_index.as_u32())
                    && !tcx.generics_of(*def).requires_monomorphization(tcx)
            })
            .map(|def| ty::Instance::mono(tcx, def.to_def_id()));
        let mut queue: VecDeque<_> =
            compiled.chain(not_generic).chain(roots).map(|instance| (instance, None, 0)).collect();
        let mut seen = HashSet::new();
        // The definition of each instance, and the index of its user.
        let mut users = Vec::new();
        let mut found = Vec::new();
        while let Some((instance, user, mut depth)) = queue.pop_front() {
            if !seen.insert(instance) {
                continue;
            }
            let index = users.len();
            users.push((instance.def_id(), user));
            if is_endless(tcx, &users) {
                let path = extract::canonical_def_path(tcx, instance.def_id());
                return Err(format!("`{path}` seems to have an endless number of instances"));
            }
            if let ty::InstanceKind::Item(def) = instance.def
                && let Some(def) = def.as_local()
                && self.covered(def.local_def_index.as_u32()).is_some()
            {
                found.push(instance);
                depth += 1;
                if depth > MAX_INSTANTIATION_DEPTH || found.len() > MAX_CALLED_INSTANCES {
                    return Err(format!(
                        "the crate uses more than {MAX_CALLED_INSTANCES} generic-function \
                         instances or a chain of more than {MAX_INSTANTIATION_DEPTH}"
                    ));
                }
            }
            let (used, _) = tcx
                .items_of_instance((instance, CollectionMode::UsedItems))
                .map_err(|_| {
                    let path = extract::instance_path(tcx, instance);
                    format!("failed to normalize the types of `{path}`")
                })?;
            queue.extend(
                used.iter()
                    .filter_map(|item| functions(&item.node))
                    .map(|used| (used, Some(index), depth)),
            );
        }
        Ok(found)
    }

    /// Find the generic definitions that a downstream crate may instantiate
    /// with arguments that it chooses, erring on the side of including one.
    ///
    /// A downstream crate can name or reach the definitions that rustc's
    /// privacy pass finds public, because "If any type or trait is leaked
    /// farther than that, it will produce type privacy errors on any use". The
    /// exceptions are what [`calls_hidden_impls`] and [`computes_public_types`]
    /// describe, and the `Drop` impl of a generic type, which also runs for a
    /// private field of a public type.
    ///
    /// The body of an open definition passes its arguments on, so a generic
    /// definition that it names with arguments that depend on them is open too.
    /// This includes one that it names inside another type, such as a function
    /// that it passes by value. Other arguments select an instance, which this
    /// function also finds, as it does for the types behind an `impl Trait` of
    /// the crate ([`Mentions::behind_impl_trait`]).
    ///
    /// Trait methods are also called without being named. For those, "when
    /// those functions are generic and call a trait method, we have no idea
    /// where that call goes! So, we conservatively mark all trait impl items as
    /// reachable", as does this function if a downstream crate can make any
    /// such call. rustc's own set of reachable items (`reachable_set`) would
    /// not do. It holds everything that a generic body names, whatever the
    /// arguments.
    ///
    /// This evaluates constants and reads `optimized_mir` too (see
    /// [`Self::used_instances`]).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_privacy/src/lib.rs#L843-L846
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_passes/src/reachable.rs#L492-L502
    pub(in crate::capture) fn downstream_use<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        crate_type: ir::CrateType,
    ) -> extract::Result<DownstreamUse<'tcx>> {
        let mut found = DownstreamUse::default();
        if crate_type != ir::CrateType::Lib {
            return Ok(found);
        }
        // An excluded definition is unverified, but it runs and passes on
        // arguments like any other.
        let mut worklist: Vec<_> = self
            .items
            .values()
            .map(|(def, _)| *def)
            .filter(|&def| !has_one_instance_per_impl(tcx, def))
            .collect();
        let computes_types = computes_public_types(tcx);
        let is_public = |def: LocalDefId| {
            is_reachable(tcx, def)
                || is_drop_impl_item(tcx, def)
                || (computes_types && tcx.local_visibility(def).is_public())
        };
        let calls_impls = computes_types
            || calls_hidden_impls(tcx)
            || worklist.iter().any(|&def| is_public(def));
        worklist.retain(|&def| {
            is_public(def) || (calls_impls && is_called_through_trait(tcx, def))
        });
        let mut visited = HashSet::new();
        let mut mentions = Mentions::behind_impl_trait(tcx)?;
        loop {
            found.fixed.append(&mut mentions.pointees);
            for (def, args) in std::mem::take(&mut mentions.items) {
                let Some(local) = def.as_local() else { continue };
                let kind = tcx.def_kind(local);
                // Without parameters, the arguments of a closure in a generic
                // function select an instance of it.
                let is_closure_instance = kind == DefKind::Closure
                    && self.contains(local)
                    && !args.has_non_region_param();
                if matches!(kind, DefKind::Closure | DefKind::InlineConst) && !is_closure_instance
                {
                    // Its body is a part of the function that contains it.
                    worklist.push(local);
                } else if args.has_non_region_param() {
                    if !self.contains(local) {
                        continue;
                    }
                    if !has_one_instance_per_impl(tcx, local) {
                        worklist.push(local);
                    } else if is_const(tcx.def_kind(local)) && visited.insert(local) {
                        found.fixed.extend(pointees_of_inherited_const(tcx, local)?);
                    }
                } else if callable(kind) || is_closure_instance {
                    let env = TypingEnv::fully_monomorphized();
                    match ty::Instance::try_resolve(tcx, env, def, args) {
                        Ok(Some(instance)) => {
                            // Only the generic definitions need capturing.
                            if let ty::InstanceKind::Item(def) = instance.def
                                && def.as_local().is_some_and(|def| self.contains(def))
                            {
                                found.fixed.push(instance);
                            }
                        }
                        // Arguments without parameters select an instance.
                        Ok(None) | Err(_) => worklist.push(local),
                    }
                }
            }
            let Some(owner) = worklist.pop() else { return Ok(found) };
            if visited.insert(owner) {
                if self.contains(owner) {
                    found.open.insert(owner);
                }
                mentions.visit_item(owner)?;
            }
        }
    }

    /// What the census says about `def`, given the paths of its captured
    /// instances and the result of [`Self::downstream_use`], and whether they
    /// are all the instances of `def` and there is one. A constant needs none,
    /// because each body that reads it holds its value.
    pub(in crate::capture) fn coverage(
        tcx: TyCtxt<'_>,
        def: LocalDefId,
        mut instances: Vec<String>,
        downstream: &DownstreamUse<'_>,
    ) -> (ir::GenericCoverage, bool) {
        instances.sort();
        let instantiable_downstream = downstream.open.contains(&def);
        let is_complete =
            !instantiable_downstream && (is_const(tcx.def_kind(def)) || !instances.is_empty());
        (ir::GenericCoverage { instances, instantiable_downstream }, is_complete)
    }
}

/// Whether the last of `users` uses its own definition through others more
/// often than rustc allows: "Code that needs to instantiate the same function
/// recursively more than the recursion limit is assumed to be causing an
/// infinite expansion." Each entry has the index of the one that uses it.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L648-L679
fn is_endless(tcx: TyCtxt<'_>, users: &[(DefId, Option<usize>)]) -> bool {
    let Some(&(def, _)) = users.last() else { return false };
    let chain = std::iter::successors(Some(users.len() - 1), |&index| users[index].1);
    let depth = chain.skip(1).filter(|&index| users[index].0 == def).count();
    // "`drop_glue` creates tight monomorphization loops. Give it more margin."
    let depth = if tcx.is_lang_item(def, LangItem::DropGlue) { depth / 4 } else { depth };
    !tcx.recursion_limit().value_within_limit(depth)
}

/// Whether rustc's privacy pass finds `def` public: "either reexported, or
/// leaked through any kind of interface".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/privacy.rs
fn is_reachable(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.effective_visibilities(()).is_public_at_level(def, Level::Reachable)
}

/// Whether a downstream crate can call the methods of private impls although no
/// public item is generic. It can in two ways:
/// - It can call the methods of the bounds of a returned `impl Trait`, whatever
///   type is behind it. The same holds for the associated types of the
///   `impl Trait` and for what those methods return.
/// - A vtable that it creates for one of its types and a public trait has the
///   methods of the trait's private supertraits.
fn calls_hidden_impls(tcx: TyCtxt<'_>) -> bool {
    tcx.hir_crate_items(()).opaques().next().is_some()
        || tcx.iter_local_def_id().any(|def| {
            tcx.def_kind(def) == DefKind::Trait
                && is_reachable(tcx, def)
                && rustc_trait_selection::traits::supertrait_def_ids(tcx, def.to_def_id())
                    .any(|def| def.as_local().is_some_and(|def| !is_reachable(tcx, def)))
        })
}

/// Whether a public item gives downstream code types that rustc's privacy pass
/// does not find public, as in `pub field: <Private as Trait>::Type`.
///
/// The pass reads the types and bounds of an item as they are written. It finds
/// everything public that they name, unless that is private itself, and then
/// the impls of those types and traits. So the first type that it misses comes
/// from an item that names something private. If the private name is a part of
/// the type of an expression, or an argument of what the expression uses, then
/// rustc refuses the downstream crate: "Both explicitly written types and
/// inferred types of expressions and patterns are checked." rustc says nothing
/// if the name is only
/// - in an associated type, because rustc replaces that by its value; or
/// - in a bound, from which rustc can infer other types. For example, the `T`
///   of `fn f<T>() -> T where Private: Into<T>` is whatever the only such impl
///   of `Private` says.
///
/// Then a definition can count as unreachable only if it is private itself.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_privacy/src/lib.rs#L595-L650
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_privacy/src/lib.rs#L1122-L1155
fn computes_public_types(tcx: TyCtxt<'_>) -> bool {
    tcx.iter_local_def_id()
        .any(|def| is_reachable(tcx, def) && ComputedTypes(tcx).visit_interface(def).is_break())
}

/// Finds private names in associated types and bounds.
struct ComputedTypes<'tcx>(TyCtxt<'tcx>);

impl<'tcx> ComputedTypes<'tcx> {
    /// Visit the types and bounds in the declaration of `def`. Its parts, such
    /// as fields and associated items, have declarations of their own.
    fn visit_interface(&mut self, def: LocalDefId) -> ControlFlow<()> {
        let tcx = self.0;
        let kind = tcx.def_kind(def);
        if matches!(
            kind,
            DefKind::Fn
                | DefKind::AssocFn
                | DefKind::Const { .. }
                | DefKind::AssocConst { .. }
                | DefKind::TyAlias
                | DefKind::AssocTy
                | DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::Trait
                | DefKind::Impl { .. }
        ) {
            for param in &tcx.generics_of(def).own_params {
                if let Some(default) = param.default_value(tcx) {
                    default.instantiate_identity().skip_norm_wip().visit_with(self)?;
                }
            }
            PrivateNames(tcx).visit_predicates(tcx.explicit_predicates_of(def))?;
        }
        match kind {
            DefKind::Fn | DefKind::AssocFn => {
                tcx.fn_sig(def).instantiate_identity().skip_norm_wip().visit_with(self)
            }
            DefKind::Const { .. }
            | DefKind::AssocConst { .. }
            | DefKind::Static { .. }
            | DefKind::TyAlias
            | DefKind::Field
            | DefKind::Impl { of_trait: false } => self.visit_type_of(def),
            // The first argument of the trait is the type that has the impl.
            DefKind::Impl { of_trait: true } => {
                tcx.impl_trait_ref(def).instantiate_identity().skip_norm_wip().visit_with(self)
            }
            DefKind::AssocTy => {
                let item = tcx.associated_item(def);
                if item.container == ty::AssocContainer::Trait {
                    let bounds = tcx.explicit_item_bounds(def).skip_binder();
                    PrivateNames(tcx).visit_clauses(bounds)?;
                }
                if item.defaultness(tcx).has_value() {
                    self.visit_type_of(def)?;
                }
                ControlFlow::Continue(())
            }
            _ => ControlFlow::Continue(()),
        }
    }

    fn visit_type_of(&mut self, def: LocalDefId) -> ControlFlow<()> {
        self.0.type_of(def).instantiate_identity().skip_norm_wip().visit_with(self)
    }
}

impl<'tcx> ty::TypeVisitor<TyCtxt<'tcx>> for ComputedTypes<'tcx> {
    type Result = ControlFlow<()>;

    fn visit_ty(&mut self, ty: ty::Ty<'tcx>) -> Self::Result {
        // For an `impl Trait`, this visits the bounds.
        if let ty::Alias(_) = ty.kind() {
            PrivateNames(self.0).visit(ty)?;
        }
        ty.super_visit_with(self)
    }
}

/// Finds names that downstream crates cannot use.
struct PrivateNames<'tcx>(TyCtxt<'tcx>);

impl<'tcx> DefIdVisitor<'tcx> for PrivateNames<'tcx> {
    type Result = ControlFlow<()>;

    fn tcx(&self) -> TyCtxt<'tcx> {
        self.0
    }

    fn visit_def_id(&mut self, def: DefId, _: &str, _: &dyn std::fmt::Display) -> Self::Result {
        if self.0.visibility(def).is_public() {
            ControlFlow::Continue(())
        } else {
            ControlFlow::Break(())
        }
    }
}

/// Whether `def` belongs to an impl of `Drop`.
fn is_drop_impl_item(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.opt_local_parent(def).is_some_and(|parent| {
        tcx.def_kind(parent) == (DefKind::Impl { of_trait: true })
            && tcx.is_lang_item(tcx.impl_trait_id(parent), LangItem::Drop)
    })
}

/// Whether code that names neither the generic item `def` nor its trait may
/// call it: it is an item of a trait impl, or a trait provides it and a generic
/// impl may inherit it.
fn is_called_through_trait(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.opt_local_parent(def).is_some_and(|parent| match tcx.def_kind(parent) {
        DefKind::Impl { of_trait } => of_trait,
        DefKind::Trait => tcx
            .local_trait_impls(parent)
            .iter()
            .any(|&item| tcx.generics_of(item).requires_monomorphization(tcx)),
        _ => false,
    })
}

/// Whether the generic item `def` has only the instances of
/// [`inherited_methods`]: a trait provides it, its only parameters are those of
/// the trait, no downstream crate can implement the trait, because it cannot
/// name it, and no impl in this crate is generic.
fn has_one_instance_per_impl(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    let parent = tcx.local_parent(def);
    tcx.def_kind(parent) == DefKind::Trait
        && !tcx.generics_of(def).own_requires_monomorphization()
        && !tcx.effective_visibilities(()).is_exported(parent)
        && !is_called_through_trait(tcx, def)
}

/// What bodies and types name, including inside other types.
struct Mentions<'tcx> {
    tcx: TyCtxt<'tcx>,
    /// Functions and closures, and constants whose arguments depend on the
    /// parameters of a body, with their arguments.
    items: Vec<(DefId, ty::GenericArgsRef<'tcx>)>,
    /// The functions that the other constants point to.
    pointees: Vec<ty::Instance<'tcx>>,
    /// Why the value of one of those constants is unknown.
    error: Option<String>,
}

impl<'tcx> Mentions<'tcx> {
    /// What the types behind the `impl Trait`s of the crate name.
    ///
    /// A function of the crate can return another one by value, as such or
    /// inside a type like `Map`. rustc compiles that function where something
    /// calls it, so [`GenericIndex::used_instances`] does not find an instance
    /// that only downstream crates call. No other type of an item leads to it:
    /// "There is no syntax that directly refers to a function item type". An
    /// `impl Trait` with parameters belongs to a generic function, whose
    /// callers have the type behind it.
    /// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/types/function-item.md
    fn behind_impl_trait(tcx: TyCtxt<'tcx>) -> extract::Result<Self> {
        let mut mentions = Self { tcx, items: Vec::new(), pointees: Vec::new(), error: None };
        for def in tcx.hir_crate_items(()).opaques() {
            if tcx.generics_of(def).requires_monomorphization(tcx) {
                continue;
            }
            // This replaces an `impl Trait` inside the type, too.
            let env = TypingEnv::fully_monomorphized();
            let ty = tcx
                .try_normalize_erasing_regions(env, tcx.type_of(def).instantiate_identity())
                .map_err(|_| "failed to normalize the type behind an `impl Trait`".to_owned())?;
            mentions.visit_functions(ty);
        }
        Ok(mentions)
    }

    /// Add what the body of `owner` names, together with the fragments that
    /// rustc promotes out of it.
    fn visit_item(&mut self, owner: LocalDefId) -> extract::Result<()> {
        self.visit_body(self.tcx.instance_mir(ty::InstanceKind::Item(owner.to_def_id())));
        for promoted in self.tcx.promoted_mir(owner.to_def_id()) {
            self.visit_body(promoted);
        }
        self.error.take().map_or(Ok(()), Err)
    }

    fn visit_functions(&mut self, ty: ty::Ty<'tcx>) {
        for arg in ty.walk() {
            if let Some(ty) = arg.as_type()
                && let ty::FnDef(def, args)
                | ty::Closure(def, args)
                | ty::CoroutineClosure(def, args)
                | ty::Coroutine(def, args) = *ty.kind()
            {
                self.items.push((def, args));
            }
        }
    }
}

impl<'tcx> MirVisitor<'tcx> for Mentions<'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _: TyContext) {
        self.visit_functions(ty);
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, loc: mir::Location) {
        match constant.const_ {
            mir::Const::Unevaluated(constant, _) if constant.args.has_non_region_param() => {
                self.items.push((constant.def, constant.args));
            }
            mir::Const::Unevaluated(constant, _) => match pointees_of_const(self.tcx, constant) {
                Ok(found) => self.pointees.extend(found),
                Err(error) => self.error = Some(error),
            },
            mir::Const::Val(value, _) => self.pointees.extend(pointees(self.tcx, value)),
            // A constant argument, which has no pointer to a function: "The
            // only allowed types of const parameters are `u8`, `u16`, [...]
            // `char` and `bool`."
            // https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/items/generics.md
            mir::Const::Ty(..) => {}
        }
        self.super_const_operand(constant, loc);
    }
}

/// The functions that the value of `constant` points to. Any code that reads
/// the constant can call them.
fn pointees_of_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    constant: mir::UnevaluatedConst<'tcx>,
) -> extract::Result<Vec<ty::Instance<'tcx>>> {
    let env = TypingEnv::fully_monomorphized();
    match tcx.const_eval_resolve(env, constant, DUMMY_SP) {
        Ok(value) => Ok(pointees(tcx, value)),
        // "[T]he compilation is *guaranteed* to fail."
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/error.rs#L23-L25
        Err(ErrorHandled::Reported(..)) => Ok(Vec::new()),
        Err(ErrorHandled::TooGeneric(_)) => {
            let path = extract::canonical_def_path(tcx, constant.def);
            Err(format!("the value of the constant `{path}` is unknown"))
        }
    }
}

/// The functions that a constant of a trait points to in the impls that inherit
/// it, all of which fix its arguments (see [`has_one_instance_per_impl`]).
fn pointees_of_inherited_const(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> extract::Result<Vec<ty::Instance<'_>>> {
    let mut found = Vec::new();
    for &impl_def in tcx.local_trait_impls(tcx.local_parent(def)) {
        if let Some(trait_ref) = fixed_trait_ref(tcx, impl_def)?
            && let Some(args) = inherited_args(tcx, impl_def, trait_ref, def.to_def_id())
        {
            let constant = mir::UnevaluatedConst::new(def.to_def_id(), args);
            found.extend(pointees_of_const(tcx, constant)?);
        }
    }
    Ok(found)
}

/// The functions that `value` points to, directly or through other memory.
///
/// rustc compiles these for a body that reads the value (`collect_const_value`
/// and `collect_alloc`). It compiles every static of the crate, so
/// [`GenericIndex::used_instances`] finds what those point to.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1257-L1296
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1435-L1448
fn pointees<'tcx>(tcx: TyCtxt<'tcx>, value: mir::ConstValue) -> Vec<ty::Instance<'tcx>> {
    let mut queue = match value {
        mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) => vec![ptr.provenance.alloc_id()],
        mir::ConstValue::Indirect { alloc_id, .. } | mir::ConstValue::Slice { alloc_id, .. } => {
            vec![alloc_id]
        }
        mir::ConstValue::Scalar(Scalar::Int(_)) | mir::ConstValue::ZeroSized => return Vec::new(),
    };
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    while let Some(alloc) = queue.pop() {
        if !seen.insert(alloc) {
            continue;
        }
        match tcx.global_alloc(alloc) {
            GlobalAlloc::Memory(memory) => {
                let pointers = memory.inner().provenance().ptrs();
                queue.extend(pointers.values().map(|provenance| provenance.alloc_id()));
            }
            GlobalAlloc::Function { instance } => {
                if tcx.should_codegen_locally(instance) {
                    found.push(instance);
                }
            }
            GlobalAlloc::VTable(ty, traits) => {
                let principal = traits.principal();
                let principal = principal.map(|t| tcx.instantiate_bound_regions_with_erased(t));
                queue.push(tcx.vtable_allocation((ty, principal)));
            }
            GlobalAlloc::Static(_) | GlobalAlloc::TypeId { .. } => {}
        }
    }
    found
}
