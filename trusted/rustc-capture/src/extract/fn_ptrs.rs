// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Checks that a function pointer has the signature of its function, with its
//! lifetimes.
//!
//! The model has no lifetimes. It relies on the borrow checker: in a program
//! without raw pointers, no reference is used after the borrow that made it has
//! ended. A call through a function pointer can break this if the pointer
//! promises another lifetime than the function. There are three ways to get
//! one.
//!
//! The first needs no `unsafe`. A function may take for granted that the types
//! of its arguments are well-formed. With an argument `x: &'a &'b T`, that
//! means `'b: 'a`. A call makes sure of it (`type_check/mod.rs:815-831`):
//!
//! > // IMPORTANT: We have to prove well formed for the function signature
//! > // before we normalize it
//!
//! But the type of a function pointer does not record such a bound. Another
//! type for the same pointer can have other lifetimes, for which a call proves
//! less. `rustc` does not see that (rust-lang/rust#25860), and says so where it
//! converts a function to a pointer (`type_check/mod.rs:1060-1063`):
//!
//! > // HACK: This shouldn't be necessary... We can remove this when we
//! > // actually get binders with where clauses, then elaborate implied bounds
//! > // into that binder, and implement a higher-ranked subtyping algorithm
//! > // that actually respects these implied bounds.
//!
//! [`refuse_lost_bounds`] is for these.
//!
//! A bound can also be lost without another type, if a function or closure is a
//! value that other code calls through a parameter `F: Fn(..)`. That code knows
//! only the normalized types of the arguments and the result, and what `rustc`
//! proves there is that the types of the arguments are well-formed. But the
//! function takes more for granted
//! (`type_check/free_region_relations.rs:226-231`):
//!
//! > // For each of the input/output types:
//! > // - Normalize the type. This will create some region
//! > //   constraints, which we buffer up because we are
//! > //   not ready to process them yet.
//! > // - Then compute the implied bounds. This will adjust
//! > //   the `region_bound_pairs` and so forth.
//!
//! So there are three places where a bound can hide:
//!
//! - In an associated type. An argument of type `<&'a &'b T as Deref>::Target`
//!   implies `'b: 'a`, but its normalized type is `&'b T`.
//! - In the type of the result, for example `PhantomData<&'static &'b ()>`. The
//!   caller may know that only as an associated type of the callee, whose
//!   normalized form nothing proves well-formed.
//! - In the lifetimes that the caller gives the function where it names it.
//!   There `rustc` proves the where-clauses of the function, and not the bounds
//!   that its types imply.
//!
//! So a function is a value only if its where-clauses and the normalized types
//! of its arguments imply every bound that it takes for granted
//! ([`refuse_hidden_bounds`]). A closure has only the types of its arguments
//! and the function around it to show them
//! ([`refuse_hidden_bounds_of_closure`]).
//!
//! The other two ways are a constant, whose initializer capture does not read
//! ([`refuse_constant_of_other_sig`]), and a `transmute`
//! ([`refuse_transmuted_lifetimes`]). In the default profile, no other
//! operation gives a function pointer another type: a body that has raw
//! pointers may not also have references or return a function pointer.
//!
//! These checks do not make up for every defect of `rustc`. A method of an
//! `impl` also takes for granted what the types of the `impl` imply, and
//! generic code can call it for a type that nothing proved well-formed. `rustc`
//! proves nothing of a type that has the lifetime of a `for<..>` around it
//! (`rustc_trait_selection/src/traits/wf.rs:607`):
//!
//! > .filter(|pred| !pred.has_escaping_bound_vars())
//!
//! So generic code can get a type such as `&'static &'b ()` for every `'b`, as
//! an associated type of `dyn for<'b> Out<'b, O = &'static &'b ()>`, of
//! `for<'b> fn(&'b ()) -> &'static &'b ()`, or of a bound `F: for<'z> ..`. This
//! needs no function that is a value, and capture does not refuse it. Nor does
//! it refuse rust-lang/rust#84591. The receipts say so.
//!
//! A method can also take a bound from a type as it is written that its callers
//! never prove, because they see the normalized type. With
//! `struct Guard<V: 'static>` and `impl<V> Id for Guard<V> { type X = u8; }`,
//! a method of `impl<V> Ext<V> for <Guard<V> as Id>::X` that takes `&self`
//! relies on `V: 'static`, and a call `0u8.ext(v)` proves only that `&u8` is
//! well-formed. Capture does not refuse this either.
//!
//! The files without another path are in `compiler/rustc_borrowck/src`, the
//! other one is in `compiler`, `rust-lang/rust`
//! `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

use std::collections::HashSet;

use rustc_data_structures::fx::FxHashSet;
use rustc_infer::infer::{
    SubregionOrigin, TyCtxtInferExt, outlives::env::OutlivesEnvironment,
    resolve::OpportunisticRegionResolver,
};
use rustc_middle::{
    mir,
    traits::{ObligationCause, query::OutlivesBound},
    ty::{self, TyCtxt, TypeFoldable, TypeVisitable, TypeVisitableExt, TypingEnv},
};
use rustc_span::{DUMMY_SP, def_id::DefId};
use rustc_trait_selection::traits::{
    ObligationCtxt, query::type_op::implied_outlives_bounds::compute_implied_outlives_bounds_inner,
};

use super::Result;

/// Whether `value` has a lifetime that is not known: neither `'static` nor
/// bound in `value`. MIR has only erased lifetimes, which
/// `any_free_region_meets` does not see.
fn has_unknown_lifetime<'tcx>(tcx: TyCtxt<'tcx>, value: impl TypeVisitable<TyCtxt<'tcx>>) -> bool {
    value.has_erased_regions() || tcx.any_free_region_meets(&value, |region| !region.is_static())
}

/// Whether `sig` has a lifetime that a call chooses, or one that is not known.
pub(crate) fn has_lifetime_to_choose<'tcx>(tcx: TyCtxt<'tcx>, sig: ty::PolyFnSig<'tcx>) -> bool {
    sig.has_bound_regions() || has_unknown_lifetime(tcx, sig)
}

/// The arguments and the result of `sig`, with names for the lifetimes that it
/// binds which only depend on where they are. Other lifetimes are erased.
fn shape<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    sig: ty::Unnormalized<'tcx, ty::PolyFnSig<'tcx>>,
) -> Result<ty::Binder<'tcx, &'tcx ty::List<ty::Ty<'tcx>>>> {
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, sig)
        .map_err(|_| format!("the signature `{sig:?}` does not normalize"))?;
    Ok(tcx.anonymize_bound_vars(sig.map_bound(|sig| sig.inputs_and_output)))
}

/// The bounds that the borrow checker takes for granted in a body because
/// `tys`, which are types in its signature, are well-formed. It computes them
/// in the same way, and like it skips the ones with placeholders
/// (`type_check/free_region_relations.rs:390-393`).
fn implied_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    tys: impl IntoIterator<Item = ty::Ty<'tcx>>,
) -> Option<Vec<OutlivesBound<'tcx>>> {
    let mut implied = Vec::new();
    for ty in tys {
        let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
        let ocx = ObligationCtxt::new(&infcx);
        let bounds =
            compute_implied_outlives_bounds_inner(&ocx, param_env, ty, DUMMY_SP, false).ok()?;
        for bound in bounds.fold_with(&mut OpportunisticRegionResolver::new(&infcx)) {
            if bound.has_infer() {
                return None;
            }
            if !bound.has_placeholders() {
                implied.push(bound);
            }
        }
    }
    Some(implied)
}

/// Whether the bounds `wanted` follow from `known` and the where-clauses of
/// `env`.
fn follow<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    known: Vec<OutlivesBound<'tcx>>,
    wanted: &[OutlivesBound<'tcx>],
) -> bool {
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
    let cause = ObligationCause::dummy();
    for &bound in wanted {
        match bound {
            OutlivesBound::RegionSubRegion(shorter, longer) => infcx.sub_regions(
                SubregionOrigin::RelateRegionParamBound(DUMMY_SP, None),
                shorter,
                longer,
                ty::VisibleForLeakCheck::Yes,
            ),
            OutlivesBound::RegionSubParam(shorter, param) => {
                infcx.register_type_outlives_constraint(param.to_ty(tcx), shorter, &cause);
            }
            OutlivesBound::RegionSubAlias(shorter, alias) => {
                infcx.register_type_outlives_constraint(alias.to_ty(tcx), shorter, &cause);
            }
        }
    }
    let clauses = param_env.caller_bounds().iter();
    let clauses = clauses.filter_map(|clause| clause.as_type_outlives_clause()).collect();
    let known = OutlivesEnvironment::from_normalized_bounds(
        param_env,
        clauses,
        known,
        FxHashSet::default(),
    );
    infcx.resolve_regions_with_normalize(&known, |clause, _| Ok(clause), DUMMY_SP).is_empty()
}

/// A function or closure with its signature as the borrow checker sees it.
///
/// Each type argument without a lifetime is filled in. MIR does not tell the
/// lifetimes of the other ones, so these stay parameters.
struct Callee<'tcx> {
    /// The lifetimes that each call chooses have this scope.
    def: DefId,
    env: TypingEnv<'tcx>,
    inputs: Vec<ty::Ty<'tcx>>,
    output: ty::Ty<'tcx>,
    /// The types in the header of the impl around it.
    header: Vec<ty::Ty<'tcx>>,
}

/// `args` without the arguments that have a lifetime. Their places have the
/// parameters of `def`.
fn args_without_lifetimes<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> ty::GenericArgsRef<'tcx> {
    ty::GenericArgs::for_item(tcx, def, |param, _| {
        let arg = args[param.index as usize];
        if arg.has_erased_regions() || arg.has_free_regions() {
            tcx.mk_param_from_def(param)
        } else {
            arg
        }
    })
}

fn env_of<'tcx>(tcx: TyCtxt<'tcx>, def: DefId, args: ty::GenericArgsRef<'tcx>) -> TypingEnv<'tcx> {
    ty::EarlyBinder::bind(TypingEnv::post_analysis(tcx, def)).instantiate(tcx, args).skip_norm_wip()
}

impl<'tcx> Callee<'tcx> {
    fn function(tcx: TyCtxt<'tcx>, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Self {
        let args = args_without_lifetimes(tcx, def, args);
        let sig = tcx.fn_sig(def).instantiate(tcx, args).skip_norm_wip();
        let sig = tcx.liberate_late_bound_regions(def, sig);
        let header = match tcx.impl_of_assoc(def) {
            Some(of) => match tcx.impl_opt_trait_ref(of) {
                Some(header) => {
                    header.instantiate(tcx, args).skip_norm_wip().args.types().collect()
                }
                None => vec![tcx.type_of(of).instantiate(tcx, args).skip_norm_wip()],
            },
            None => vec![],
        };
        let env = env_of(tcx, def, args);
        Self { def, env, inputs: sig.inputs().to_vec(), output: sig.output(), header }
    }

    /// The lifetimes around a closure are not known, because MIR has erased
    /// them. So each place where the signature has one of these gets a name of
    /// its own.
    fn closure(tcx: TyCtxt<'tcx>, def: DefId, args: ty::GenericArgsRef<'tcx>) -> Option<Self> {
        let args = args_without_lifetimes(tcx, def, args);
        let ty::Closure(_, params) =
            *tcx.type_of(def).instantiate(tcx, args).skip_norm_wip().kind()
        else {
            return None;
        };
        let sig = tcx.liberate_late_bound_regions(def, params.as_closure().sig());
        let mut names = 0..;
        let around = tcx.typeck_root_def_id(def);
        let sig = ty::fold_regions(tcx, sig, |region, _| match region.kind() {
            ty::ReLateParam(param) if param.scope == def => region,
            ty::ReStatic => region,
            _ => {
                let name = ty::LateParamRegionKind::Anon(names.next().expect("endless"));
                ty::Region::new_late_param(tcx, around, name)
            }
        });
        let env = env_of(tcx, def, args);
        Some(Self { def, env, inputs: sig.inputs().to_vec(), output: sig.output(), header: vec![] })
    }

    /// Whether `bound` is between two lifetimes that each call chooses.
    fn is_of_call(&self, bound: &OutlivesBound<'tcx>) -> bool {
        let chosen = |region: ty::Region<'tcx>| match region.kind() {
            ty::ReLateParam(param) => param.scope == self.def,
            _ => false,
        };
        match *bound {
            OutlivesBound::RegionSubRegion(shorter, longer) => chosen(shorter) && chosen(longer),
            OutlivesBound::RegionSubParam(..) | OutlivesBound::RegionSubAlias(..) => false,
        }
    }

    /// Every bound that it takes for granted, and maybe more: the type
    /// arguments that are filled in can make a type imply a bound that the
    /// borrow checker, which sees parameters in their places, does not take
    /// from it. So these are bounds to prove, never bounds to rely on.
    fn bounds(&self, tcx: TyCtxt<'tcx>) -> Option<Vec<OutlivesBound<'tcx>>> {
        let written = self.inputs.iter().chain([&self.output]).chain(&self.header).copied();
        let normalized = self.normalize(tcx, written.clone())?;
        implied_bounds(tcx, self.env, written.chain(normalized))
    }

    /// The bounds that the normalized types of its arguments imply. One that
    /// still has an associated type, such as `&'a T::Item`, counts as one that
    /// implies nothing, because it may normalize further with the type
    /// arguments of the caller.
    fn shown_bounds(&self, tcx: TyCtxt<'tcx>) -> Option<Vec<OutlivesBound<'tcx>>> {
        let inputs = self.normalize(tcx, self.inputs.iter().copied())?;
        implied_bounds(tcx, self.env, inputs.into_iter().filter(|ty| !ty.has_aliases()))
    }

    fn normalize(
        &self,
        tcx: TyCtxt<'tcx>,
        tys: impl Iterator<Item = ty::Ty<'tcx>>,
    ) -> Option<Vec<ty::Ty<'tcx>>> {
        let mut normalized = Vec::new();
        for ty in tys {
            let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(self.env);
            let ty = ObligationCtxt::new(&infcx)
                .deeply_normalize(
                    &ObligationCause::dummy(),
                    param_env,
                    ty::Unnormalized::new_wip(ty),
                )
                .ok()?
                .fold_with(&mut OpportunisticRegionResolver::new(&infcx));
            if ty.has_infer() {
                return None;
            }
            normalized.push(ty);
        }
        Some(normalized)
    }
}

fn unknown_bounds(tcx: TyCtxt<'_>, def: DefId) -> String {
    format!("cannot tell which bounds `{}` takes for granted", tcx.def_path_str(def))
}

/// Refuses the function `def::<args>` as a value if it takes a bound for
/// granted that a call through the value does not prove.
pub(super) fn refuse_hidden_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<()> {
    let callee = Callee::function(tcx, def, args);
    let unknown = || unknown_bounds(tcx, def);
    let bounds = callee.bounds(tcx).ok_or_else(unknown)?;
    let shown = callee.shown_bounds(tcx).ok_or_else(unknown)?;
    if !follow(tcx, callee.env, shown, &bounds) {
        return Err(format!(
            "`{}` as a value is unsupported: its signature implies that one lifetime is as long \
             as another, and a call through a value does not check that",
            tcx.def_path_str_with_args(def, args)
        ));
    }
    Ok(())
}

/// Bounds on type parameters that the function around the closure `def` takes
/// for granted, so that they hold where the closure runs. This is only a part
/// of them, and each one is a bound that whoever names that function has to
/// prove.
///
/// The borrow checker takes the bounds of a body from the types of its
/// signature (`type_check/free_region_relations.rs:239-240`: "We add implied
/// bounds from both the unnormalized and normalized ty.") and from the
/// normalized types in the header of the impl around it (`:311`: "We currently
/// add implied bounds from the normalized ty only."). It checks the body once,
/// for every type argument. So this function reads those types with the type
/// parameters of the function in place, and does not normalize them. It skips a
/// type that has an associated or an opaque type: such a type may imply a bound
/// in capture that the borrow checker never saw, because capture can tell more
/// of what it stands for.
///
/// Only bounds about `'static` count. The lifetimes around a closure are
/// erased, so a bound on another lifetime cannot be matched with a lifetime in
/// the signature of the closure.
fn bounds_around_closure<'tcx>(tcx: TyCtxt<'tcx>, def: DefId) -> Option<Vec<OutlivesBound<'tcx>>> {
    let around = tcx.typeck_root_def_id(def);
    if !tcx.def_kind(around).is_fn_like() {
        return Some(vec![]);
    }
    let callee = Callee::function(tcx, around, ty::GenericArgs::identity_for_item(tcx, around));
    let written = callee.inputs.iter().chain([&callee.output]).chain(&callee.header).copied();
    let mut bounds = implied_bounds(tcx, callee.env, written.filter(|ty| !ty.has_aliases()))?;
    bounds.retain(|bound| match bound {
        OutlivesBound::RegionSubParam(shorter, _) => shorter.is_static(),
        OutlivesBound::RegionSubRegion(..) | OutlivesBound::RegionSubAlias(..) => false,
    });
    Some(bounds)
}

/// Refuses the closure `def::<args>` if it takes a bound for granted that a
/// call does not prove. That can only be one of its result.
///
/// Such a bound can be on a type parameter of the function around the closure,
/// as in a closure of `impl<V> Tree<V>` with the result `Guard<'static, V>`. It
/// is harmless if the borrow checker takes it for granted in that function too,
/// for example because `Tree<V>` has the where-clause `V: 'static`
/// ([`bounds_around_closure`]). The closure then relies on nothing that the
/// function around it could not rely on without a closure.
///
/// The bound can be about lifetimes that are around the closure and not chosen
/// by each call. In a function with a lifetime `'s`, nothing proves the bound
/// that `PhantomData<&'static &'s ()>` implies if it is the result of a closure
/// and the code that calls the closure knows it as an associated type.
///
/// MIR does not tell which of these lifetimes are the same. So this also
/// refuses a harmless closure whose result implies a bound on one of them, even
/// if an argument has the same type as the result.
pub(super) fn refuse_hidden_bounds_of_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<()> {
    let unknown = || unknown_bounds(tcx, def);
    let callee = Callee::closure(tcx, def, args).ok_or_else(unknown)?;
    let bounds = callee.bounds(tcx).ok_or_else(unknown)?;
    let mut shown = callee.shown_bounds(tcx).ok_or_else(unknown)?;
    shown.extend(bounds_around_closure(tcx, def).ok_or_else(unknown)?);
    if !follow(tcx, callee.env, shown, &bounds) {
        return Err(format!(
            "closure `{}` is unsupported: the type of its result implies that one lifetime is as \
             long as another, and a call does not check that",
            tcx.def_path_str(def)
        ));
    }
    Ok(())
}

/// Whether every call through a pointer to the function `def::<args>` proves
/// each bound that the function takes for granted, or the program does where it
/// names the function. `same_shape` is whether the type of the pointer binds
/// the same lifetimes as the function in the same places.
///
/// For the other lifetimes, the type of the pointer can have any. MIR has
/// erased these, including `'static`. Nor does it show a later conversion that
/// changes them, whereas capture refuses one to a type of another shape
/// (`mir::CastKind::Subtype`). So a call proves no bound on them.
///
/// `rustc` proves the where-clauses of the function where the program names it.
/// It does not prove every other bound at the conversion, although it checks
/// there that the signature is well-formed. This leaves out each part of a type
/// with a lifetime that the signature binds
/// (`compiler/rustc_trait_selection/src/traits/wf.rs:600-607`).
fn pointer_keeps_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    same_shape: bool,
) -> Result<bool> {
    let callee = Callee::function(tcx, def, args);
    let unknown = || unknown_bounds(tcx, def);
    let bounds = callee.bounds(tcx).ok_or_else(unknown)?;
    let mut shown = callee.shown_bounds(tcx).ok_or_else(unknown)?;
    shown.retain(|bound| same_shape && callee.is_of_call(bound));
    Ok(follow(tcx, callee.env, shown, &bounds))
}

/// Refuses to convert the function `def::<args>` to a pointer of type `target`
/// if the pointer can lose a bound that the function takes for granted
/// ([`pointer_keeps_bounds`]).
pub(super) fn refuse_lost_bounds<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    target: ty::Ty<'tcx>,
) -> Result<()> {
    let sig = tcx.fn_sig(def).instantiate(tcx, args);
    let of_target = ty::Unnormalized::new(target.fn_sig(tcx));
    let same_shape = shape(tcx, typing_env, sig)? == shape(tcx, typing_env, of_target)?;
    if !pointer_keeps_bounds(tcx, def, args, same_shape)? {
        return Err(format!(
            "converting `{}` to `{target}` is unsupported: its signature implies that one \
             lifetime is as long as another, and a call through this pointer does not check that",
            tcx.def_path_str_with_args(def, args)
        ));
    }
    Ok(())
}

/// Refuses a constant function pointer to `instance` if its type `fn_ptr` does
/// not show that it has the same signature. A `const` can make one with
/// `transmute`, and `rustc` only checks that it has a function behind it
/// (`compiler/rustc_const_eval/src/interpret/validity.rs:949`):
///
/// > // If we check references recursively, also check that this points to a
/// > // function.
///
/// A pointer to an `unsafe fn` can also point to a safe function.
///
/// Each lifetime that the function binds must also be bound in the type of the
/// constant. The others are erased in MIR. They are the same if the function
/// only has `'static`, and so has the constant because its `args` have no
/// lifetime. But the program can convert the constant to a type with a shorter
/// one, as it can a function ([`pointer_keeps_bounds`]).
pub(crate) fn refuse_constant_of_other_sig<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    instance: ty::Instance<'tcx>,
    constant: mir::Const<'tcx>,
) -> Result<()> {
    let fn_ptr = constant.ty();
    let of_ptr = fn_ptr.fn_sig(tcx);
    let of_fn = tcx.fn_sig(instance.def_id()).instantiate(tcx, instance.args);
    let is_static = match constant {
        mir::Const::Unevaluated(uneval, _) => {
            !uneval.args.has_free_regions() && !uneval.args.has_erased_regions()
        }
        _ => false,
    };
    let sig = of_fn.skip_norm_wip();
    if shape(tcx, typing_env, ty::Unnormalized::new(of_ptr))? != shape(tcx, typing_env, of_fn)?
        || of_ptr.abi() != sig.abi()
        || of_ptr.c_variadic() != sig.c_variadic()
        || of_ptr.safety().is_safe() && !sig.safety().is_safe()
        || has_unknown_lifetime(tcx, sig)
        || !is_static && has_unknown_lifetime(tcx, of_ptr)
    {
        return Err(format!(
            "constant of type `{fn_ptr}` that may point to a function with another signature \
             (`{instance}`) is unsupported"
        ));
    }
    if !pointer_keeps_bounds(tcx, instance.def_id(), instance.args, true)? {
        return Err(format!(
            "constant of type `{fn_ptr}` is unsupported: the signature of its function \
             `{instance}` implies that one lifetime is as long as another, and a call through this \
             pointer does not check that"
        ));
    }
    Ok(())
}

/// Refuses a `transmute` to `target` if it can change a lifetime in the
/// signature of a function that a value of `target` leads to. MIR has only
/// erased lifetimes, so each one that is not bound in the type of a function
/// pointer can be another one. No `transmute` changes the type of a function
/// pointer otherwise (`ir::rvalues::refuse_made_fn_ptr`).
pub(super) fn refuse_transmuted_lifetimes<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    target: ty::Ty<'tcx>,
) -> Result<()> {
    let (mut seen, mut rest) = (HashSet::new(), vec![target]);
    while let Some(ty) = rest.pop() {
        if !has_unknown_lifetime(tcx, ty) || !seen.insert(ty) {
            continue;
        }
        match *ty.kind() {
            ty::Ref(_, to, _) | ty::RawPtr(to, _) | ty::Array(to, _) | ty::Slice(to) => {
                rest.push(to);
            }
            ty::Tuple(fields) => rest.extend(fields),
            ty::Adt(adt, args) => {
                for field in adt.all_fields() {
                    let field = tcx
                        .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                        .map_err(|_| format!("a field of `{ty}` does not normalize"))?;
                    rest.push(field);
                }
            }
            _ => {
                return Err(format!(
                    "`transmute` to `{target}` is unsupported: `{ty}` can then promise lifetimes \
                     that its function does not have"
                ));
            }
        }
    }
    Ok(())
}
