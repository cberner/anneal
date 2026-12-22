// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! What the conversion ops share: recognition of `core::convert` trait calls,
//! and verification that the impls they run are sysroot `core` code.

use rustc_abi::ExternAbi;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::types::int_ty;
use crate::extract::{Result, codegen_attrs_for_def};
use crate::ir::IntTy;

use super::{check_call_source, is_arg_local_operand, sysroot_core_crate};

/// The trait pair that a conversion call goes through.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConversionKind {
    /// `From::from`, or `Into::into`, which forwards to it.
    Lossless,
    /// `TryFrom::try_from`, or `TryInto::try_into`, which forwards to it.
    Checked,
}

/// A call of a `core::convert` trait method, as a conversion of `src` into
/// `dst`.
pub(super) struct ConversionCall<'tcx> {
    pub(super) src: ty::Ty<'tcx>,
    pub(super) dst: ty::Ty<'tcx>,
    kind: ConversionKind,
    /// `From` or `TryFrom`.
    from_trait: DefId,
    /// `Into` or `TryInto`, when the call names that trait.
    via_into: Option<DefId>,
    /// The called trait method and its generic arguments, `[Self, T]`.
    method: DefId,
    method_args: ty::GenericArgsRef<'tcx>,
}

impl<'tcx> ConversionCall<'tcx> {
    /// Read `def_id` with `fn_args` as a call of a method of the `kind`
    /// traits. Both traits are found by language or diagnostic item and must
    /// be in the authenticated sysroot `core`.
    pub(super) fn recognize(
        tcx: TyCtxt<'tcx>,
        kind: ConversionKind,
        def_id: DefId,
        fn_args: ty::GenericArgsRef<'tcx>,
    ) -> Option<Self> {
        let core_crate = sysroot_core_crate(tcx)?;
        let (from_trait, into_trait) = match kind {
            ConversionKind::Lossless => {
                (tcx.lang_items().from_trait()?, tcx.get_diagnostic_item(rustc_span::sym::Into)?)
            }
            ConversionKind::Checked => (
                tcx.get_diagnostic_item(rustc_span::sym::TryFrom)?,
                tcx.get_diagnostic_item(rustc_span::sym::TryInto)?,
            ),
        };
        if from_trait.krate != core_crate || into_trait.krate != core_crate {
            return None;
        }
        let called_trait = tcx.trait_of_assoc(def_id)?;
        let via_into = (called_trait == into_trait).then_some(into_trait);
        if via_into.is_none() && called_trait != from_trait {
            return None;
        }
        // Each trait method takes `[Self, T]` and no other generic argument.
        let [self_arg, param_arg] = fn_args.as_slice() else { return None };
        let (self_ty, param_ty) = (self_arg.as_type()?, param_arg.as_type()?);
        // `<dst as From<src>>::from` and `<src as Into<dst>>::into`.
        let (src, dst) = if via_into.is_some() { (self_ty, param_ty) } else { (param_ty, self_ty) };
        Some(Self { src, dst, kind, from_trait, via_into, method: def_id, method_args: fn_args })
    }

    /// The name of the `From` or `TryFrom` method in errors.
    pub(super) fn context(&self) -> &'static str {
        match self.kind {
            ConversionKind::Lossless => "core::convert::From::from",
            ConversionKind::Checked => "core::convert::TryFrom::try_from",
        }
    }

    /// Resolve the `core` impl method that converts `src` into `dst`. An
    /// `Into` or `TryInto` call must first resolve to the blanket impl whose
    /// body forwards to that method ([`verify_sysroot_blanket_forwarding`]).
    pub(super) fn resolve_impl(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> Result<ty::Instance<'tcx>> {
        let from_args = tcx.mk_args(&[self.dst.into(), self.src.into()]);
        let from_method = if let Some(into_trait) = self.via_into {
            verify_sysroot_blanket_forwarding(
                tcx,
                typing_env,
                match self.kind {
                    ConversionKind::Lossless => "core::convert::Into::into",
                    ConversionKind::Checked => "core::convert::TryInto::try_into",
                },
                // Only the `Into` blanket impl is `#[track_caller]`. The
                // caller location is an implicit ABI parameter that only a
                // `caller_location` call can read, and the verified body
                // contains none.
                self.kind == ConversionKind::Lossless,
                (self.method, self.method_args, into_trait),
                (self.from_trait, from_args),
            )?
        } else {
            self.method
        };
        resolve_sysroot_impl(
            tcx,
            typing_env,
            self.context(),
            false,
            (from_method, from_args, self.from_trait),
        )
    }

    /// Resolve the conversion of the integer `src` as [`Self::resolve_impl`]
    /// does, require a non-generic `fn(src) -> _`, and return its MIR and
    /// normalized return type.
    pub(super) fn resolve_int_impl(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        src: IntTy,
    ) -> Result<(&'tcx mir::Body<'tcx>, ty::Ty<'tcx>)> {
        let context = self.context();
        let inst = self.resolve_impl(tcx, typing_env)?;
        let method = inst.def_id();
        if tcx.generics_of(method).count() != 0
            || !tcx.predicates_of(method).predicates.is_empty()
            || !inst.args.is_empty()
        {
            return Err(format!(
                "{context}: generic impl `{}` is unsupported",
                tcx.def_path_str(method)
            ));
        }
        let sig = tcx.fn_sig(method).instantiate_identity().skip_binder();
        let output = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(sig.output()))
            .map_err(|_| format!("{context}: unnormalizable return type {:?}", sig.output()))?;
        let body = unary_body(tcx, context, method)?;
        if sig.abi() != ExternAbi::Rust
            || sig.c_variadic()
            || sig.inputs().len() != 1
            || int_ty(sig.inputs()[0]) != Ok(src)
            || int_ty(body.local_decls[mir::Local::from_usize(1)].ty) != Ok(src)
            || body.local_decls[mir::RETURN_PLACE].ty != output
        {
            return Err(format!(
                "{context}: signature or sysroot MIR of `{}` disagrees with ({src:?}) -> {output:?}",
                tcx.def_path_str(method)
            ));
        }
        Ok((body, output))
    }
}

/// Resolve a call of the trait method `method` with `method_args` to the
/// method of a sysroot `core` impl of `trait_did`. `context` names the call in
/// errors, and `admit_track_caller` says whether the impl may be
/// `#[track_caller]`.
fn resolve_sysroot_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    context: &str,
    admit_track_caller: bool,
    (method, method_args, trait_did): (DefId, ty::GenericArgsRef<'tcx>, DefId),
) -> Result<ty::Instance<'tcx>> {
    let inst = ty::Instance::try_resolve(tcx, typing_env, method, method_args)
        .map_err(|err| format!("{context}: failed to resolve impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable impl"))?;
    let ty::InstanceKind::Item(impl_method) = inst.def else {
        return Err(format!("{context}: unexpected non-item instance {:?}", inst.def));
    };
    if Some(impl_method.krate) != sysroot_core_crate(tcx) {
        return Err(format!(
            "{context}: non-core impl `{}` is unsupported",
            tcx.def_path_str(impl_method)
        ));
    }
    // A provided method has no parent impl, so it is refused here too.
    if tcx.trait_of_assoc(method) != Some(trait_did)
        || tcx.associated_item(impl_method).trait_item_def_id() != Some(method)
        || !tcx.impl_of_assoc(impl_method).is_some_and(|impl_did| {
            tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id == trait_did
        })
        || tcx.intrinsic(impl_method).is_some()
    {
        return Err(format!(
            "{context}: `{}` does not implement the called trait",
            tcx.def_path_str(impl_method)
        ));
    }
    codegen_attrs_for_def(tcx, impl_method, admit_track_caller)?;
    Ok(inst)
}

/// The sysroot MIR of the one-argument function `method`.
fn unary_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    context: &str,
    method: DefId,
) -> Result<&'tcx mir::Body<'tcx>> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method));
    if body.arg_count != 1
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.local_decls.len() < 2
    {
        return Err(format!(
            "{context}: sysroot MIR of `{}` is not a plain one-argument body",
            tcx.def_path_str(method)
        ));
    }
    Ok(body)
}

/// Verify that a call of a one-argument conversion trait method (`method`
/// with `method_args`, of `blanket_trait`) resolves to a sysroot `core` impl
/// whose `instance_mir` is exactly one call of a `target_trait` method with
/// `_1` into `_0`, followed by `return`. Return that method after checking
/// that the impl calls it with `expected_target_args`. `context` names the
/// call in errors, and `admit_track_caller` says whether the impl may be
/// `#[track_caller]`.
///
/// This is the shape of the blanket impls `impl<T, U> Into<U> for T` (which
/// forwards to `U::from`) and `impl<T, U> TryInto<U> for T` (which forwards
/// to `U::try_from`).
///
/// `library/core/src/convert/mod.rs:764-780`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > // From implies Into
/// > #[stable(feature = "rust1", since = "1.0.0")]
/// > #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
/// > impl<T, U> const Into<U> for T
/// > where
/// >     U: [const] From<T>,
/// > {
/// >     /// Calls `U::from(self)`.
/// >     ///
/// >     /// That is, this conversion is whatever the implementation of
/// >     /// <code>[From]&lt;T&gt; for U</code> chooses to do.
/// >     #[inline]
/// >     #[track_caller]
/// >     fn into(self) -> U {
/// >         U::from(self)
/// >     }
/// > }
fn verify_sysroot_blanket_forwarding<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    context: &str,
    admit_track_caller: bool,
    (method, method_args, blanket_trait): (DefId, ty::GenericArgsRef<'tcx>, DefId),
    (target_trait, expected_target_args): (DefId, ty::GenericArgsRef<'tcx>),
) -> Result<DefId> {
    let inst = resolve_sysroot_impl(
        tcx,
        typing_env,
        context,
        admit_track_caller,
        (method, method_args, blanket_trait),
    )?;
    let body = unary_body(tcx, context, inst.def_id())?;
    if body.basic_blocks.len() != 2 {
        return Err(format!("{context}: unexpected forwarding MIR shape"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: forwarding entry block is cleanup"));
    }
    if let Some(stmt) = entry_bb.statements.iter().find(|s| !is_forwarding_noop_stmt(&s.kind)) {
        return Err(format!("{context}: unexpected forwarding statement {:?}", stmt.kind));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing forwarding terminator"));
    };
    let mir::TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(ret_bb_idx),
        unwind,
        call_source,
        ..
    } = &term.kind
    else {
        return Err(format!("{context}: expected forwarding Call terminator, got {:?}", term.kind));
    };
    check_call_source(*call_source)?;
    if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
        return Err(format!("{context}: unexpected cleanup unwind in forwarding impl"));
    }
    if !destination.projection.is_empty() || destination.local != mir::RETURN_PLACE {
        return Err(format!("{context}: forwarding Call destination is not _0"));
    }
    if args.len() != 1 || !is_arg_local_operand(&args[0].node, 1) {
        return Err(format!("{context}: forwarding Call argument is not _1"));
    }
    let mir::Operand::Constant(const_op) = func else {
        return Err(format!("{context}: indirect call in forwarding impl"));
    };
    let ty::FnDef(inner_fn_did, inner_poly_args) = *const_op.const_.ty().kind() else {
        return Err(format!("{context}: non-FnDef call in forwarding impl"));
    };
    if tcx.trait_of_assoc(inner_fn_did) != Some(target_trait) {
        return Err(format!(
            "{context}: forwarding impl calls unexpected def `{}`",
            tcx.def_path_str(inner_fn_did)
        ));
    }
    let ret_bb = &body.basic_blocks[*ret_bb_idx];
    if *ret_bb_idx == mir::START_BLOCK || ret_bb.is_cleanup {
        return Err(format!("{context}: unexpected forwarding return block"));
    }
    if let Some(stmt) = ret_bb.statements.iter().find(|s| !is_forwarding_noop_stmt(&s.kind)) {
        return Err(format!(
            "{context}: unexpected statement {:?} in forwarding return block",
            stmt.kind
        ));
    }
    if !matches!(ret_bb.terminator.as_ref().map(|t| &t.kind), Some(mir::TerminatorKind::Return)) {
        return Err(format!("{context}: forwarding return block does not Return"));
    }
    // Instantiate the forwarded call's generic arguments, `[U, T]`.
    let inner_args = tcx
        .try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(inner_poly_args).instantiate(tcx, inst.args),
        )
        .map_err(|_| format!("{context}: failed to normalize forwarded args"))?;
    if inner_args != expected_target_args {
        return Err(format!(
            "{context}: forwarded args {inner_args:?} disagree with {expected_target_args:?}"
        ));
    }
    Ok(inner_fn_did)
}

/// Whether `stmt` is a `Nop` or a storage marker of a temporary (a local
/// after the single argument `_1`).
fn is_forwarding_noop_stmt(stmt: &mir::StatementKind<'_>) -> bool {
    match stmt {
        mir::StatementKind::Nop => true,
        mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
            local.as_usize() > 1
        }
        _ => false,
    }
}
