// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verification of sysroot `core` lossless integer `From` conversions, and of
//! the `Into` blanket impl that forwards to them, against the sysroot MIR.

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::Result;
use crate::extract::types::int_ty;
use crate::ir::{self, IntTy};

use super::conversions::{ConversionCall, ConversionKind};
use super::is_arg_local_operand;

/// Recognize and verify a lossless integer conversion call,
/// `<$large as core::convert::From<$small>>::from` or
/// `<$small as core::convert::Into<$large>>::into`, and return
/// [`ir::CoreCallOp::IntFrom`] for it.
///
/// The call must name the trait method of `LangItem::From` or of the `Into`
/// diagnostic item, both in the authenticated sysroot `core`, with primitive
/// integer `Self` and trait argument types that
/// [`IntTy::lossless_from_admitted`] lists. Any other call returns `Ok(None)`
/// and is classified by the rest of [`super::core_call_op`]; in particular
/// the reflexive `impl<T> From<T> for T`, `From<bool>`, `From<char>`, float,
/// and `NonZero` conversions have no contract there.
///
/// `library/core/src/convert/mod.rs:446-455,578-593`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > #[rustc_diagnostic_item = "Into"]
/// > ...
/// > pub const trait Into<T>: Sized {
/// >     /// Converts this type into the (usually inferred) input type.
/// >     #[must_use]
/// >     #[stable(feature = "rust1", since = "1.0.0")]
/// >     fn into(self) -> T;
/// > }
/// > ...
/// > #[rustc_diagnostic_item = "From"]
/// > #[lang = "From"]
/// > ...
/// > pub const trait From<T>: Sized {
/// >     /// Converts to this type from the input type.
/// >     #[rustc_diagnostic_item = "from_fn"]
/// >     #[must_use]
/// >     #[stable(feature = "rust1", since = "1.0.0")]
/// >     fn from(value: T) -> Self;
/// > }
///
/// A `From` call must resolve to the `impl_from!` impl
/// ([`verify_sysroot_int_from_impl`]). An `Into` call must resolve to the
/// blanket impl, whose body must forward to that same `From` impl
/// ([`ConversionCall::resolve_impl`]).
///
/// Neither call can dispatch into a crate-local impl, so the op keeps the
/// `--exclude-trait` disjointness invariant of [`super::core_call_op`]: every
/// impl that runs is resolved here and required to be in sysroot `core`.
pub(in crate::extract) fn try_verify_sysroot_int_from_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(call) = ConversionCall::recognize(tcx, ConversionKind::Lossless, def_id, fn_args)
    else {
        return Ok(None);
    };
    let (Ok(src), Ok(dst)) = (int_ty(call.src), int_ty(call.dst)) else {
        return Ok(None);
    };
    if !src.lossless_from_admitted(dst) {
        return Ok(None);
    }
    verify_sysroot_int_from_impl(tcx, typing_env, &call, src, dst)?;
    Ok(Some(ir::CoreCallOp::IntFrom { src, dst }))
}

/// Verify that `call` runs a non-generic sysroot `core` impl
/// `<dst as From<src>>::from` whose `instance_mir` is exactly
/// `_0 = copy _1 as dst (IntToInt); return`, the body that
/// `Trusted.MirSemantics.execIntFrom` models for `CoreCallOp.intFrom`.
///
/// `library/core/src/convert/num.rs:72-86`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// ```text
/// macro_rules! impl_from {
///     ($small:ty => $large:ty, $(#[$attrs:meta]),+) => {
///         $(#[$attrs])+
///         #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
///         impl const From<$small> for $large {
///             #[doc = concat!("Converts from [`", stringify!($small), "`] to [`", stringify!($large), "`] losslessly.")]
///             #[inline(always)]
///             fn from(small: $small) -> Self {
///                 debug_assert!(<$large>::MIN as i128 <= <$small>::MIN as i128);
///                 debug_assert!(<$small>::MAX as u128 <= <$large>::MAX as u128);
///                 small as Self
///             }
///         }
///     }
/// }
/// ```
///
/// The two `debug_assert!`s compare constants and hold for every pair that
/// [`IntTy::lossless_from_admitted`] lists. The sysroot that ships with the
/// pinned toolchain is built without debug assertions, so its body is the
/// cast alone. A sysroot built with them has a different body, and the call
/// is refused here.
fn verify_sysroot_int_from_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    call: &ConversionCall<'tcx>,
    src: IntTy,
    dst: IntTy,
) -> Result<()> {
    let context = call.context();
    let (body, output) = call.resolve_int_impl(tcx, typing_env, src)?;
    if body.basic_blocks.len() != 1 || int_ty(output) != Ok(dst) {
        return Err(format!(
            "{context}: sysroot MIR is not a single-block cast of {src:?} to {dst:?}"
        ));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: entry block is unexpectedly cleanup"));
    }
    let mut saw_cast = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if l.as_usize() > 1 => {}
            mir::StatementKind::Assign(assign) => {
                let (place, rvalue) = &**assign;
                if !place.projection.is_empty() || place.local != mir::RETURN_PLACE {
                    return Err(format!("{context}: unexpected assignment target {place:?}"));
                }
                if saw_cast {
                    return Err(format!("{context}: multiple assignments to _0 in sysroot MIR"));
                }
                let mir::Rvalue::Cast(mir::CastKind::IntToInt, operand, cast_ty) = rvalue else {
                    return Err(format!(
                        "{context}: expected IntToInt cast assignment to _0, got {rvalue:?}"
                    ));
                };
                if !is_arg_local_operand(operand, 1) || int_ty(*cast_ty) != Ok(dst) {
                    return Err(format!("{context}: unexpected cast `{rvalue:?}` in sysroot MIR"));
                }
                saw_cast = true;
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?} in sysroot MIR"));
            }
        }
    }
    if !saw_cast {
        return Err(format!("{context}: missing cast assignment to _0 in sysroot MIR"));
    }
    if !matches!(entry_bb.terminator.as_ref().map(|t| &t.kind), Some(mir::TerminatorKind::Return)) {
        return Err(format!(
            "{context}: expected Return terminator in sysroot MIR, got {:?}",
            entry_bb.terminator.as_ref().map(|t| &t.kind)
        ));
    }
    Ok(())
}
