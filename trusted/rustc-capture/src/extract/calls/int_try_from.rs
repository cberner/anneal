// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verification of sysroot `core` checked integer `TryFrom` conversions, and
//! of the `TryInto` blanket impl that forwards to them, against the sysroot
//! MIR.

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::Result;
use crate::extract::rvalues::{decode_scalar_bits, eval_mir_const, operand, scalar_memory_image};
use crate::extract::types::{int_ty, ty};
use crate::ir::{self, IntTy};

use super::conversions::{ConversionCall, ConversionKind};
use super::{core_def_path, is_arg_local_operand};

/// `IntErrorKind::PosOverflow` and `IntErrorKind::NegOverflow`, by variant
/// index (`library/core/src/num/error.rs:91-129`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`: `Empty`, `InvalidDigit`,
/// `PosOverflow`, `NegOverflow`, `Zero`, `NotAPowerOfTwo`), as
/// `Trusted.MirSemantics.execIntTryFrom` numbers them.
const POS_OVERFLOW: u8 = 2;
const NEG_OVERFLOW: u8 = 3;

/// Recognize and verify a checked integer conversion call,
/// `<$target as core::convert::TryFrom<$source>>::try_from` or
/// `<$source as core::convert::TryInto<$target>>::try_into`, and return
/// [`ir::CoreCallOp::IntTryFrom`] for it.
///
/// The call must name the trait method of the `TryFrom` or `TryInto`
/// diagnostic item, both in the authenticated sysroot `core`, with primitive
/// integer `Self` and trait argument types that
/// [`IntTy::checked_try_from_admitted`] admits. Any other call returns
/// `Ok(None)` and is classified by the rest of [`super::core_call_op`]; in
/// particular the blanket `impl<T, U> TryFrom<U> for T where U: Into<T>`,
/// whose error type is `Infallible`, and the `bool`, `char`, and `NonZero`
/// conversions stay refused there.
///
/// `library/core/src/convert/mod.rs:612-623,691-703`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > #[rustc_diagnostic_item = "TryInto"]
/// > ...
/// > pub const trait TryInto<T>: Sized {
/// >     /// The type returned in the event of a conversion error.
/// >     #[stable(feature = "try_from", since = "1.34.0")]
/// >     type Error;
/// >
/// >     /// Performs the conversion.
/// >     #[stable(feature = "try_from", since = "1.34.0")]
/// >     fn try_into(self) -> Result<T, Self::Error>;
/// > }
/// > ...
/// > #[rustc_diagnostic_item = "TryFrom"]
/// > ...
/// > pub const trait TryFrom<T>: Sized {
/// >     /// The type returned in the event of a conversion error.
/// >     #[stable(feature = "try_from", since = "1.34.0")]
/// >     type Error;
/// >
/// >     /// Performs the conversion.
/// >     #[stable(feature = "try_from", since = "1.34.0")]
/// >     #[rustc_diagnostic_item = "try_from_fn"]
/// >     fn try_from(value: T) -> Result<Self, Self::Error>;
/// > }
///
/// A `TryFrom` call must resolve to an `impl_try_from_*!` impl
/// ([`verify_sysroot_int_try_from_impl`]). A `TryInto` call must resolve to
/// the blanket impl, whose body must forward to that same `TryFrom` impl
/// ([`ConversionCall::resolve_impl`]):
///
/// `library/core/src/convert/mod.rs:808-821`, same commit:
///
/// > // TryFrom implies TryInto
/// > #[stable(feature = "try_from", since = "1.34.0")]
/// > #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
/// > impl<T, U> const TryInto<U> for T
/// > where
/// >     U: [const] TryFrom<T>,
/// > {
/// >     type Error = U::Error;
/// >
/// >     #[inline]
/// >     fn try_into(self) -> Result<U, U::Error> {
/// >         U::try_from(self)
/// >     }
/// > }
///
/// Neither call can dispatch into a crate-local impl, so the op keeps the
/// `--exclude-trait` disjointness invariant of [`super::core_call_op`]: every
/// impl that runs is resolved here and required to be in sysroot `core`.
pub(in crate::extract) fn try_verify_sysroot_int_try_from_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(call) = ConversionCall::recognize(tcx, ConversionKind::Checked, def_id, fn_args)
    else {
        return Ok(None);
    };
    let (Ok(src), Ok(dst)) = (int_ty(call.src), int_ty(call.dst)) else {
        return Ok(None);
    };
    if !src.checked_try_from_admitted(dst) {
        return Ok(None);
    }
    verify_sysroot_int_try_from_impl(tcx, typing_env, &call, src, dst)?;
    Ok(Some(ir::CoreCallOp::IntTryFrom { src, dst }))
}

/// What a `try_from` body returns, as a decision tree over its argument `u`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum TryFromShape {
    /// `Ok(u as $target)`.
    OkCast,
    /// `Err(TryFromIntError(kind))`, by the variant index of `kind`.
    Err(u8),
    /// `if u <op> konst { on_true } else { on_false }`, where `konst` is the
    /// bit pattern of a `$source` constant.
    Branch { op: mir::BinOp, konst: u128, on_true: Box<TryFromShape>, on_false: Box<TryFromShape> },
}

/// The body that `core` generates for `<dst as TryFrom<src>>::try_from`: one
/// of the four `impl_try_from_*!` macros, chosen by which bounds of `dst` a
/// `src` value can violate.
///
/// `library/core/src/convert/num.rs:246-336`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// ```text
/// // no possible bounds violation
/// macro_rules! impl_try_from_unbounded {
///     ...
///             fn try_from(value: $source) -> Result<Self, Self::Error> {
///                 Ok(value as Self)
///             }
///     ...
/// // only negative bounds
/// macro_rules! impl_try_from_lower_bounded {
///     ...
///             fn try_from(u: $source) -> Result<Self, Self::Error> {
///                 if u >= 0 {
///                     Ok(u as Self)
///                 } else {
///                     Err(TryFromIntError(IntErrorKind::NegOverflow))
///                 }
///             }
///     ...
/// // unsigned to signed (only positive bound)
/// macro_rules! impl_try_from_upper_bounded {
///     ...
///             fn try_from(u: $source) -> Result<Self, Self::Error> {
///                 if u > (Self::MAX as $source) {
///                     Err(TryFromIntError(IntErrorKind::PosOverflow))
///                 } else {
///                     Ok(u as Self)
///                 }
///             }
///     ...
/// // all other cases
/// macro_rules! impl_try_from_both_bounded {
///     ...
///             fn try_from(u: $source) -> Result<Self, Self::Error> {
///                 let min = Self::MIN as $source;
///                 let max = Self::MAX as $source;
///                 if u < min {
///                     Err(TryFromIntError(IntErrorKind::NegOverflow))
///                 } else if u > max {
///                     Err(TryFromIntError(IntErrorKind::PosOverflow))
///                 } else {
///                     Ok(u as Self)
///                 }
///             }
/// ```
///
/// A `src` value can be below `dst::MIN` when `src` is signed and `dst` is
/// unsigned or narrower, and above `dst::MAX` when `src` has more value bits
/// than `dst`. Each macro tests exactly the bounds that can be violated, so
/// every body computes the function that
/// `Trusted.MirSemantics.execIntTryFrom` models: `Err(NegOverflow)` below
/// `dst::MIN`, `Err(PosOverflow)` above `dst::MAX`, and otherwise
/// `Ok(u as dst)`.
fn expected_try_from_shape(src: IntTy, dst: IntTy) -> TryFromShape {
    let value_bits = |t: IntTy| t.width.bits() - u32::from(t.signed);
    // `dst::MAX as src`, used only when `src` holds it unchanged.
    let dst_max = u128::MAX >> (128 - value_bits(dst));
    // `dst::MIN as src`: `0` for an unsigned `dst`, and otherwise
    // sign-extended, so its two's complement bits at the width of `src`.
    let dst_min =
        if dst.signed { (u128::MAX << (dst.width.bits() - 1)) & src.width.mask() } else { 0 };
    let below = src.signed && (!dst.signed || dst.width.bits() < src.width.bits());
    let above = value_bits(src) > value_bits(dst);
    let ok = || Box::new(TryFromShape::OkCast);
    let err = |kind| Box::new(TryFromShape::Err(kind));
    let upper = TryFromShape::Branch {
        op: mir::BinOp::Gt,
        konst: dst_max,
        on_true: err(POS_OVERFLOW),
        on_false: ok(),
    };
    match (below, above) {
        (false, false) => TryFromShape::OkCast,
        (true, false) => TryFromShape::Branch {
            op: mir::BinOp::Ge,
            konst: 0,
            on_true: ok(),
            on_false: err(NEG_OVERFLOW),
        },
        (false, true) => upper,
        (true, true) => TryFromShape::Branch {
            op: mir::BinOp::Lt,
            konst: dst_min,
            on_true: err(NEG_OVERFLOW),
            on_false: Box::new(upper),
        },
    }
}

/// Verify that `call` runs a non-generic sysroot `core` impl
/// `<dst as TryFrom<src>>::try_from` that returns
/// `Result<dst, core::num::TryFromIntError>` and whose `instance_mir` computes
/// [`expected_try_from_shape`], the function that
/// `Trusted.MirSemantics.execIntTryFrom` models for `CoreCallOp.intTryFrom`.
fn verify_sysroot_int_try_from_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    call: &ConversionCall<'tcx>,
    src: IntTy,
    dst: IntTy,
) -> Result<()> {
    let context = call.context();
    let (body, result_ty) = call.resolve_int_impl(tcx, typing_env, src)?;
    // The impl's `type Error`, which the signature names through
    // `Result<Self, Self::Error>`, must be `core::num::TryFromIntError`.
    let result_ir = ty(tcx, result_ty)?;
    let err_is_try_from_int_error = match result_ty.kind() {
        ty::Adt(_, args) if args.len() == 2 => args[1].as_type().is_some_and(|err| {
            matches!(err.kind(), ty::Adt(adt, _) if core_def_path(tcx, adt.did()).as_deref()
                == Some("core::num::error::TryFromIntError"))
        }),
        _ => false,
    };
    if !err_is_try_from_int_error
        || !result_ir.adt_result_payloads().is_some_and(|(ok, err)| {
            *ok == ir::Ty::Int(dst)
                && err.is_try_from_int_error()
                && err.v2_layout() == Some((1, 0))
        })
    {
        return Err(format!(
            "{context}: `{result_ty:?}` is not Result<{dst:?}, core::num::TryFromIntError>"
        ));
    }
    let walk = ShapeWalk { tcx, typing_env, context, body, src, dst, result_ty, result_ir };
    let found = walk.block(mir::START_BLOCK, PathState::default(), body.basic_blocks.len())?;
    let expected = expected_try_from_shape(src, dst);
    if found != expected {
        return Err(format!("{context}: sysroot MIR computes {found:?}, expected {expected:?}"));
    }
    Ok(())
}

/// What the statements on one path through a `try_from` body have computed.
#[derive(Clone, Default)]
struct PathState {
    /// `bool` temporaries that hold `u <op> konst`.
    conds: Vec<(mir::Local, mir::BinOp, u128)>,
    /// The temporary that holds `u as $target`.
    cast: Option<mir::Local>,
    /// What `_0` holds: [`TryFromShape::OkCast`] or [`TryFromShape::Err`].
    ret: Option<TryFromShape>,
}

/// Reads a `try_from` body as a [`TryFromShape`].
struct ShapeWalk<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    context: &'static str,
    body: &'a mir::Body<'tcx>,
    src: IntTy,
    dst: IntTy,
    /// `Result<dst, TryFromIntError>`, the type of `_0`.
    result_ty: ty::Ty<'tcx>,
    result_ir: ir::Ty,
}

impl<'tcx> ShapeWalk<'_, 'tcx> {
    /// The decision tree of the paths from `bb` to `return`, given what the
    /// path to `bb` computed. Every statement must be a storage marker of a
    /// temporary, a comparison of `_1` with a constant into a `bool`
    /// temporary, the cast of `_1` into a temporary, or the one assignment of
    /// `_0`; every terminator must be a `goto`, a `switchInt` on a comparison
    /// temporary, or `return`. `fuel` bounds the path length by the block
    /// count, so a cyclic body is refused.
    fn block(&self, bb: mir::BasicBlock, mut st: PathState, fuel: usize) -> Result<TryFromShape> {
        let context = self.context;
        let data = &self.body.basic_blocks[bb];
        if fuel == 0 || data.is_cleanup {
            return Err(format!("{context}: cyclic or cleanup block {bb:?} in sysroot MIR"));
        }
        for stmt in &data.statements {
            match &stmt.kind {
                mir::StatementKind::Nop => {}
                mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                    if l.as_usize() > 1 =>
                {
                    st.conds.retain(|(local, _, _)| local != l);
                    st.cast = st.cast.filter(|local| local != l);
                }
                mir::StatementKind::Assign(assign) if assign.0.projection.is_empty() => {
                    self.assign(assign.0.local, &assign.1, &mut st)?;
                }
                other => {
                    return Err(format!(
                        "{context}: unexpected statement {other:?} in sysroot MIR"
                    ));
                }
            }
        }
        match data.terminator.as_ref().map(|t| &t.kind) {
            Some(mir::TerminatorKind::Goto { target }) => self.block(*target, st, fuel - 1),
            Some(mir::TerminatorKind::Return) => {
                st.ret.ok_or_else(|| format!("{context}: sysroot MIR returns without assigning _0"))
            }
            // `switchInt(move _c) -> [0: on_false, otherwise: on_true]`.
            Some(mir::TerminatorKind::SwitchInt {
                discr: mir::Operand::Copy(discr) | mir::Operand::Move(discr),
                targets,
            }) if discr.projection.is_empty() => {
                let cond = st.conds.iter().find(|(local, _, _)| *local == discr.local);
                let arms: Vec<_> = targets.iter().collect();
                let (Some(&(_, op, konst)), [(0, on_false)]) = (cond, arms.as_slice()) else {
                    return Err(format!("{context}: unexpected switchInt in sysroot MIR"));
                };
                let on_true = self.block(targets.otherwise(), st.clone(), fuel - 1)?;
                let on_false = self.block(*on_false, st, fuel - 1)?;
                Ok(TryFromShape::Branch {
                    op,
                    konst,
                    on_true: Box::new(on_true),
                    on_false: Box::new(on_false),
                })
            }
            other => Err(format!("{context}: unexpected terminator {other:?} in sysroot MIR")),
        }
    }

    /// Record the assignment `local = rvalue` in `st`.
    fn assign(
        &self,
        local: mir::Local,
        rvalue: &mir::Rvalue<'tcx>,
        st: &mut PathState,
    ) -> Result<()> {
        let context = self.context;
        let decl_ty = self.body.local_decls[local].ty;
        let is_temp = local.as_usize() > 1;
        match rvalue {
            // `_c = <op>(copy _1, const konst)`.
            mir::Rvalue::BinaryOp(
                op @ (mir::BinOp::Lt | mir::BinOp::Le | mir::BinOp::Gt | mir::BinOp::Ge),
                operands,
            ) if is_temp && decl_ty.is_bool() && is_arg_local_operand(&operands.0, 1) => {
                let mir::Operand::Constant(konst) = &operands.1 else {
                    return Err(format!(
                        "{context}: comparison with a non-constant in sysroot MIR"
                    ));
                };
                let konst_ty = konst.const_.ty();
                if int_ty(konst_ty) != Ok(self.src) {
                    return Err(format!("{context}: comparison constant is not {:?}", self.src));
                }
                let value = eval_mir_const(self.tcx, self.typing_env, konst.const_, konst.span)?;
                let bits = decode_scalar_bits(
                    self.tcx,
                    self.typing_env,
                    value,
                    konst_ty,
                    self.src.width.bits(),
                )?;
                st.conds.retain(|(l, _, _)| *l != local);
                st.conds.push((local, *op, bits));
            }
            // `_t = copy _1 as $target (IntToInt)`.
            mir::Rvalue::Cast(mir::CastKind::IntToInt, operand, cast_ty)
                if is_temp
                    && is_arg_local_operand(operand, 1)
                    && int_ty(*cast_ty) == Ok(self.dst)
                    && int_ty(decl_ty) == Ok(self.dst) =>
            {
                st.cast = Some(local);
            }
            // `_0 = Result::Ok(move _t)` or `_0 = Result::Err(const _)`.
            mir::Rvalue::Aggregate(kind, fields)
                if local == mir::RETURN_PLACE && st.ret.is_none() && fields.len() == 1 =>
            {
                let mir::AggregateKind::Adt(adt_did, variant, args, _, None) = **kind else {
                    return Err(format!("{context}: unexpected aggregate {rvalue:?}"));
                };
                if ty::Ty::new_adt(self.tcx, self.tcx.adt_def(adt_did), args) != self.result_ty {
                    return Err(format!("{context}: aggregate {rvalue:?} is not the result type"));
                }
                let field = &fields[rustc_abi::FieldIdx::from_u32(0)];
                st.ret = Some(match (variant.as_u32(), field) {
                    (0, mir::Operand::Copy(place) | mir::Operand::Move(place))
                        if place.projection.is_empty() && Some(place.local) == st.cast =>
                    {
                        TryFromShape::OkCast
                    }
                    (1, mir::Operand::Constant(_)) => TryFromShape::Err(self.err_kind(field)?),
                    _ => return Err(format!("{context}: unexpected aggregate {rvalue:?}")),
                });
            }
            // `_0 = const Result::Err(_)`.
            mir::Rvalue::Use(operand @ mir::Operand::Constant(_), _)
                if local == mir::RETURN_PLACE && st.ret.is_none() =>
            {
                st.ret = Some(TryFromShape::Err(self.err_kind(operand)?));
            }
            other => {
                return Err(format!(
                    "{context}: unexpected assignment {local:?} = {other:?} in sysroot MIR"
                ));
            }
        }
        Ok(())
    }

    /// The `IntErrorKind` variant index held by the constant `konst`, which
    /// is a `TryFromIntError` or the whole result
    /// `Result::Err(TryFromIntError(_))`.
    ///
    /// The constant is read through its byte image
    /// (`ConstLit::RodataBytes`), as the model reads a captured constant. A
    /// `TryFromIntError` is one byte, the tag of its `IntErrorKind` field,
    /// which equals the variant index (`ir::Ty::is_try_from_int_error`
    /// requires the discriminants `0` to `5`). In a whole result, that byte is
    /// at the field offset of the `Err` variant, and the directly encoded tag
    /// must select `Err`.
    fn err_kind(&self, konst: &mir::Operand<'tcx>) -> Result<u8> {
        let context = self.context;
        let bad = || format!("{context}: unexpected error constant {konst:?} in sysroot MIR");
        let ir::Operand::Constant { ty: const_ty, lit: ir::ConstLit::RodataBytes { bytes } } =
            operand(self.tcx, self.typing_env, konst)?
        else {
            return Err(bad());
        };
        let init = |offset: usize| match bytes.get(offset) {
            Some(ir::RodataByte::Init { byte }) => Ok(*byte),
            _ => Err(bad()),
        };
        let Some((_, err_ty)) = self.result_ir.adt_result_payloads() else {
            return Err(bad());
        };
        if const_ty == *err_ty {
            return init(0);
        }
        let ir::Ty::AdtEnum(aty) = &self.result_ir else {
            return Err(bad());
        };
        let layout = aty.layout();
        let [_, ir::Ty::Struct(err_variant)] = aty.variants() else {
            return Err(bad());
        };
        if const_ty != self.result_ir
            || layout.encoding() != ir::AdtTagEncoding::Direct
            || layout.discriminants() != [0, 1]
        {
            return Err(bad());
        }
        // `Err`'s tag is the number `1`, stored in the byte order of the
        // target.
        let tag_size = (layout.tag().width.bits() / 8) as usize;
        let err_tag = scalar_memory_image(1, tag_size, self.tcx.data_layout.endian);
        for (i, byte) in err_tag.into_iter().enumerate() {
            if init(layout.tag_offset() + i)? != byte {
                return Err(bad());
            }
        }
        let [err_offset] = err_variant.layout().field_offsets() else {
            return Err(bad());
        };
        init(*err_offset)
    }
}
