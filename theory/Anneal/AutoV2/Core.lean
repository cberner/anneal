-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.Hazard
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.CoreSlice
public import Anneal.AutoV2.CoreZip
public import Anneal.AutoV2.CoreConvert
public import Anneal.AutoV2.CoreVec
public import Anneal.AutoV2.VecOwned
public import Anneal.AutoV2.CoreRange
public import Anneal.AutoV2.CoreTable
public import Anneal.AutoV2.CoreSub
public import Anneal.AutoV2.CoreSwap

public section

/-!
# Core calls (`Anneal.AutoV2.Core`)

`absCore` dispatches on the operation. An operation without a case is
rejected, so a new `CoreCallOp` needs no change here to stay sound. To support
one, add its transfer function and soundness lemma in a module of its own and
one case in `absCore` and `absCore_ok`.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Transfer of `Option::unwrap`. -/
@[expose] noncomputable def absOptionUnwrap (st : List AS) (inner : MirTy)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, a1)] =>
    if a1.isFree && MirTy.beq t1 (.option inner) && MirTy.beq dstTy inner &&
        isRetagTy inner && !tyHasDynV2 inner then
      some ⟨.any, st, true⟩
    else none
  | _ => none

/-- Transfer of a core call. -/
@[expose] noncomputable def absCore (st : List AS) (op : CoreCallOp)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match op with
  | .vecIndex =>
    match absVecIndex st .shared args dstTy with
    | some r => some r
    | none => absOwnedIndex st args dstTy
  | .vecIndexMut => absVecIndex st .mut args dstTy
  | .vecLen =>
    match absVecLen st args dstTy with
    | some r => some r
    | none => absOwnedLen st args dstTy
  | .vecDeref => absVecDeref st .shared args dstTy
  | .vecDerefMut => absVecDeref st .mut args dstTy
  | .sliceLen => absSliceLen st args dstTy
  | .sliceIsEmpty elem => absSliceIsEmpty st elem args dstTy
  | .sliceIter => absSliceIter st args dstTy
  | .sliceIntoIter =>
    match absSliceIntoIter st args dstTy with
    | some r => some r
    | none => absZipIntoIter st args dstTy
  | .sliceNext =>
    match absSliceNext st args dstTy with
    | some r => some r
    | none => absZipNext st args dstTy
  | .sliceZip => absSliceZip st args dstTy
  | .slice (.swap elem) => absSliceSwap st elem args dstTy
  | .sliceGetUncheckedIndex => absTableGet st args dstTy
  | .sliceIndexRange mu elem =>
    absSubslice st mu elem (.range (.int .isize false)) args dstTy
  | .sliceIndexRangeFrom mu elem =>
    absSubslice st mu elem (.rangeFrom (.int .isize false)) args dstTy
  | .sliceIndexRangeTo mu elem =>
    absSubslice st mu elem (.rangeTo (.int .isize false)) args dstTy
  | .rangeIntoIter => absRangeIntoIter st args dstTy
  | .rangeNext => absRangeNext st args dstTy
  | .optionUnwrap inner => absOptionUnwrap st inner args dstTy
  | .resultUnwrap ok err => absResultUnwrap st ok err args dstTy
  | .intFrom sw ss dw ds => absIntFrom st sw ss dw ds args dstTy
  | .intTryFrom sw ss dw ds => absIntTryFrom st sw ss dw ds args dstTy
  | .cmpMin _ _ | .cmpMax _ _ | .numIsMultipleOf _ _ | .numDivCeil _ _
  | .numCountOnes _ _ | .memSizeOf _ => absIntCore st op args dstTy
  | _ => none

/-- The extra conditions on the operands of an operation that `absCore`
supports. -/
@[expose] noncomputable def coreAdmitted (st : List AS) (op : CoreCallOp)
    (args : List Operand) (dst : Place) : Bool :=
  match op with
  | .rangeNext | .sliceNext =>
    moveDefinitelyDisjoint args dst && isImmSlot st dst.localId
  | _ => true

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- `absOptionUnwrap` is sound. -/
theorem absOptionUnwrap_ok (h : FrameOk W B tys st ls m) {body : Body}
    {inner : MirTy} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes}
    (ha : absOptionUnwrap st inner args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body (.optionUnwrap inner) vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, _ => by injection ha
  | _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      unfold absOptionUnwrap at ha
      dsimp only at ha
      induction hg : (a1.isFree && MirTy.beq t1 (.option inner) &&
          MirTy.beq dstTy inner && isRetagTy inner && !tyHasDynV2 inner) with
      | false => rw [hg] at ha; injection ha
      | true =>
        rw [hg] at ha
        injection ha with ha
        subst ha
        have hDyn := bool_not_true_eq_false (bool_and_right hg)
        have g4 := bool_and_left hg
        have hR := bool_and_right g4
        have g3 := bool_and_left g4
        have e2 := mirTy_beq_sound _ _ (bool_and_right g3)
        have g2 := bool_and_left g3
        have e1 := mirTy_beq_sound _ _ (bool_and_right g2)
        subst e1
        subst e2
        have hOk := h1.free (bool_and_left g2)
        exact match hOk.is_option with
        | ⟨o, hv⟩ => by
          subst hv
          have hE : coreExec body m (.optionUnwrap dstTy)
              [(.option dstTy, .optionVal o)] dstTy =
              execCoreContractOpOutcome m (.optionUnwrap dstTy)
                [(.option dstTy, .optionVal o)] dstTy := by
            change (if !tyHasDynV2 dstTy then
                execCoreCallOpWithMemOutcome m (.optionUnwrap dstTy)
                  [(.option dstTy, .optionVal o)] dstTy
              else _) = _
            rw [hDyn]
            rfl
          induction o with
          | none =>
            refine .inl ⟨rfl, hE.trans ?_⟩
            change (if !MirTy.beq dstTy dstTy || !MirTy.beq dstTy dstTy then
              CoreCallOutcome.fault .unsupported else .panicked) = _
            rw [mirTy_beq_refl]
            rfl
          | some v =>
            have hv : ValOk B W dstTy v := by
              exact match hOk.option_inv with
              | .inl hc => nomatch hc
              | .inr ⟨x, hx, hOk⟩ => by
                injection hx with hx
                cases hx
                exact hOk
            refine .inr ⟨v, m, hE.trans ?_, h, hv⟩
            change (if !MirTy.beq dstTy dstTy || !MirTy.beq dstTy dstTy then
              CoreCallOutcome.fault .unsupported
              else if !refsValidInMem m dstTy v then .fault .undefined
              else .ok v m) = _
            rw [mirTy_beq_refl, (ValOk.ext h.ext hv).refsValid hR]
            rfl

/-- `absCore` is sound. -/
theorem absCore_ok (h : FrameOk W B tys st ls m) {body : Body}
    {op : CoreCallOp} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absCore st op args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body op vs dstTy r := by
  induction op with
  | vecIndex =>
    unfold absCore at ha
    dsimp only at ha
    induction h1 : absVecIndex st .shared args dstTy with
    | some r' =>
      rw [h1] at ha
      injection ha with ha
      subst ha
      exact absVecIndex_ok (rm := .shared) h h1 hArgs
    | none =>
      rw [h1] at ha
      exact absOwnedIndex_ok h ha hArgs
  | vecIndexMut => exact absVecIndex_ok (rm := .mut) h ha hArgs
  | vecLen =>
    unfold absCore at ha
    dsimp only at ha
    induction h1 : absVecLen st args dstTy with
    | some r' =>
      rw [h1] at ha
      injection ha with ha
      subst ha
      exact absVecLen_ok h h1 hArgs
    | none =>
      rw [h1] at ha
      exact absOwnedLen_ok h ha hArgs
  | vecDeref => exact absVecDeref_ok (rm := .shared) h ha hArgs
  | vecDerefMut => exact absVecDeref_ok (rm := .mut) h ha hArgs
  | sliceLen => exact absSliceLen_ok h ha hArgs
  | sliceIsEmpty elem => exact absSliceIsEmpty_ok h ha hArgs
  | sliceIter => exact absSliceIter_ok h ha hArgs
  | sliceIntoIter =>
    unfold absCore at ha
    dsimp only at ha
    induction h1 : absSliceIntoIter st args dstTy with
    | some r' =>
      rw [h1] at ha
      injection ha with ha
      subst ha
      exact absSliceIntoIter_ok h h1 hArgs
    | none =>
      rw [h1] at ha
      exact absZipIntoIter_ok h ha hArgs
  | sliceNext =>
    unfold absCore at ha
    dsimp only at ha
    induction h1 : absSliceNext st args dstTy with
    | some r' =>
      rw [h1] at ha
      injection ha with ha
      subst ha
      exact absSliceNext_ok h h1 hArgs
    | none =>
      rw [h1] at ha
      exact absZipNext_ok h ha hArgs
  | sliceZip => exact absSliceZip_ok h ha hArgs
  | slice op =>
    induction op with
    | swap elem => exact absSliceSwap_ok h ha hArgs
    | _ => injection ha
  | sliceGetUncheckedIndex => exact absTableGet_ok h ha hArgs
  | sliceIndexRange mu elem => exact absIndexRange_ok h ha hArgs
  | sliceIndexRangeFrom mu elem => exact absIndexRangeFrom_ok h ha hArgs
  | sliceIndexRangeTo mu elem => exact absIndexRangeTo_ok h ha hArgs
  | rangeIntoIter => exact absRangeIntoIter_ok h ha hArgs
  | rangeNext => exact absRangeNext_ok h ha hArgs
  | optionUnwrap inner => exact absOptionUnwrap_ok h ha hArgs
  | resultUnwrap ok err => exact absResultUnwrap_ok h ha hArgs
  | intFrom sw ss dw ds => exact absIntFrom_ok h ha hArgs
  | intTryFrom sw ss dw ds => exact absIntTryFrom_ok h ha hArgs
  | cmpMin w s => exact absIntCore_ok h ha hArgs
  | cmpMax w s => exact absIntCore_ok h ha hArgs
  | numIsMultipleOf w s => exact absIntCore_ok h ha hArgs
  | numDivCeil w s => exact absIntCore_ok h ha hArgs
  | numCountOnes w s => exact absIntCore_ok h ha hArgs
  | memSizeOf ty => exact absIntCore_ok h ha hArgs
  | _ => injection ha

theorem not_indirect_of_imm {k : LocalId} {o : Option Val}
    (h : Trusted.MirSemantics.getElem? ls k = some (.immediate o)) :
    localIsIndirectV2 ls k = false := by
  unfold localIsIndirectV2
  rw [h]

/-- `coreAdmitted` implies the check of the semantics. -/
theorem coreAdmitted_ok (h : FrameOk W B tys st ls m) {op : CoreCallOp}
    {ops : List Operand} {dst : Place} {args : List (MirTy × AV)}
    {st1 : List AS} {dstTy ty : MirTy} {r : CoreRes}
    (hty : Trusted.MirSemantics.getElem? tys dst.localId = some ty)
    (ha : absCore st1 op args dstTy = some r)
    (hc : coreAdmitted st op ops dst = true) :
    coreCallOperandsAdmittedV2 ls op ops dst = true := by
  have hDst : (moveDefinitelyDisjoint ops dst && isImmSlot st dst.localId) =
      true → (moveDefinitelyDisjoint ops dst &&
        !localIsIndirectV2 ls dst.localId) = true := fun hc => by
    exact match isImmSlot_ok h hty (bool_and_right hc) with
    | ⟨o, ho⟩ => by
      rw [bool_and_left hc, not_indirect_of_imm ho]
      rfl
  induction op with
  | rangeNext => exact hDst hc
  | sliceNext => exact hDst hc
  | vecIndex => rfl
  | vecIndexMut => rfl
  | vecLen => rfl
  | vecDeref => rfl
  | vecDerefMut => rfl
  | sliceLen => rfl
  | sliceIsEmpty elem => rfl
  | sliceIter => rfl
  | sliceIntoIter => rfl
  | sliceZip => rfl
  | slice op => rfl
  | sliceGetUncheckedIndex => rfl
  | sliceIndexRange mu elem => rfl
  | sliceIndexRangeFrom mu elem => rfl
  | sliceIndexRangeTo mu elem => rfl
  | rangeIntoIter => rfl
  | optionUnwrap inner => rfl
  | resultUnwrap ok err => rfl
  | intFrom sw ss dw ds => rfl
  | intTryFrom sw ss dw ds => rfl
  | cmpMin w s => rfl
  | cmpMax w s => rfl
  | numIsMultipleOf w s => rfl
  | numDivCeil w s => rfl
  | numCountOnes w s => rfl
  | memSizeOf ty => rfl
  | _ => injection ha

end

end Anneal.AutoV2
