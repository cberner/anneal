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
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.ScalarRvalue

public section

/-!
# Core calls on integers (`Anneal.AutoV2.CoreScalar`)

`CoreOk` states what a sound transfer of a core call provides: the call
returns a value with the claimed description, or panics if the transfer says
that it may. This module covers the operations on integers, and `size_of`.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Result of a core call: the description of the value, the frame after the
call, and whether the call may panic instead of returning. -/
structure CoreRes where
  ret : AV
  st : List AS
  panics : Bool

/-- The outcome of a core call that a terminator of `body` makes. -/
@[expose] noncomputable def coreExec (body : Body) (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match op with
  | .memSizeOfVal _ | .memAlignOfVal _
  | .optionUnwrap _ | .tryBranchOption _ | .ptrReadUnaligned _ _
  | .neonLd1 _ => execCoreCallOpInBodyOutcome body m op args dstTy
  | _ => execCoreCallOpWithMemOutcome m op args dstTy

/-- What a sound transfer of a core call provides. -/
@[expose] def CoreOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (ls : List LocalSlot) (m : MemoryState) (body : Body) (op : CoreCallOp)
    (vs : List (MirTy × Val)) (dstTy : MirTy) (r : CoreRes) : Prop :=
  (r.panics = true ∧ coreExec body m op vs dstTy = .panicked) ∨
    ∃ v m', coreExec body m op vs dstTy = .ok v m' ∧
      FrameOk W B tys r.st ls m' ∧ AVOk W B tys ls dstTy r.ret v

/-- The type is the integer type of width `w` and signedness `s`. -/
@[expose] noncomputable def isIntOf (w : IntWidth) (s : Bool) (ty : MirTy) :
    Bool :=
  match asInt ty with
  | some (w', s') => IntWidth.beq w w' && (s == s')
  | none => false

theorem isIntOf_eq {w : IntWidth} {s : Bool} {ty : MirTy}
    (h : isIntOf w s ty = true) : ty = .int w s := by
  unfold isIntOf at h
  induction h1 : asInt ty with
  | none => rw [h1] at h; injection h
  | some p =>
    exact match p, h1 with
    | (w', s'), h1 => by
      rw [h1] at h
      have h2 := intWidth_eq_of_beq (bool_and_left h)
      have h3 : s = s' := eq_of_beq (bool_and_right h)
      subst h2
      subst h3
      exact asInt_eq h1

/-- Operations on two integers of the same type that return an integer or a
boolean. The second component is the result type; the third says that the
divisor may not be zero. -/
@[expose] noncomputable def intBinOp : CoreCallOp →
    Option (IntWidth × Bool × MirTy × Bool)
  | .cmpMin w s | .cmpMax w s => some (w, s, .int w s, false)
  | .numIsMultipleOf w false => some (w, false, .bool, false)
  | .numDivCeil w false => some (w, false, .int w false, true)
  | _ => none

/-- Transfer of an operation on integers, or of `size_of`. -/
@[expose] noncomputable def absIntCore (st : List AS) (op : CoreCallOp)
    (args : List (MirTy × AV)) (dstTy : MirTy) : Option CoreRes :=
  match args with
  | [(t1, _), (t2, a2)] =>
    match intBinOp op with
    | some (w, s, rt, nz) =>
      if isIntOf w s t1 && isIntOf w s t2 && MirTy.beq dstTy rt &&
          (!nz || Nat.blt 0 a2.lo) then
        some ⟨.any, st, false⟩
      else none
    | none => none
  | [(t1, _)] =>
    match op with
    | .numCountOnes w s =>
      if isIntOf w s t1 && MirTy.beq dstTy (.int .i32 false) then
        some ⟨.any, st, false⟩
      else none
    | _ => none
  | [] =>
    match op with
    | .memSizeOf ty =>
      match layoutOfTyV2 ty with
      | some lay =>
        if isUsize dstTy && !isUnsizedTy ty && isSupportedV2LocalTy ty &&
            Nat.blt lay.size isizeMaxBytes then
          some ⟨.range lay.size lay.size, st, false⟩
        else none
      | none => none
    | _ => none
  | _ => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem ArgsOk.two {t1 t2 : MirTy} {a1 a2 : AV} {vs : List (MirTy × Val)}
    (h : ArgsOk W B tys ls [(t1, a1), (t2, a2)] vs) :
    ∃ v1 v2, vs = [(t1, v1), (t2, v2)] ∧ AVOk W B tys ls t1 a1 v1 ∧
      AVOk W B tys ls t2 a2 v2 := by
  exact match vs, h with
  | [], h => by induction h
  | [_], h => by induction h.2.2
  | _ :: _ :: _ :: _, h => by induction h.2.2.2.2
  | [(t1', v1), (t2', v2)], h => by
    exact match h with
    | ⟨h1, h2, h3, h4, _⟩ => by
      subst h1
      subst h3
      exact ⟨v1, v2, rfl, h2, h4⟩

theorem ArgsOk.one {t1 : MirTy} {a1 : AV} {vs : List (MirTy × Val)}
    (h : ArgsOk W B tys ls [(t1, a1)] vs) :
    ∃ v1, vs = [(t1, v1)] ∧ AVOk W B tys ls t1 a1 v1 := by
  exact match vs, h with
  | [], h => by induction h
  | _ :: _ :: _, h => by induction h.2.2
  | [(t1', v1)], h => by
    exact match h with
    | ⟨h1, h2, _⟩ => by
      subst h1
      exact ⟨v1, rfl, h2⟩

/-- `core::mem::size_of`. -/
theorem absSizeOf_ok (h : FrameOk W B tys st ls m) {body : Body}
    {ty dstTy : MirTy} {r : CoreRes}
    (ha : absIntCore st (.memSizeOf ty) [] dstTy = some r) :
    CoreOk W B tys ls m body (.memSizeOf ty) [] dstTy r := by
  unfold absIntCore at ha
  dsimp only at ha
  induction hLay : layoutOfTyV2 ty with
  | none => rw [hLay] at ha; injection ha
  | some lay =>
    rw [hLay] at ha
    dsimp only at ha
    induction hg : (isUsize dstTy && !isUnsizedTy ty && isSupportedV2LocalTy ty &&
        Nat.blt lay.size isizeMaxBytes) with
    | false => rw [hg] at ha; injection ha
    | true =>
      rw [hg] at ha
      injection ha with ha
      subst ha
      have h1 := bool_and_left hg
      have h2 := bool_and_left h1
      have hT := isUsize_eq (bool_and_left h2)
      subst hT
      have hE : execCoreCallOp m (.memSizeOf ty) [] (.int .isize false) =
          if !MirTy.beq (.int .isize false) (.int .isize false) ||
              isUnsizedTy ty || !isSupportedV2LocalTy ty then
            .error .unsupported
          else match layoutOfTyV2 ty with
            | none => .error .unsupported
            | some lay =>
              if !Nat.blt lay.size isizeMaxBytes then .error .unsupported
              else .ok (.scalar ⟨.isize, false,
                truncateBits .isize (BitVec.ofNat 128 lay.size)⟩) := rfl
      rw [mirTy_beq_refl, bool_not_true_eq_false (bool_and_right h2),
        bool_and_right h1, hLay] at hE
      dsimp only at hE
      rw [bool_and_right hg] at hE
      have hE' : coreExec body m (.memSizeOf ty) [] (.int .isize false) =
          .ok (.scalar ⟨.isize, false,
            truncateBits .isize (BitVec.ofNat 128 lay.size)⟩) m := by
        change (match execCoreCallOp m (.memSizeOf ty) []
            (.int .isize false) with
          | .ok v => CoreCallOutcome.ok v m
          | .error k => .fault k) = _
        rw [hE]
        rfl
      have hLt : lay.size < Nat.pow 2 64 :=
        Nat.lt_trans ((nat_blt_iff _ _).mp (bool_and_right hg)) (by decide)
      have hBits : (truncateBits .isize (BitVec.ofNat 128 lay.size)).toNat =
          lay.size := by
        rw [truncateBits_ofNat_of_lt .isize hLt]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hLt (by decide))
      exact .inr ⟨_, m, hE', h, .isize, _, rfl, rfl,
        check_trunc .isize false _, Nat.le_of_eq hBits.symm,
        Nat.le_of_eq hBits⟩

theorem not_guard_same (w : IntWidth) (s : Bool) :
    (!IntWidth.beq w w || !IntWidth.beq w w || !(s == s) || !(s == s)) =
      false := by
  rw [beq_self_width, beq_self_eq_true]
  rfl

/-- An operation of `intBinOp` returns a value of its result type. -/
theorem intBinOp_exec {op : CoreCallOp} {w : IntWidth} {s nz : Bool}
    {rt : MirTy} (hop : intBinOp op = some (w, s, rt, nz)) (m : MemoryState)
    (body : Body) {b1 b2 : BitVec 128}
    (h1 : checkValV2 (.scalar ⟨w, s, b1⟩) (.int w s) = true)
    (h2 : checkValV2 (.scalar ⟨w, s, b2⟩) (.int w s) = true)
    (hw : truncateBits w b2 = b2)
    (hNz : nz = true → s = false → 0 < b2.toNat) :
    isCopyData rt = true ∧ ∃ v, coreExec body m op
        [(.int w s, .scalar ⟨w, s, b1⟩), (.int w s, .scalar ⟨w, s, b2⟩)] rt =
      .ok v m ∧ checkValV2 v rt = true := by
  induction op with
  | cmpMin w' s' =>
    cases hop
    have hE : coreExec body m (.cmpMin w s)
        [(.int w s, .scalar ⟨w, s, b1⟩), (.int w s, .scalar ⟨w, s, b2⟩)]
          (.int w s) =
        CoreCallOutcome.ofExcept
          (if (!IntWidth.beq w w || !IntWidth.beq w w || !(s == s) ||
              !(s == s)) || !MirTy.beq (.int w s) (.int w s) then
            .error .unsupported
          else if decide (decodeScalar ⟨w, s, b1⟩ ≤
              decodeScalar ⟨w, s, b2⟩) then .ok (.scalar ⟨w, s, b1⟩, m)
          else .ok (.scalar ⟨w, s, b2⟩, m)) := rfl
    rw [not_guard_same, mirTy_beq_refl] at hE
    refine ⟨rfl, ?_⟩
    induction hd : decide (decodeScalar ⟨w, s, b1⟩ ≤
        decodeScalar ⟨w, s, b2⟩) with
    | true => rw [hd] at hE; exact ⟨_, hE, h1⟩
    | false => rw [hd] at hE; exact ⟨_, hE, h2⟩
  | cmpMax w' s' =>
    cases hop
    have hE : coreExec body m (.cmpMax w s)
        [(.int w s, .scalar ⟨w, s, b1⟩), (.int w s, .scalar ⟨w, s, b2⟩)]
          (.int w s) =
        CoreCallOutcome.ofExcept
          (if (!IntWidth.beq w w || !IntWidth.beq w w || !(s == s) ||
              !(s == s)) || !MirTy.beq (.int w s) (.int w s) then
            .error .unsupported
          else if decide (decodeScalar ⟨w, s, b2⟩ <
              decodeScalar ⟨w, s, b1⟩) then .ok (.scalar ⟨w, s, b1⟩, m)
          else .ok (.scalar ⟨w, s, b2⟩, m)) := rfl
    rw [not_guard_same, mirTy_beq_refl] at hE
    refine ⟨rfl, ?_⟩
    induction hd : decide (decodeScalar ⟨w, s, b2⟩ <
        decodeScalar ⟨w, s, b1⟩) with
    | true => rw [hd] at hE; exact ⟨_, hE, h1⟩
    | false => rw [hd] at hE; exact ⟨_, hE, h2⟩
  | numIsMultipleOf w' s' =>
    induction s' with
    | true => injection hop
    | false =>
      cases hop
      have hE : coreExec body m (.numIsMultipleOf w false)
          [(.int w false, .scalar ⟨w, false, b1⟩),
            (.int w false, .scalar ⟨w, false, b2⟩)] .bool =
          CoreCallOutcome.ofExcept
            (if !IntWidth.beq w w || !IntWidth.beq w w || false then
              .error .unsupported
            else if Nat.beq (truncateBits w b2).toNat 0 then
              .ok (.bool (Nat.beq (truncateBits w b1).toNat 0), m)
            else .ok (.bool (Nat.beq (Nat.mod (truncateBits w b1).toNat
              (truncateBits w b2).toNat) 0), m)) := by
        induction w <;> rfl
      rw [beq_self_width] at hE
      refine ⟨rfl, ?_⟩
      induction hz : Nat.beq (truncateBits w b2).toNat 0 with
      | true => rw [hz] at hE; exact ⟨_, hE, rfl⟩
      | false => rw [hz] at hE; exact ⟨_, hE, rfl⟩
  | numDivCeil w' s' =>
    induction s' with
    | true => injection hop
    | false =>
      cases hop
      have hp := hNz rfl rfl
      have hz : Nat.beq b2.toNat 0 = false := by
        induction hb : Nat.beq b2.toNat 0 with
        | false => rfl
        | true =>
          rw [nat_eq_of_beq hb] at hp
          exact absurd hp (Nat.lt_irrefl 0)
      have hE : coreExec body m (.numDivCeil w false)
          [(.int w false, .scalar ⟨w, false, b1⟩),
            (.int w false, .scalar ⟨w, false, b2⟩)] (.int w false) =
          CoreCallOutcome.ofExcept
            (if (!IntWidth.beq w w || !IntWidth.beq w w) ||
                !MirTy.beq (.int w false) (.int w false) then
              .error .unsupported
            else if Nat.beq (truncateBits w b2).toNat 0 then
              .error corePanicTrap
            else .ok (.scalar ⟨w, false, truncateBits w
              (BitVec.ofNat 128
                (if Nat.blt 0 (Nat.mod (truncateBits w b1).toNat
                    (truncateBits w b2).toNat) then
                  Nat.div (truncateBits w b1).toNat
                    (truncateBits w b2).toNat + 1
                else Nat.div (truncateBits w b1).toNat
                  (truncateBits w b2).toNat))⟩, m)) := rfl
      rw [beq_self_width, mirTy_beq_refl, hw, hz] at hE
      exact ⟨rfl, _, hE, check_trunc w false _⟩
  | _ => injection hop

/-- `absIntCore` is sound. -/
theorem absIntCore_ok (h : FrameOk W B tys st ls m) {body : Body}
    {op : CoreCallOp} {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {dstTy : MirTy} {r : CoreRes} (ha : absIntCore st op args dstTy = some r)
    (hArgs : ArgsOk W B tys ls args vs) :
    CoreOk W B tys ls m body op vs dstTy r := by
  exact match args, ha, hArgs with
  | [], ha, hArgs => by
    exact match vs, hArgs with
    | _ :: _, hArgs => by induction hArgs
    | [], _ => by
      induction op with
      | memSizeOf ty => exact absSizeOf_ok h ha
      | _ => injection ha
  | _ :: _ :: _ :: _, ha, _ => by injection ha
  | [(t1, a1)], ha, hArgs => by
    exact match hArgs.one with
    | ⟨v1, hvs, h1⟩ => by
      subst hvs
      induction op with
      | numCountOnes w s =>
        unfold absIntCore at ha
        dsimp only at ha
        induction hg : (isIntOf w s t1 && MirTy.beq dstTy (.int .i32 false)) with
        | false => rw [hg] at ha; injection ha
        | true =>
          rw [hg] at ha
          injection ha with ha
          subst ha
          have e1 := isIntOf_eq (bool_and_left hg)
          have e2 := mirTy_beq_sound _ _ (bool_and_right hg)
          subst e1
          subst e2
          exact match int_check_inv h1.check with
          | ⟨b1, hv, _⟩ => by
            subst hv
            have hE : coreExec body m (.numCountOnes w s)
                [(.int w s, .scalar ⟨w, s, b1⟩)] (.int .i32 false) =
                CoreCallOutcome.ofExcept
                  (if !IntWidth.beq w w || !(s == s) ||
                      !MirTy.beq (.int .i32 false) (.int .i32 false) then
                    .error .unsupported
                  else .ok (.scalar ⟨.i32, false, truncateBits .i32
                    (BitVec.ofNat 128 (countOnesFrom
                      (truncateBits w b1).toNat w.bitWidth))⟩, m)) := rfl
            rw [beq_self_width, beq_self_eq_true, mirTy_beq_refl] at hE
            exact .inr ⟨_, m, hE, h,
              valOk_of_copyData B W rfl (check_trunc .i32 false _)⟩
      | _ => injection ha
  | [(t1, a1), (t2, a2)], ha, hArgs => by
    exact match hArgs.two with
    | ⟨v1, v2, hvs, h1, h2⟩ => by
      subst hvs
      unfold absIntCore at ha
      dsimp only at ha
      induction hop : intBinOp op with
      | none => rw [hop] at ha; injection ha
      | some q =>
        exact match q, hop with
        | (w, s, rt, nz), hop => by
          rw [hop] at ha
          dsimp only at ha
          induction hg : (isIntOf w s t1 && isIntOf w s t2 && MirTy.beq dstTy rt &&
              (!nz || Nat.blt 0 a2.lo)) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            subst ha
            have g3 := bool_and_left hg
            have g2 := bool_and_left g3
            have e1 := isIntOf_eq (bool_and_left g2)
            have e2 := isIntOf_eq (bool_and_right g2)
            have e3 := mirTy_beq_sound _ _ (bool_and_right g3)
            have hNz := bool_and_right hg
            subst e1
            subst e2
            subst e3
            exact match int_check_inv h1.check, int_check_inv h2.check with
            | ⟨b1, hv1, hw1⟩, ⟨b2, hv2, hw2⟩ => by
              subst hv1
              subst hv2
              exact match intBinOp_exec hop m body h1.check h2.check hw2
                  (fun hz hs => by
                    subst hs
                    rw [hz] at hNz
                    exact Nat.lt_of_lt_of_le ((nat_blt_iff _ _).mp hNz)
                      h2.interval.1) with
              | ⟨hrt, v, hE, hv⟩ => by
                exact .inr ⟨v, m, hE, h, valOk_of_copyData B W hrt hv⟩

end

end Anneal.AutoV2
