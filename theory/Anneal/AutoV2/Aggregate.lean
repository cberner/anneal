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
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.ScalarRvalue

public section

/-!
# Moves and aggregates (`Anneal.AutoV2.Aggregate`)

Transfer functions for `use`, for the constructors of tuples, structs, arrays,
ranges and options, and for reading the discriminant of an `Option` or of an
enum behind a reference.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The value does not refer to a local. -/
@[expose] def AV.isFree : AV → Bool
  | .own _ | .ownSlice _ _ | .rel (.raw _) => false
  | .pair a b => a.isFree && b.isFree
  | _ => true

/-- Types of arguments, if none refers to a local. -/
@[expose] def freeTys : List (MirTy × AV) → Option (List MirTy)
  | [] => some []
  | (ty, a) :: as =>
    match a.isFree with
    | false => none
    | true =>
      match freeTys as with
      | some ts => some (ty :: ts)
      | none => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A value that refers to no local is valid in the snapshot. -/
theorem AVOk.free : ∀ {a : AV} {ty : MirTy} {v : Val}, a.isFree = true →
    AVOk W B tys ls ty a v → ValOk B W ty v
  | .any, _, _, _, h => h
  | .apart, _, _, _, h => h.1
  | .table _ _ _, _, _, _, h => h.1
  | .tag _ _, _, _, _, h => h.1
  | .range _ _, _, _, _, ⟨_, _, ht, _, hc, _, _⟩ => by
    subst ht
    exact valOk_of_copyData B W rfl hc
  | .bool _, _, _, _, ⟨ht, hv⟩ => by
    subst ht
    subst hv
    exact .plain rfl rfl
  | .test _ _ _ _ _, _, _, _, ⟨ht, _, _, _, hv, _⟩ => by
    subst ht
    subst hv
    exact .plain rfl rfl
  | .variant _, _, _, _, h => h.1
  | .discr k, _, _, _, h => by
    have hc := AVOk.check (a := .discr k) h
    exact match h with
    | ⟨ht, _⟩ => by
      subst ht
      exact valOk_of_copyData B W rfl hc
  | .discrAt k d n, _, _, _, h => by
    have hc := AVOk.check (a := .discrAt k d n) h
    exact match h with
    | ⟨ht, _⟩ => by
      subst ht
      exact valOk_of_copyData B W rfl hc
  | .rel (.len _), _, _, _, ⟨_, ht, _, hc, _⟩
  | .rel (.idx _), _, _, _, ⟨_, _, ht, _, hc, _⟩ => by
    subst ht
    exact valOk_of_copyData B W rfl hc
  | .rel (.below _ _), _, _, _, ⟨_, _, _, ht, hv, _⟩ => by
    subst ht
    subst hv
    exact .plain rfl rfl
  | .rel (.raw _), _, _, hf, _ => by injection hf
  | .own _, _, _, hf, _ => by injection hf
  | .ownSlice _ _, _, _, hf, _ => by injection hf
  | .pair a b, _, _, hf, ⟨_, _, _, _, ht, hv, h1, h2⟩ => by
    subst ht
    subst hv
    exact .tuple ⟨AVOk.free (bool_and_left hf) h1,
      AVOk.free (bool_and_right hf) h2, True.intro⟩

theorem ArgsOk.free : ∀ {args : List (MirTy × AV)} {vs : List (MirTy × Val)}
    {ts : List MirTy}, freeTys args = some ts → ArgsOk W B tys ls args vs →
    ValsOk B W ts (argValues vs) ∧ typedArgsMatchV2 vs ts = true
  | [], [], ts, hf, _ => by
    injection hf with hf
    subst hf
    exact ⟨True.intro, rfl⟩
  | [], _ :: _, _, _, h => by induction h
  | _ :: _, [], _, _, h => by induction h
  | (ty, a) :: as, (ty', v) :: vs, ts, hf, h => by
    exact match h with
    | ⟨ht, hAV, hRest⟩ => by
      subst ht
      unfold freeTys at hf
      induction h1 : a.isFree with
      | false => rw [h1] at hf; injection hf
      | true =>
        rw [h1] at hf
        induction h2 : freeTys as with
        | none => rw [h2] at hf; injection hf
        | some ts' =>
          rw [h2] at hf
          injection hf with hf
          subst hf
          have hR := ArgsOk.free h2 hRest
          refine ⟨⟨hAV.free h1, hR.1⟩, ?_⟩
          change (MirTy.beq ty' ty' && typedArgsMatchV2 vs ts') = true
          rw [mirTy_beq_refl, hR.2]
          rfl

/-! ## Moves -/

/-- Whether `use` may also check that the references in the value are valid. -/
@[expose] noncomputable def retagOk (st : List AS) (ty : MirTy) (a : AV) :
    Bool :=
  !tyHasDynV2 ty &&
    match a with
    | .any | .apart | .table _ _ _ => isRetagTy ty
    | .own j =>
      match Trusted.MirSemantics.getElem? st j with
      | some (.cell _) => true
      | _ => false
    | _ => false

/-- Description of a moved or copied value of type `dstTy`, and the frame after
the operand. -/
@[expose] noncomputable def absUse (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (retag : Bool) (opnd : Operand) :
    Option (AV × List AS) :=
  match absOperand tys st opnd with
  | none => none
  | some (ty, a, st1) =>
    if MirTy.beq ty dstTy && (!retag || retagOk st1 ty a) then some (a, st1)
    else none

theorem absUse_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {opnd : Operand}
    {dstTy : MirTy} {retag : Bool} {a : AV} {st' : List AS}
    (ha : absUse tys st dstTy retag opnd = some (a, st')) :
    RvalOk W B tys vt ls m dstTy
      (if retag then .useRetag opnd else .use opnd) a st' := by
  unfold absUse at ha
  induction h1 : absOperand tys st opnd with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (ty, a1, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      induction hg : (MirTy.beq ty dstTy && (!retag || retagOk st1 ty a1)) with
      | false => rw [hg] at ha; injection ha
      | true =>
        rw [hg] at ha
        injection ha with ha
        injection ha with h2 h3
        subst h2
        subst h3
        have hBeq := bool_and_left hg
        have hTy := mirTy_beq_sound _ _ hBeq
        subst hTy
        exact match absOperand_ok hSup h h1 with
        | ⟨v, ls1, he, hF, hAV, _⟩ => by
          refine ⟨v, ls1, m, ?_, hF, hAV⟩
          induction retag with
          | false =>
            change evalRvalueV2 tys ls m ty (.use opnd) vt = _
            unfold evalRvalueV2
            dsimp only
            rw [he]
            dsimp only
            rw [hBeq]
            rfl
          | true =>
            have hR : retagOk st1 ty a1 = true := bool_and_right hg
            have hValid : refsValidInMem m ty v = true := by
              unfold retagOk at hR
              have hR' := bool_and_right hR
              induction a1 with
              | any => exact (ValOk.ext hF.ext hAV).refsValid hR'
              | apart => exact (ValOk.ext hF.ext hAV.1).refsValid hR'
              | table lo hi n =>
                exact (ValOk.ext hF.ext hAV.1).refsValid hR'
              | own j =>
                dsimp only at hR'
                induction hs : Trusted.MirSemantics.getElem? st1 j with
                | none => rw [hs] at hR'; injection hR'
                | some s =>
                  rw [hs] at hR'
                  induction s with
                  | cell b =>
                    exact match hAV with
                    | ⟨mu, pt, aid, hty, hB, ht, hl, hv⟩ => by
                      subst hty
                      subst hv
                      exact ref_refsValid (own_refValid hF mu ht hs hB hl)
                  | _ => injection hR'
              | _ => injection hR'
            have hDyn := bool_and_left hR
            change evalRvalueV2 tys ls m ty (.useRetag opnd) vt = _
            unfold evalRvalueV2
            dsimp only
            rw [he]
            dsimp only
            rw [hBeq, hDyn]
            change (if !(refsValidInMem m ty v) then _ else _) = _
            rw [hValid]
            rfl

/-! ## Aggregates -/

/-- Description of a tuple of type `dstTy`. -/
@[expose] noncomputable def absTuple (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (ops : List Operand) : Option (AV × List AS) :=
  match asTuple dstTy, absArgs tys st ops with
  | some fs, some (args, st1) =>
    match freeTys args with
    | some ts => if MirTy.beqList ts fs then some (.any, st1) else none
    | none =>
      match args with
      | [(t1, a1), (t2, a2)] =>
        if MirTy.beqList [t1, t2] fs then some (.pair a1 a2, st1) else none
      | _ => none
  | _, _ => none

theorem absTuple_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {ops : List Operand}
    {dstTy : MirTy} {a : AV} {st' : List AS}
    (ha : absTuple tys st dstTy ops = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateTuple ops) a st' := by
  unfold absTuple at ha
  induction hT : asTuple dstTy with
  | none => rw [hT] at ha; injection ha
  | some fs =>
    have hD := asTuple_eq hT
    subst hD
    rw [hT] at ha
    induction h1 : absArgs tys st ops with
    | none => rw [h1] at ha; injection ha
    | some r =>
      exact match r, h1 with
      | (args, st1), h1 => by
        rw [h1] at ha
        dsimp only at ha
        exact match absArgs_ok hSup h h1 with
        | ⟨vs, ls1, he, hF, hArgs, _⟩ => by
          have hE : checkValV2List (argValues vs) fs = true →
              evalRvalueV2 tys ls m (.tuple fs) (.aggregateTuple ops) vt =
                .ok (.tuple (argValues vs), ls1, m) := by
            intro hc
            unfold evalRvalueV2
            dsimp only
            rw [he]
            dsimp only
            rw [hc]
            rfl
          induction h2 : freeTys args with
          | some ts =>
            rw [h2] at ha
            dsimp only at ha
            induction h3 : MirTy.beqList ts fs with
            | false => rw [h3] at ha; injection ha
            | true =>
              rw [h3] at ha
              injection ha with ha
              injection ha with h4 h5
              subst h4
              subst h5
              have h6 := mirTy_beqList_sound _ _ h3
              subst h6
              have hV := (hArgs.free h2).1
              exact ⟨_, ls1, m, hE (ValsOk.check hV), hF, .tuple hV⟩
          | none =>
            rw [h2] at ha
            dsimp only at ha
            exact match args, ha, hArgs with
            | [], ha, _ => by injection ha
            | [_], ha, _ => by injection ha
            | _ :: _ :: _ :: _, ha, _ => by injection ha
            | [(t1, a1), (t2, a2)], ha, hArgs => by
              dsimp only at ha
              induction h3 : MirTy.beqList [t1, t2] fs with
              | false => rw [h3] at ha; injection ha
              | true =>
                rw [h3] at ha
                injection ha with ha
                injection ha with h4 h5
                subst h4
                subst h5
                have h6 := mirTy_beqList_sound _ _ h3
                subst h6
                exact match vs, hArgs with
                | [], hArgs => by induction hArgs
                | [_], hArgs => by induction hArgs.2.2
                | _ :: _ :: _ :: _, hArgs => by induction hArgs.2.2.2.2
                | [(t1', v1), (t2', v2)], hArgs => by
                  exact match hArgs with
                  | ⟨ht1, hv1, ht2, hv2, _⟩ => by
                    refine ⟨_, ls1, m, hE ?_, hF,
                      ⟨t1, t2, v1, v2, rfl, rfl, hv1, hv2⟩⟩
                    change (checkValV2 v1 t1 && (checkValV2 v2 t2 && true)) =
                      true
                    rw [hv1.check, hv2.check]
                    rfl

/-- Description of a struct of type `dstTy`. -/
@[expose] noncomputable def absStruct (tys : List MirTy) (st : List AS)
    (dstTy structTy : MirTy) (ops : List Operand) : Option (AV × List AS) :=
  match asStruct structTy, absArgs tys st ops with
  | some (_, fs), some (args, st1) =>
    match freeTys args with
    | some ts =>
      if MirTy.beqList ts fs && MirTy.beq dstTy structTy then some (.any, st1)
      else none
    | none => none
  | _, _ => none

theorem absStruct_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {ops : List Operand}
    {dstTy structTy : MirTy} {a : AV} {st' : List AS}
    (ha : absStruct tys st dstTy structTy ops = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateStruct structTy ops) a st' := by
  unfold absStruct at ha
  induction hT : asStruct structTy with
  | none => rw [hT] at ha; injection ha
  | some p =>
    exact match p, hT with
    | (l, fs), hT => by
      have hD := asStruct_eq hT
      subst hD
      rw [hT] at ha
      induction h1 : absArgs tys st ops with
      | none => rw [h1] at ha; injection ha
      | some r =>
        exact match r, h1 with
        | (args, st1), h1 => by
          rw [h1] at ha
          dsimp only at ha
          exact match absArgs_ok hSup h h1 with
          | ⟨vs, ls1, he, hF, hArgs, _⟩ => by
            induction h2 : freeTys args with
            | none => rw [h2] at ha; injection ha
            | some ts =>
              rw [h2] at ha
              dsimp only at ha
              induction h3 : (MirTy.beqList ts fs &&
                  MirTy.beq dstTy (.struct_ l fs)) with
              | false => rw [h3] at ha; injection ha
              | true =>
                rw [h3] at ha
                injection ha with ha
                injection ha with h4 h5
                subst h4
                subst h5
                have h6 := mirTy_beqList_sound _ _ (bool_and_left h3)
                subst h6
                have hEq := bool_and_right h3
                have h7 := mirTy_beq_sound _ _ hEq
                subst h7
                have hV := hArgs.free h2
                refine ⟨.tuple (argValues vs), ls1, m, ?_, hF, .struct_ hV.1⟩
                unfold evalRvalueV2
                dsimp only
                rw [hEq, he]
                dsimp only
                rw [hV.2, ValsOk.check hV.1]
                rfl

/-- Every type is `ty`. -/
@[expose] noncomputable def allTys (ty : MirTy) : List MirTy → Bool
  | [] => true
  | t :: ts => MirTy.beq t ty && allTys ty ts

/-- Description of an array of integers of type `dstTy`. -/
@[expose] noncomputable def absArray (tys : List MirTy) (st : List AS)
    (dstTy elemTy : MirTy) (ops : List Operand) : Option (AV × List AS) :=
  match asInt elemTy, absArgs tys st ops with
  | some _, some (args, st1) =>
    match freeTys args with
    | some ts =>
      if allTys elemTy ts && MirTy.beq dstTy (.array elemTy ops.length) then
        some (.any, st1)
      else none
    | none => none
  | _, _ => none

theorem uniform_of_vals {ty : MirTy} : ∀ {ts : List MirTy} {vs : List Val},
    allTys ty ts = true → ValsOk B W ts vs →
    checkValUniformV2 (fun v => checkValV2 v ty) vs = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by induction h
  | _ :: _, [], _, h => by induction h
  | t :: ts, v :: vs, ha, h => by
    have ht := mirTy_beq_sound _ _ (bool_and_left ha)
    subst ht
    change (checkValV2 v t && checkValUniformV2 _ vs) = true
    rw [ValOk.check h.1, uniform_of_vals (bool_and_right ha) h.2]
    rfl

theorem evalArgs_length : ∀ {ops : List Operand} {ls ls' : List LocalSlot}
    {m m' : MemoryState} {vs : List (MirTy × Val)},
    evalArgOperandsV2 tys ls m ops = .ok (vs, ls', m') →
      (argValues vs).length = ops.length
  | [], ls, ls', m, m', vs, h => by
    injection h with h
    injection h with h _
    subst h
    rfl
  | op :: ops, ls, ls', m, m', vs, h => by
    unfold evalArgOperandsV2 at h
    induction h1 : evalOperandToSlotV2 tys ls m op with
    | error k => rw [h1] at h; injection h
    | ok r =>
      exact match r, h1 with
      | (ty, none, ls1, m1), h1 => by rw [h1] at h; injection h
      | (ty, some v, ls1, m1), h1 => by
        rw [h1] at h
        dsimp only at h
        induction h2 : evalArgOperandsV2 tys ls1 m1 ops with
        | error k => rw [h2] at h; injection h
        | ok q =>
          exact match q, h2 with
          | (rest, ls2, m2), h2 => by
            rw [h2] at h
            injection h with h
            injection h with h _
            subst h
            exact congrArg Nat.succ (evalArgs_length h2)

theorem absArray_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {ops : List Operand}
    {dstTy elemTy : MirTy} {a : AV} {st' : List AS}
    (ha : absArray tys st dstTy elemTy ops = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateArray elemTy ops) a st' := by
  unfold absArray at ha
  induction hT : asInt elemTy with
  | none => rw [hT] at ha; injection ha
  | some p =>
    exact match p, hT with
    | (w, s), hT => by
      have hD := asInt_eq hT
      subst hD
      rw [hT] at ha
      induction h1 : absArgs tys st ops with
      | none => rw [h1] at ha; injection ha
      | some r =>
        exact match r, h1 with
        | (args, st1), h1 => by
          rw [h1] at ha
          dsimp only at ha
          exact match absArgs_ok hSup h h1 with
          | ⟨vs, ls1, he, hF, hArgs, _⟩ => by
            induction h2 : freeTys args with
            | none => rw [h2] at ha; injection ha
            | some ts =>
              rw [h2] at ha
              dsimp only at ha
              induction h3 : (allTys (.int w s) ts &&
                  MirTy.beq dstTy (.array (.int w s) ops.length)) with
              | false => rw [h3] at ha; injection ha
              | true =>
                rw [h3] at ha
                injection ha with ha
                injection ha with h4 h5
                subst h4
                subst h5
                have h7 := mirTy_beq_sound _ _ (bool_and_right h3)
                subst h7
                have hV := hArgs.free h2
                have hU := uniform_of_vals (bool_and_left h3) hV.1
                have hC : checkValV2 (.array (argValues vs))
                    (.array (.int w s) ops.length) = true := by
                  change (Nat.beq (argValues vs).length ops.length &&
                    checkValUniformV2 (fun v => checkValV2 v (.int w s))
                      (argValues vs)) = true
                  rw [evalArgs_length he, nat_beq_refl, hU]
                  rfl
                refine ⟨.array (argValues vs), ls1, m, ?_, hF,
                  valOk_of_copyData B W rfl hC⟩
                unfold evalRvalueV2
                dsimp only
                rw [mirTy_beq_refl, nat_beq_refl, he]
                dsimp only
                rw [hU]
                rfl

/-- Description of a `Range<usize>`. -/
@[expose] noncomputable def absRange (tys : List MirTy) (st : List AS)
    (dstTy elemTy : MirTy) (op1 op2 : Operand) : Option (AV × List AS) :=
  match absOperand tys st op1 with
  | none => none
  | some (t1, _, st1) =>
    match absOperand tys st1 op2 with
    | none => none
    | some (t2, _, st2) =>
      if isUsize elemTy && isRangeTy dstTy && (isUsize t1 && isUsize t2) then
        some (.any, st2)
      else none

theorem absRange_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {op1 op2 : Operand}
    {dstTy elemTy : MirTy} {a : AV} {st' : List AS}
    (ha : absRange tys st dstTy elemTy op1 op2 = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateRange elemTy op1 op2) a st' := by
  unfold absRange at ha
  induction h1 : absOperand tys st op1 with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (t1, a1, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      induction h2 : absOperand tys st1 op2 with
      | none => rw [h2] at ha; injection ha
      | some q =>
        exact match q, h2 with
        | (t2, a2, st2), h2 => by
          rw [h2] at ha
          dsimp only at ha
          induction hg : (isUsize elemTy && isRangeTy dstTy &&
              (isUsize t1 && isUsize t2)) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            injection ha with h3 h4
            subst h3
            subst h4
            have hL := bool_and_left hg
            have hR := bool_and_right hg
            have e1 := isUsize_eq (bool_and_left hL)
            have e2 := isRangeTy_eq (bool_and_right hL)
            have e3 := isUsize_eq (bool_and_left hR)
            have e4 := isUsize_eq (bool_and_right hR)
            subst e1
            subst e2
            subst e3
            subst e4
            exact match absOperand_ok hSup h h1 with
            | ⟨v1, ls1, he1, hF1, hA1, _⟩ => by
              exact match absOperand_ok hSup hF1 h2 with
              | ⟨v2, ls2, he2, hF2, hA2, _⟩ => by
                exact match int_check_inv hA1.check, int_check_inv
                      hA2.check with
                | ⟨b1, hv1, _⟩, ⟨b2, hv2, _⟩ => by
                  subst hv1
                  subst hv2
                  refine ⟨.range (UInt64.ofNat b1.toNat)
                    (UInt64.ofNat b2.toNat), ls2, m, ?_, hF2, .plain rfl rfl⟩
                  unfold evalRvalueV2
                  dsimp only
                  rw [mirTy_beq_refl, he1]
                  dsimp only
                  rw [he2]
                  rfl

/-- Description of a `RangeTo<usize>` or a `RangeFrom<usize>`, whose type is
`ty`. -/
@[expose] noncomputable def absHalfRange (tys : List MirTy) (st : List AS)
    (dstTy elemTy ty : MirTy) (op : Operand) : Option (AV × List AS) :=
  match absOperand tys st op with
  | none => none
  | some (t, _, st1) =>
    if isUsize elemTy && MirTy.beq dstTy ty && isUsize t then some (.any, st1)
    else none

/-- What `absHalfRange` says about the operand. -/
theorem absHalfRange_inv (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {op : Operand} {dstTy elemTy ty : MirTy}
    {a : AV} {st' : List AS}
    (ha : absHalfRange tys st dstTy elemTy ty op = some (a, st')) :
    elemTy = .int .isize false ∧ dstTy = ty ∧ a = .any ∧
      ∃ bits ls1, evalOperandToSlotV2 tys ls m op =
        .ok (.int .isize false, some (.scalar ⟨.isize, false, bits⟩), ls1,
          m) ∧ FrameOk W B tys st' ls1 m := by
  unfold absHalfRange at ha
  induction h1 : absOperand tys st op with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (t, a1, st1), h1 => by
      rw [h1] at ha
      dsimp only at ha
      induction hg : (isUsize elemTy && MirTy.beq dstTy ty && isUsize t) with
      | false => rw [hg] at ha; injection ha
      | true =>
        rw [hg] at ha
        injection ha with ha
        injection ha with h3 h4
        subst h3
        subst h4
        have hL := bool_and_left hg
        have e1 := isUsize_eq (bool_and_right hg)
        subst e1
        exact match absOperand_ok hSup h h1 with
        | ⟨v1, ls1, he1, hF1, hA1, _⟩ => by
          exact match int_check_inv hA1.check with
          | ⟨b1, hv1, _⟩ => by
            subst hv1
            exact ⟨isUsize_eq (bool_and_left hL),
              mirTy_beq_sound _ _ (bool_and_right hL), rfl, b1, ls1, he1, hF1⟩

theorem absRangeTo_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {op : Operand}
    {dstTy elemTy : MirTy} {a : AV} {st' : List AS}
    (ha : absHalfRange tys st dstTy elemTy (.rangeTo (.int .isize false)) op =
      some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateRangeTo elemTy op) a st' := by
  exact match absHalfRange_inv hSup h ha with
  | ⟨h1, h2, h3, bits, ls1, he, hF⟩ => by
    subst h1
    subst h2
    subst h3
    refine ⟨.rangeTo (UInt64.ofNat bits.toNat), ls1, m, ?_, hF, .plain rfl rfl⟩
    unfold evalRvalueV2
    dsimp only
    rw [mirTy_beq_refl, he]
    rfl

theorem absRangeFrom_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {op : Operand}
    {dstTy elemTy : MirTy} {a : AV} {st' : List AS}
    (ha : absHalfRange tys st dstTy elemTy (.rangeFrom (.int .isize false)) op =
      some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateRangeFrom elemTy op) a st' := by
  exact match absHalfRange_inv hSup h ha with
  | ⟨h1, h2, h3, bits, ls1, he, hF⟩ => by
    subst h1
    subst h2
    subst h3
    refine ⟨.rangeFrom (UInt64.ofNat bits.toNat), ls1, m, ?_, hF,
      .plain rfl rfl⟩
    unfold evalRvalueV2
    dsimp only
    rw [mirTy_beq_refl, he]
    rfl

/-- Description of an `Option` of type `dstTy`. -/
@[expose] noncomputable def absOption (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (i : Nat) (innerTy : MirTy) (payload : Option Operand) :
    Option (AV × List AS) :=
  if MirTy.beq dstTy (.option innerTy) then
    match i, payload with
    | 0, none => some (.variant 0, st)
    | 1, some op =>
      match absOperand tys st op with
      | none => none
      | some (ty, a, st1) =>
        if MirTy.beq ty innerTy && a.isFree then some (.variant 1, st1)
        else none
    | _, _ => none
  else none

theorem absOption_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {vt : List VTableDesc} {i : Nat}
    {payload : Option Operand} {dstTy innerTy : MirTy} {a : AV}
    {st' : List AS}
    (ha : absOption tys st dstTy i innerTy payload = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.aggregateOption i innerTy payload) a
      st' := by
  unfold absOption at ha
  induction hB : MirTy.beq dstTy (.option innerTy) with
  | false => rw [hB] at ha; injection ha
  | true =>
    rw [hB] at ha
    have hD := mirTy_beq_sound _ _ hB
    subst hD
    exact match i, payload, ha with
    | 0, some _, ha => by injection ha
    | 1, none, ha => by injection ha
    | n + 2, none, ha => by injection ha
    | n + 2, some _, ha => by injection ha
    | 0, none, ha => by
      injection ha with ha
      injection ha with h1 h2
      subst h1
      subst h2
      refine ⟨.optionVal none, ls, m, ?_, h, ⟨.ofNone, rfl⟩⟩
      unfold evalRvalueV2
      dsimp only
      rw [hB]
      rfl
    | 1, some op, ha => by
      change (match absOperand tys st op with
        | none => none
        | some (ty, a, st1) =>
          if MirTy.beq ty innerTy && a.isFree then some (AV.variant 1, st1)
          else none) = some (a, st') at ha
      induction h1 : absOperand tys st op with
      | none => rw [h1] at ha; injection ha
      | some r =>
        exact match r, h1 with
        | (ty, a1, st1), h1 => by
          rw [h1] at ha
          dsimp only at ha
          induction hg : (MirTy.beq ty innerTy && a1.isFree) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            injection ha with h2 h3
            subst h2
            subst h3
            have hEq := bool_and_left hg
            have hT := mirTy_beq_sound _ _ hEq
            subst hT
            exact match absOperand_ok hSup h h1 with
            | ⟨v, ls1, he, hF, hAV, _⟩ => by
              refine ⟨.optionVal (some v), ls1, m, ?_, hF,
                ⟨.ofSome (hAV.free (bool_and_right hg)), rfl⟩⟩
              unfold evalRvalueV2
              dsimp only
              rw [hB]
              change (match evalOperandToSlotV2 tys ls m op with
                | .error k => Except.error k
                | .ok (pTy, some pVal, locals1, mem1) =>
                  if !MirTy.beq pTy ty || !checkValV2 pVal ty then
                    Except.error FaultKind.unsupported
                  else
                    Except.ok (Val.optionVal (some pVal), locals1, mem1)
                | .ok (_, none, _, _) => Except.error FaultKind.undefined) = _
              rw [he]
              dsimp only
              rw [hEq, hAV.check]
              rfl

/-! ## Discriminants -/

/-- Description of the discriminant of the `Option` in a local, or of the enum
behind the reference in a local. -/
@[expose] noncomputable def absDiscr (tys : List MirTy) (st : List AS)
    (dstTy : MirTy) (place : Place) : Option (AV × List AS) :=
  match place.projection with
  | .deref :: fs =>
    match Trusted.MirSemantics.getElem? tys place.localId,
        Trusted.MirSemantics.getElem? st place.localId with
    | some ty, some s =>
      match absTag place.localId ty s fs dstTy with
      | some a => some (a, st)
      | none => none
    | _, _ => none
  | _ :: _ => none
  | [] =>
    match Trusted.MirSemantics.getElem? tys place.localId,
        Trusted.MirSemantics.getElem? st place.localId with
    | some ty, some (.val a) =>
      if (asOption ty).isSome && a.isFree &&
          MirTy.beq dstTy (.int .isize true) then
        some (.discr place.localId, st)
      else none
    | _, _ => none

theorem ValOk.is_option {t : MirTy} {v : Val} (h : ValOk B W (.option t) v) :
    ∃ o, v = .optionVal o :=
  match h.option_inv with
  | .inl hv => ⟨none, hv⟩
  | .inr ⟨x, hv, _⟩ => ⟨some x, hv⟩

theorem absDiscr_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {place : Place} {dstTy : MirTy} {a : AV} {st' : List AS}
    (ha : absDiscr tys st dstTy place = some (a, st')) :
    RvalOk W B tys vt ls m dstTy (.discriminant place) a st' := by
  exact match place, ha with
  | ⟨k, .field _ _ :: _⟩, ha | ⟨k, .index _ :: _⟩, ha
  | ⟨k, .constantIndex _ _ _ :: _⟩, ha | ⟨k, .subslice _ _ _ :: _⟩, ha
  | ⟨k, .downcast _ :: _⟩, ha | ⟨k, .unsupported :: _⟩, ha => by injection ha
  | ⟨k, .deref :: fs⟩, ha => by
    unfold absDiscr at ha
    dsimp only at ha
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some ty =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        dsimp only at ha
        induction h1 : absTag k ty s fs dstTy with
        | none => rw [h1] at ha; injection ha
        | some b =>
          rw [h1] at ha
          injection ha with ha
          injection ha with h2 h3
          subst h2
          subst h3
          exact match absTag_ok h hty hst h1 vt with
          | ⟨v, hE, hAV⟩ => by exact ⟨v, ls, m, hE, h, hAV⟩
  | ⟨k, []⟩, ha => by
    unfold absDiscr at ha
    dsimp only at ha
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some ty =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        induction s with
        | val b =>
          dsimp only at ha
          induction hg : ((asOption ty).isSome && b.isFree &&
              MirTy.beq dstTy (.int .isize true)) with
          | false => rw [hg] at ha; injection ha
          | true =>
            rw [hg] at ha
            injection ha with ha
            injection ha with h1 h2
            subst h1
            subst h2
            have hL := bool_and_left hg
            have hEq := bool_and_right hg
            have hD := mirTy_beq_sound _ _ hEq
            subst hD
            induction ho : asOption ty with
            | none => rw [ho] at hL; injection hL
            | some t =>
              have hT := asOption_eq ho
              subst hT
              exact match h.slot hty hst with
              | ⟨sl, hl, v, hsl, hAV⟩ => by
                subst hsl
                exact match (hAV.free (bool_and_right hL)).is_option with
                | ⟨o, hv⟩ => by
                  subst hv
                  have hE : ∀ i, variantOf (.optionVal o) = some i →
                      evalRvalueV2 tys ls m (.int .isize true)
                        (.discriminant ⟨k, []⟩) vt =
                      .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 i⟩, ls,
                        m) := by
                    intro i hi
                    unfold evalRvalueV2
                    dsimp only
                    rw [hty, hl]
                    induction o with
                    | none => injection hi with hi; subst hi; rfl
                    | some x => injection hi with hi; subst hi; rfl
                  induction o with
                  | none =>
                    exact ⟨_, ls, m, hE 0 rfl, h, rfl, t, none, 0, hty, hl,
                      rfl, rfl⟩
                  | some x =>
                    exact ⟨_, ls, m, hE 1 rfl, h, rfl, t, some x, 1, hty, hl,
                      rfl, rfl⟩
        | _ => injection ha

end

end Anneal.AutoV2
