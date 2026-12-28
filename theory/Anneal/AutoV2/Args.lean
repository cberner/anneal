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
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Operand

public section

/-!
# Operands and argument lists (`Anneal.AutoV2.Args`)

`absOperand` extends `absPlace` to moves and constants, and `absArgs` evaluates
a list of operands from left to right. A move empties its local, so facts that
earlier arguments recorded about it are forgotten. A move of the payload of an
`Option` leaves a local that cannot be read (`absPayload`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The slot of a live local that holds no value. A local of type `()` always
holds its only value. -/
@[expose] def liveAS : MirTy → AS
  | .unit => .val .any
  | .enum _ => .junk
  | _ => .raw

/-- Description of a constant integer or boolean. -/
@[expose] noncomputable def avOfVal : Val → AV
  | .scalar sv => if sv.signed then .any else .range sv.bits.toNat sv.bits.toNat
  | .bool b => .bool b
  | _ => .any

/-- Type and description of a constant operand. -/
@[expose] noncomputable def absConst (c : ConstOperand) :
    Option (MirTy × AV) :=
  match c.lit with
  | .scalar _ =>
    if (asInt c.ty).isSome || isBoolTy c.ty then
      match evalConstLit c.ty c.lit with
      | .ok v => if checkValV2 v c.ty then some (c.ty, avOfVal v) else none
      | .error _ => none
    else none
  | .zeroSized => if isUnitTy c.ty then some (.unit, .any) else none
  | .rodataBytes bytes =>
    match asIntArray c.ty with
    | some (w, _, n) =>
      if isSliceAllInit (bytes.map rodataByteToAllocByte) &&
          Nat.beq (bytes.map rodataByteToAllocByte).length
            (n * (intLayout w).size) then
        some (c.ty, .any)
      else none
    | none => none
  | _ => none

/-- Type and description of the payload that a move takes out of the `Option` in
local `k`, and the frame that remains. -/
@[expose] noncomputable def absPayload (tys : List MirTy) (st : List AS)
    (k : LocalId) : List ProjectionElem → Option (MirTy × AV × List AS)
  | [.downcast vi, .field fi fty] =>
    match Trusted.MirSemantics.getElem? tys k,
        Trusted.MirSemantics.getElem? st k with
    | some ty, some s =>
      match asOption ty with
      | none => none
      | some t =>
        match s with
        | .val (.variant 1) =>
          if Nat.beq vi 1 && Nat.beq fi 0 && MirTy.beq t fty then
            some (t, .any, setSlot k .junk st)
          else none
        | _ => none
    | _, _ => none
  | [.downcast vi, .field fi pty, .field i fty] =>
    match Trusted.MirSemantics.getElem? tys k,
        Trusted.MirSemantics.getElem? st k with
    | some ty, some s =>
      match absItem ty s vi fi i pty fty with
      | some t => some (t, .any, setSlot k (s.take i) st)
      | none => none
    | _, _ => none
  | _ => none

/-- Type and description of an operand, and the frame after its evaluation. -/
@[expose] noncomputable def absOperand (tys : List MirTy) (st : List AS) :
    Operand → Option (MirTy × AV × List AS)
  | .copy place =>
    match absPlace tys st place with
    | some (ty, a) => some (ty, a, st)
    | none => none
  | .move place =>
    match place.projection with
    | [] =>
      match Trusted.MirSemantics.getElem? tys place.localId,
          Trusted.MirSemantics.getElem? st place.localId with
      | some ty, some (.val a) =>
        match a.forget place.localId with
        | some a' => some (ty, a', setSlot place.localId (liveAS ty) st)
        | none => none
      | _, _ => none
    | p :: ps => absPayload tys st place.localId (p :: ps)
  | .constant c =>
    match absConst c with
    | some (ty, a) => some (ty, a, st)
    | none => none

/-- Forget what `a` says about the locals that `ops` move out of. -/
@[expose] noncomputable def forgetMoved : List Operand → AV → Option AV
  | [], a => some a
  | .move place :: ops, a =>
    match a.forget place.localId with
    | some a' => forgetMoved ops a'
    | none => none
  | .copy _ :: ops, a => forgetMoved ops a
  | .constant _ :: ops, a => forgetMoved ops a

/-- Types and descriptions of a list of operands, and the frame after their
evaluation from left to right. -/
@[expose] noncomputable def absArgs (tys : List MirTy) :
    List AS → List Operand → Option (List (MirTy × AV) × List AS)
  | st, [] => some ([], st)
  | st, op :: ops =>
    match absOperand tys st op with
    | none => none
    | some (ty, a, st1) =>
      match absArgs tys st1 ops with
      | none => none
      | some (rest, st2) =>
        match forgetMoved ops a with
        | none => none
        | some a' => some ((ty, a') :: rest, st2)

/-- Each value is described by its type and `AV`. -/
@[expose] def ArgsOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (ls : List LocalSlot) : List (MirTy × AV) → List (MirTy × Val) → Prop
  | [], [] => True
  | (ty, a) :: as, (ty', v) :: vs =>
    ty' = ty ∧ AVOk W B tys ls ty a v ∧ ArgsOk W B tys ls as vs
  | _, _ => False

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem enumSlot_ne (ety : EnumTy) (mp : MemPlace) :
    liveUninitSlot (.enum ety) ≠ .indirect mp := by
  intro h
  have h' : (if isZstEnumTy ety then
      LocalSlot.immediate (some (Val.enumVal ety 0))
    else LocalSlot.immediate none) = .indirect mp := h
  induction hz : isZstEnumTy ety with
  | true => rw [hz] at h'; injection h'
  | false => rw [hz] at h'; injection h'

theorem liveSlot_ok (ty : MirTy) :
    SlotOk W B tys ls m ty (liveAS ty) (liveUninitSlot ty) := by
  cases ty with
  | unit => exact ⟨.unit, rfl, .plain rfl rfl⟩
  | enum ety => exact fun mp => enumSlot_ne ety mp
  | _ => exact ⟨none, rfl⟩

theorem liveSlot_ne_indirect (ty : MirTy) (aid : AllocId) (o : Nat) :
    liveUninitSlot ty ≠ .indirect ⟨aid, o⟩ := by
  intro h
  cases ty with
  | enum ety => exact enumSlot_ne ety _ h
  | _ => injection h

/-- Store a value or an empty slot into a local that is not in memory
afterwards, without touching memory. -/
theorem FrameOk.assign (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} {s : AS} {sl : LocalSlot} {ls' : List LocalSlot}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hls : Trusted.MirSemantics.setElem? ls k sl = some ls')
    (hsl : ∀ aid o, sl ≠ .indirect ⟨aid, o⟩)
    (hs : SlotOk W B tys ls' m ty s sl) :
    FrameOk W B tys (setSlot k s st) ls' m :=
  h.step hty hls (.inl rfl) (fun aid o he => absurd he (hsl aid o)) hs

theorem bool_check_inv {v : Val} (h : checkValV2 v .bool = true) :
    ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | boxPtr p l => induction l <;> injection h
  | optionVal o => induction o <;> injection h
  | _ => injection h

/-- The description of an integer or boolean constant. -/
theorem avOfVal_ok {ty : MirTy} {v : Val}
    (ht : ((asInt ty).isSome || isBoolTy ty) = true)
    (hc : checkValV2 v ty = true) : AVOk W B tys ls ty (avOfVal v) v := by
  induction (bool_or_eq_true_iff _ _).mp ht with
  | inl hi =>
    induction h1 : asInt ty with
    | none => rw [h1] at hi; injection hi
    | some r =>
      exact match r, h1 with
      | (w, s), h1 => by
        have h2 := asInt_eq h1
        subst h2
        exact match int_check_inv hc with
        | ⟨bits, hv, _⟩ => by
          subst hv
          induction s with
          | true => exact .plain rfl hc
          | false =>
            exact ⟨w, bits, rfl, rfl, hc, Nat.le_refl _, Nat.le_refl _⟩
  | inr hb =>
    have h2 := isBoolTy_eq hb
    subst h2
    exact match bool_check_inv hc with
    | ⟨b, hv⟩ => by
      subst hv
      exact ⟨rfl, rfl⟩

/-- `absConst` is sound. -/
theorem absConst_ok {c : ConstOperand} {ty : MirTy} {a : AV}
    (h : absConst c = some (ty, a)) :
    ∃ v, evalOperandToSlotV2 tys ls m (.constant c) =
        .ok (ty, some v, ls, m) ∧ AVOk W B tys ls ty a v := by
  induction c with
  | mk cty lit =>
    unfold absConst at h
    dsimp only at h
    induction lit with
    | scalar bits =>
      dsimp only at h
      induction h1 : ((asInt cty).isSome || isBoolTy cty) with
      | false => rw [h1] at h; injection h
      | true =>
        rw [h1] at h
        induction h2 : evalConstLit cty (.scalar bits) with
        | error k => rw [h2] at h; injection h
        | ok v =>
          rw [h2] at h
          dsimp only at h
          induction h3 : checkValV2 v cty with
          | false => rw [h3] at h; injection h
          | true =>
            rw [h3] at h
            injection h with h
            injection h with h4 h5
            subst h4
            subst h5
            refine ⟨v, ?_, avOfVal_ok h1 h3⟩
            have hE : evalOperandToSlotV2 tys ls m
                (.constant ⟨cty, .scalar bits⟩) =
                match evalConstLit cty (.scalar bits) with
                | .ok v => .ok (cty, some v, ls, m)
                | .error k => .error k := by
              induction (bool_or_eq_true_iff _ _).mp h1 with
              | inl hi =>
                induction h6 : asInt cty with
                | none => rw [h6] at hi; injection hi
                | some r =>
                  exact match r, h6 with
                  | (w, s), h6 => by rw [asInt_eq h6]; rfl
              | inr hb => rw [isBoolTy_eq hb]; rfl
            rw [hE, h2]
    | zeroSized =>
      dsimp only at h
      induction h1 : isUnitTy cty with
      | false => rw [h1] at h; injection h
      | true =>
        rw [h1] at h
        injection h with h
        injection h with h4 h5
        subst h4
        subst h5
        have h2 := isUnitTy_eq h1
        subst h2
        exact ⟨.unit, rfl, .plain rfl rfl⟩
    | rodataBytes bytes =>
      dsimp only at h
      induction h1 : asIntArray cty with
      | none => rw [h1] at h; injection h
      | some r =>
        exact match r, h1 with
        | (w, s, n), h1 => by
          rw [h1] at h
          dsimp only at h
          induction h2 : (isSliceAllInit (bytes.map rodataByteToAllocByte) &&
              Nat.beq (bytes.map rodataByteToAllocByte).length
                (n * (intLayout w).size)) with
          | false => rw [h2] at h; injection h
          | true =>
            rw [h2] at h
            injection h with h
            injection h with h4 h5
            subst h4
            subst h5
            have h3 := asIntArray_eq h1
            subst h3
            exact match init_chunks_decode w s n _ (bool_and_left h2)
                (nat_eq_of_beq (bool_and_right h2)) with
            | ⟨vs, hvs, hl, hu⟩ => by
              have hc : checkValV2 (.array vs) (.array (.int w s) n) =
                  true := by
                change (Nat.beq vs.length n &&
                  checkValUniformV2 (fun v => checkValV2 v (.int w s)) vs) =
                    true
                rw [hl, nat_beq_refl, hu]
                rfl
              refine ⟨.array vs, ?_, valOk_of_copyData B W rfl hc⟩
              have hD : decodeValV2 profileV2TargetEndian (.array (.int w s) n)
                  (bytes.map rodataByteToAllocByte) =
                  .ok (some (.array vs)) := by
                rw [decode_array_eq, bool_and_right h2, hvs]
                rfl
              unfold evalOperandToSlotV2
              change (match decodeValV2 profileV2TargetEndian
                  (.array (.int w s) n)
                  (bytes.map rodataByteToAllocByte) with
                | .ok (some v) => Except.ok (_, some v, ls, m)
                | .ok none => Except.error FaultKind.undefined
                | .error k => Except.error k) = _
              rw [hD]
    | _ => injection h

/-- `absPayload` is sound. -/
theorem absPayload_ok (h : FrameOk W B tys st ls m) {k : LocalId}
    {ps : List ProjectionElem} {ty : MirTy} {a : AV} {st' : List AS}
    (ha : absPayload tys st k ps = some (ty, a, st')) :
    ∃ v ls', readPlaceV2 tys ls m true ⟨k, ps⟩ = .ok (ty, some v, ls', m) ∧
      FrameOk W B tys st' ls' m ∧ AVOk W B tys ls' ty a v ∧
      ∀ j, j ≠ k → Trusted.MirSemantics.getElem? ls' j =
        Trusted.MirSemantics.getElem? ls j := by
  have hMove : ∀ {t fty : MirTy}, MirTy.beq t fty = true →
      Trusted.MirSemantics.getElem? tys k = some (.option t) →
      Trusted.MirSemantics.getElem? st k = some (.val (.variant 1)) →
      ∃ v ls', readPlaceV2 tys ls m true ⟨k, [.downcast 1, .field 0 fty]⟩ =
          .ok (t, some v, ls', m) ∧
        FrameOk W B tys (setSlot k .junk st) ls' m ∧
        AVOk W B tys ls' t .any v ∧
        ∀ j, j ≠ k → Trusted.MirSemantics.getElem? ls' j =
          Trusted.MirSemantics.getElem? ls j := by
    intro t fty hb hty hst
    exact match h.slot hty hst with
    | ⟨sl, hl, v, hv, hAV, hVar⟩ => by
      subst hv
      exact match ValOk.option_inv hAV with
      | .inl hv => by subst hv; injection hVar with hVar; injection hVar
      | .inr ⟨x, hv, hx⟩ => by
        subst hv
        exact match setElem?_spec (LocalSlot.movedEnumDiscr 1) hl with
        | ⟨ls1, hSet, _, hOther, _⟩ => by
          refine ⟨x, ls1, ?_, h.assign hty hSet
            (fun _ _ he => by injection he) (fun _ he => by injection he), hx,
            hOther⟩
          have hItem : optionTupleFieldV2 1 [.field 0 fty] = none := by
            cases fty <;> rfl
          unfold readPlaceV2
          rw [hty, hl]
          dsimp only
          rw [hItem]
          dsimp only
          rw [show resolveIndexProjsV2 tys ls m [.downcast 1, .field 0 fty] =
            .ok [.downcast 1, .field 0 fty] from rfl]
          dsimp only
          rw [project_payload hb]
          dsimp only
          rw [hSet]
          rfl
  have hMain : ∀ {vi fi : Nat} {fty : MirTy},
      absPayload tys st k [.downcast vi, .field fi fty] = some (ty, a, st') →
      ∃ v ls', readPlaceV2 tys ls m true ⟨k, [.downcast vi, .field fi fty]⟩ =
          .ok (ty, some v, ls', m) ∧
        FrameOk W B tys st' ls' m ∧ AVOk W B tys ls' ty a v ∧
        ∀ j, j ≠ k → Trusted.MirSemantics.getElem? ls' j =
          Trusted.MirSemantics.getElem? ls j := by
    intro vi fi fty ha
    unfold absPayload at ha
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some tk =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        dsimp only at ha
        induction h1 : asOption tk with
        | none => rw [h1] at ha; injection ha
        | some t =>
          rw [h1] at ha
          have h2 := asOption_eq h1
          subst h2
          induction s with
          | val a' =>
            induction a' with
            | variant i =>
              exact match i, ha, hst with
              | 1, ha, hst => by
                dsimp only at ha
                induction h3 : (Nat.beq vi 1 && Nat.beq fi 0 &&
                    MirTy.beq t fty) with
                | false => rw [h3] at ha; injection ha
                | true =>
                  rw [h3] at ha
                  injection ha with ha
                  injection ha with h4 h5
                  injection h5 with h5 h6
                  subst h4
                  subst h5
                  subst h6
                  have h7 := bool_and_left h3
                  have h8 := nat_eq_of_beq (bool_and_left h7)
                  have h9 := nat_eq_of_beq (bool_and_right h7)
                  subst h8
                  subst h9
                  exact hMove (bool_and_right h3) hty hst
              | 0, ha, _ => by injection ha
              | _ + 2, ha, _ => by injection ha
            | _ => injection ha
          | _ => injection ha
  have hItem : ∀ {vi fi i : Nat} {pty fty : MirTy},
      absPayload tys st k [.downcast vi, .field fi pty, .field i fty] =
        some (ty, a, st') →
      ∃ v ls', readPlaceV2 tys ls m true
          ⟨k, [.downcast vi, .field fi pty, .field i fty]⟩ =
          .ok (ty, some v, ls', m) ∧
        FrameOk W B tys st' ls' m ∧ AVOk W B tys ls' ty a v ∧
        ∀ j, j ≠ k → Trusted.MirSemantics.getElem? ls' j =
          Trusted.MirSemantics.getElem? ls j := by
    intro vi fi i pty fty ha
    unfold absPayload at ha
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some tk =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        dsimp only at ha
        induction h1 : absItem tk s vi fi i pty fty with
        | none => rw [h1] at ha; injection ha
        | some t =>
          rw [h1] at ha
          injection ha with ha
          injection ha with h2 h3
          injection h3 with h3 h4
          subst h2
          subst h3
          subst h4
          exact match h.slot hty hst with
          | ⟨sl, hl, hOk⟩ => by
            exact match absItem_ok hOk h1 with
            | ⟨t1, t2, fs, v, fs', e1, e2, e3, e4, e5, hd, hf, hi, hv, hV,
                hSetF, hNew⟩ => by
              subst e1
              subst e2
              subst e3
              subst e4
              subst e5
              exact match setElem?_spec (LocalSlot.partialTuple fs') hl with
              | ⟨ls1, hSet, _, hOther, _⟩ => by
                refine ⟨v, ls1, ?_, h.assign hty hSet
                  (fun _ _ he => by injection he) (take_ok hNew), hV, hOther⟩
                rw [read_item true hty hl hd hf hi hv, hSetF]
                dsimp only
                rw [hSet]
                rfl
  exact match ps, ha with
  | [.downcast _, .field _ _], ha => hMain ha
  | [.downcast _, .field _ _, .field _ _], ha => hItem ha
  | [], ha => by injection ha
  | .field _ _ :: _, ha => by injection ha
  | .index _ :: _, ha => by injection ha
  | .deref :: _, ha => by injection ha
  | [.downcast _], ha => by injection ha
  | .downcast _ :: .field _ _ :: .field _ _ :: _ :: _, ha => by injection ha
  | .downcast _ :: .field _ _ :: .deref :: _, ha => by injection ha
  | .downcast _ :: .field _ _ :: .index _ :: _, ha => by injection ha
  | .downcast _ :: .field _ _ :: .downcast _ :: _, ha => by injection ha
  | .downcast _ :: .field _ _ :: .constantIndex _ _ _ :: _, ha => by cases ha
  | .downcast _ :: .field _ _ :: .subslice _ _ _ :: _, ha => by injection ha
  | .downcast _ :: .field _ _ :: .unsupported :: _, ha => by injection ha
  | .downcast _ :: .deref :: _, ha => by injection ha
  | .downcast _ :: .index _ :: _, ha => by injection ha
  | .downcast _ :: .downcast _ :: _, ha => by injection ha
  | .downcast _ :: .constantIndex _ _ _ :: _, ha => by injection ha
  | .downcast _ :: .subslice _ _ _ :: _, ha => by injection ha
  | .downcast _ :: .unsupported :: _, ha => by injection ha
  | .constantIndex _ _ _ :: _, ha => by injection ha
  | .subslice _ _ _ :: _, ha => by injection ha
  | .unsupported :: _, ha => by injection ha

/-- `absOperand` is sound. -/
theorem absOperand_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {op : Operand} {ty : MirTy} {a : AV}
    {st' : List AS} (ha : absOperand tys st op = some (ty, a, st')) :
    ∃ v ls', evalOperandToSlotV2 tys ls m op = .ok (ty, some v, ls', m) ∧
      FrameOk W B tys st' ls' m ∧ AVOk W B tys ls' ty a v ∧
      ∀ {b b' : AV} {t : MirTy} {u : Val}, AVOk W B tys ls t b u →
        forgetMoved [op] b = some b' → AVOk W B tys ls' t b' u := by
  induction op with
  | copy place =>
    unfold absOperand at ha
    dsimp only at ha
    induction h1 : absPlace tys st place with
    | none => rw [h1] at ha; injection ha
    | some r =>
      exact match r, h1 with
      | (t, b), h1 => by
        rw [h1] at ha
        injection ha with ha
        injection ha with h2 h3
        injection h3 with h3 h4
        subst h2
        subst h3
        subst h4
        exact match absPlace_ok hSup h h1 with
        | ⟨v, hv, hAV⟩ => by
          exact ⟨v, ls, hv, h, hAV, fun hb hf => by
            injection hf with hf
            subst hf
            exact hb⟩
  | constant c =>
    unfold absOperand at ha
    dsimp only at ha
    induction h1 : absConst c with
    | none => rw [h1] at ha; injection ha
    | some r =>
      exact match r, h1 with
      | (t, b), h1 => by
        rw [h1] at ha
        injection ha with ha
        injection ha with h2 h3
        injection h3 with h3 h4
        subst h2
        subst h3
        subst h4
        exact match absConst_ok (W := W) (B := B) (tys := tys) (ls := ls)
              (m := m)
            h1 with
        | ⟨v, hv, hAV⟩ => by
          exact ⟨v, ls, hv, h, hAV, fun hb hf => by
            injection hf with hf
            subst hf
            exact hb⟩
  | move place =>
    exact match place, ha with
    | ⟨k, p :: ps⟩, ha => by
      exact match absPayload_ok h
          (show absPayload tys st k (p :: ps) = some (ty, a, st') from ha) with
      | ⟨v, ls1, hR, hF, hAV, hOther⟩ => by
        refine ⟨v, ls1, hR, hF, hAV, ?_⟩
        intro c c' t u hc hfc
        unfold forgetMoved at hfc
        induction hf2 : c.forget k with
        | none => rw [hf2] at hfc; injection hfc
        | some c'' =>
          rw [hf2] at hfc
          injection hfc with hfc
          subst hfc
          exact hc.forget hOther hf2
    | ⟨k, []⟩, ha => by
      unfold absOperand at ha
      dsimp only at ha
      induction hty : Trusted.MirSemantics.getElem? tys k with
      | none => rw [hty] at ha; injection ha
      | some tk =>
        induction hst : Trusted.MirSemantics.getElem? st k with
        | none => rw [hty, hst] at ha; injection ha
        | some s =>
          rw [hty, hst] at ha
          induction s with
          | val b =>
            dsimp only at ha
            induction hf : b.forget k with
            | none => rw [hf] at ha; injection ha
            | some b' =>
              rw [hf] at ha
              injection ha with ha
              injection ha with h2 h3
              injection h3 with h3 h4
              subst h2
              subst h3
              subst h4
              exact match h.slot hty hst with
              | ⟨sl, hl, v, hv, hAV⟩ => by
                subst hv
                exact match setElem?_spec (liveUninitSlot tk) hl with
                | ⟨ls1, hSet, _, hOther, _⟩ => by
                  refine ⟨v, ls1, ?_, ?_, hAV.forget hOther hf, ?_⟩
                  · unfold evalOperandToSlotV2 readPlaceV2
                    dsimp only
                    rw [hty, hl]
                    dsimp only
                    rw [localRead_ok (hSup k _ hty)]
                    change (match setElem? ls k (liveUninitSlot tk) with
                      | some locals1 => Except.ok (tk, some v, locals1, m)
                      | none => Except.error FaultKind.unsupported) = _
                    rw [hSet]
                  · exact h.assign hty hSet (liveSlot_ne_indirect tk)
                      (liveSlot_ok tk)
                  · intro c c' t u hc hfc
                    unfold forgetMoved at hfc
                    induction hf2 : c.forget k with
                    | none => rw [hf2] at hfc; injection hfc
                    | some c'' =>
                      rw [hf2] at hfc
                      injection hfc with hfc
                      subst hfc
                      exact hc.forget hOther hf2
          | _ => injection ha

/-- `absArgs` is sound. -/
theorem absArgs_ok (hSup : LocalsSupported tys) :
    ∀ {ops : List Operand} {st : List AS} {ls : List LocalSlot}
      {args : List (MirTy × AV)} {st' : List AS},
      FrameOk W B tys st ls m → absArgs tys st ops = some (args, st') →
      ∃ vs ls', evalArgOperandsV2 tys ls m ops = .ok (vs, ls', m) ∧
        FrameOk W B tys st' ls' m ∧ ArgsOk W B tys ls' args vs ∧
        ∀ {b b' : AV} {t : MirTy} {u : Val}, AVOk W B tys ls t b u →
          forgetMoved ops b = some b' → AVOk W B tys ls' t b' u
  | [], st, ls, args, st', h, ha => by
    injection ha with ha
    injection ha with h1 h2
    subst h1
    subst h2
    exact ⟨[], ls, rfl, h, True.intro, fun hb hf => by
      injection hf with hf
      subst hf
      exact hb⟩
  | op :: ops, st, ls, args, st', h, ha => by
    unfold absArgs at ha
    induction h1 : absOperand tys st op with
    | none => rw [h1] at ha; injection ha
    | some r =>
      exact match r, h1 with
      | (ty, a, st1), h1 => by
        rw [h1] at ha
        dsimp only at ha
        induction h2 : absArgs tys st1 ops with
        | none => rw [h2] at ha; injection ha
        | some q =>
          exact match q, h2 with
          | (rest, st2), h2 => by
            rw [h2] at ha
            induction h3 : forgetMoved ops a with
            | none => rw [h3] at ha; injection ha
            | some a' =>
              rw [h3] at ha
              injection ha with ha
              injection ha with h4 h5
              subst h4
              subst h5
              exact match absOperand_ok hSup h h1 with
              | ⟨v, ls1, he, h6, hAV, hT⟩ => by
                exact match absArgs_ok hSup h6 h2 with
                | ⟨vs, ls2, hes, h7, hArgs, hT2⟩ => by
                  refine ⟨(ty, v) :: vs, ls2, ?_, h7,
                    ⟨rfl, hT2 hAV h3, hArgs⟩, ?_⟩
                  · unfold evalArgOperandsV2
                    rw [he]
                    dsimp only
                    rw [hes]
                  · intro b b' t u hb hf
                    induction op with
                    | copy p => exact hT2 (hT hb rfl) hf
                    | constant c => exact hT2 (hT hb rfl) hf
                    | move p =>
                      unfold forgetMoved at hf
                      induction hf2 : b.forget p.localId with
                      | none => rw [hf2] at hf; injection hf
                      | some b2 =>
                        rw [hf2] at hf
                        refine hT2 (hT (b' := b2) hb ?_) hf
                        unfold forgetMoved
                        rw [hf2]
                        rfl

end

end Anneal.AutoV2
