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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.ScalarRvalue

public section

/-!
# The overlap check of an assignment (`Anneal.AutoV2.Hazard`)

An assignment may not copy between overlapping places. `noHazard` accepts
rvalues that the semantics exempts, and copies between different locals.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The local is live and not in memory. -/
@[expose] noncomputable def isImmSlot (st : List AS) (k : LocalId) : Bool :=
  match Trusted.MirSemantics.getElem? st k with
  | some .raw | some (.val _) => true
  | _ => false

/-- The place does not overlap local `k`, which is not in memory. -/
@[expose] noncomputable def srcApart (tys : List MirTy) (st : List AS)
    (k : LocalId) (src : Place) : Bool :=
  match src.projection with
  | [] =>
    !Nat.beq k src.localId && isValSlot st src.localId &&
      (Trusted.MirSemantics.getElem? tys src.localId).isSome
  | [.deref] =>
    match Trusted.MirSemantics.getElem? tys src.localId,
        Trusted.MirSemantics.getElem? st src.localId with
    | some ty, some (.val .any) =>
      match asRef ty with
      | some (_, pt) => (pointeeLeaves pt).isSome
      | none => false
    | some ty, some (.val (.own _)) =>
      match asRef ty with
      | some (_, pt) => (pointeeLeaves pt).isSome
      | none => false
    | _, _ => false
  | .deref :: p :: ps =>
    match Trusted.MirSemantics.getElem? tys src.localId,
        Trusted.MirSemantics.getElem? st src.localId with
    | some ty, some (.val .any) =>
      match asRef ty with
      | some (_, pt) =>
        match projectMemoryLayoutV2 pt (p :: ps) with
        | .ok (leafTy, _) =>
          allFields (p :: ps) && (pointeeLeaves pt).isSome &&
            (layoutOfTyV2 leafTy).isSome
        | .error _ => false
      | none => false
    | _, _ => false
  | _ => false

/-- `srcApart` for a whole-local operand of an aggregate. -/
@[expose] noncomputable def operandApart (tys : List MirTy) (st : List AS)
    (k : LocalId) : Operand → Bool
  | .constant _ => true
  | .copy src | .move src => src.projection.isEmpty && srcApart tys st k src

/-- Every operand of an aggregate built in `dst` avoids `dst`. -/
@[expose] noncomputable def opsApart (tys : List MirTy) (st : List AS)
    (dst : Option LocalId) (n : Nat) (ops : List Operand) : Bool :=
  match dst with
  | none => false
  | some k =>
    isImmSlot st k && Nat.beq n ops.length && ops.all (operandApart tys st k)

/-- The overlap check accepts an assignment of `rv` to `dst`, or to a place
behind a reference when `dst` is `none`. -/
@[expose] noncomputable def noHazard (tys : List MirTy) (st : List AS)
    (dst : Option LocalId) (dstTy : MirTy) : Rvalue → Bool
  | .use (.copy src) | .use (.move src)
  | .useRetag (.copy src) | .useRetag (.move src) =>
    !isMemoryCopyReprTyV2 dstTy ||
      match dst with
      | some k => isImmSlot st k && srcApart tys st k src
      | none => false
  | .aggregateTuple ops =>
    match asTuple dstTy with
    | some fs => opsApart tys st dst fs.length ops
    | none => false
  | .aggregateStruct _ ops =>
    match asStruct dstTy with
    | some (_, fs) => opsApart tys st dst fs.length ops
    | none => false
  | .aggregateArray _ ops => opsApart tys st dst ops.length ops
  | .aggregateRange _ op1 op2 => opsApart tys st dst 2 [op1, op2]
  | .aggregateOption _ ty (some (.copy _))
  | .aggregateOption _ ty (some (.move _)) => !isMemoryCopyReprTyV2 ty
  | .use (.constant _) | .useRetag (.constant _)
  | .binaryOp _ _ _ | .unaryOp _ _ | .cast _ _ _ | .discriminant _
  | .ref _ _ | .fakeAddressOf _ | .aggregateRangeTo _ _
  | .aggregateRangeFrom _ _ | .aggregateOption _ _ none
  | .aggregateOption _ _ (some (.constant _)) => true
  | _ => false

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem isImmSlot_ok (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hi : isImmSlot st k = true) :
    ∃ o, Trusted.MirSemantics.getElem? ls k = some (.immediate o) := by
  unfold isImmSlot at hi
  exact match h.slots k ty hty with
  | ⟨s, sl, hs, hl, hOk⟩ => by
    rw [hs] at hi
    induction s with
    | raw =>
      exact match hOk with
      | ⟨o, ho⟩ => ⟨o, hl.trans (congrArg some ho)⟩
    | val a =>
      exact match hOk with
      | ⟨v, hv, _⟩ => by exact ⟨some v, hl.trans (congrArg some hv)⟩
    | _ => injection hi

theorem beq_false_comm {a b : Nat} (h : (!Nat.beq a b) = true) :
    Nat.beq a b = false := bool_not_true_eq_false h

/-- The span of a source that `srcApart` accepts is known and does not overlap
any part of local `k`. -/
theorem srcApart_ok (h : FrameOk W B tys st ls m) {k : LocalId} {src : Place}
    (hs : srcApart tys st k src = true) :
    ∃ sp, srcPlaceCopySpanV2 tys ls m src = some sp ∧
      ∀ p, copySpansOverlapV2 (.immPath k p) sp = false := by
  exact match src, hs with
  | ⟨j, []⟩, hs => by
    have h1 := bool_and_left hs
    have hne := beq_false_comm (bool_and_left h1)
    have hv := bool_and_right h1
    have ht := bool_and_right hs
    dsimp only at hne hv ht
    induction hty : Trusted.MirSemantics.getElem? tys j with
    | none => rw [hty] at ht; injection ht
    | some ty =>
      have hi : isImmSlot st j = true := by
        unfold isValSlot at hv
        unfold isImmSlot
        induction hj : Trusted.MirSemantics.getElem? st j with
        | none => rw [hj] at hv; injection hv
        | some s =>
          rw [hj] at hv
          induction s with
          | val _ => rfl
          | _ => injection hv
      exact match isImmSlot_ok h hty hi with
      | ⟨o, hl⟩ => by
        refine ⟨.immPath j [], ?_, fun p => ?_⟩
        · unfold srcPlaceCopySpanV2
          dsimp only
          rw [hty, hl]
        · change (Nat.beq k j && immProjPrefixSymV2 p []) = false
          rw [hne]
          rfl
  | ⟨j, [.deref]⟩, hs => by
    have hMain : ∀ {ty pt : MirTy} {mu : Mutability} {aid : AllocId}
        {o : UInt64} {w : IntWidth},
        Trusted.MirSemantics.getElem? tys j = some ty →
        asRef ty = some (mu, pt) → (pointeeLeaves pt).isSome = true →
        Trusted.MirSemantics.getElem? ls j =
          some (.immediate (some (.ptr ⟨some aid, o, w⟩))) →
        ∃ sp, srcPlaceCopySpanV2 tys ls m ⟨j, [.deref]⟩ = some sp ∧
          ∀ p, copySpansOverlapV2 (.immPath k p) sp = false := by
      intro ty pt mu aid o w hty hr hp hl
      have hT := asRef_eq hr
      subst hT
      induction hpl : pointeeLeaves pt with
      | none => rw [hpl] at hp; injection hp
      | some q =>
        exact match q, hpl with
        | (lay, lv), hpl => by
          refine ⟨.memRange aid o.toNat lay.size, ?_, fun p => rfl⟩
          unfold srcPlaceCopySpanV2
          dsimp only
          rw [hty, hl]
          change (layoutOfTyV2 pt).map (fun lay =>
            CopyPlaceSpanV2.memRange aid o.toNat lay.size) = _
          rw [(pointeeLeaves_inv hpl).1]
          rfl
    unfold srcApart at hs
    dsimp only at hs
    induction hty : Trusted.MirSemantics.getElem? tys j with
    | none => rw [hty] at hs; injection hs
    | some ty =>
      induction hst : Trusted.MirSemantics.getElem? st j with
      | none => rw [hty, hst] at hs; injection hs
      | some s =>
        rw [hty, hst] at hs
        induction s with
        | val a =>
          exact match h.slot hty hst with
          | ⟨sl, hl, v, hsl, hAV⟩ => by
            subst hsl
            induction a with
            | any =>
              dsimp only at hs
              induction hr : asRef ty with
              | none => rw [hr] at hs; injection hs
              | some q =>
                exact match q, hr with
                | (mu, pt), hr => by
                  rw [hr] at hs
                  have hT := asRef_eq hr
                  subst hT
                  have hAV' : ValOk B W (.ref mu pt) v := hAV
                  induction hAV'.ref_inv with
                  | inl hS =>
                    exact match hS with
                    | ⟨w, s, _, _, ht, _⟩ => by
                      subst ht
                      injection hs
                  | inr hP =>
                    exact match hP with
                    | ⟨⟨_, o, w⟩, aid, hv, _, hId, _⟩ => by
                      subst hv
                      dsimp only at hId
                      subst hId
                      exact hMain hty hr hs hl
            | own i =>
              dsimp only at hs
              induction hr : asRef ty with
              | none => rw [hr] at hs; injection hs
              | some q =>
                exact match q, hr with
                | (mu, pt), hr => by
                  rw [hr] at hs
                  exact match hAV with
                  | ⟨_, _, aid, _, _, _, _, hv⟩ => by
                    subst hv
                    exact hMain hty hr hs hl
            | _ => injection hs
        | _ => injection hs
  | ⟨j, .field _ _ :: _⟩, hs => by injection hs
  | ⟨j, .index _ :: _⟩, hs => by injection hs
  | ⟨j, .constantIndex _ _ _ :: _⟩, hs => by injection hs
  | ⟨j, .subslice _ _ _ :: _⟩, hs => by injection hs
  | ⟨j, .downcast _ :: _⟩, hs => by injection hs
  | ⟨j, .unsupported :: _⟩, hs => by injection hs
  | ⟨j, .deref :: q :: qs⟩, hs => by
    unfold srcApart at hs
    dsimp only at hs
    induction hty : Trusted.MirSemantics.getElem? tys j with
    | none => rw [hty] at hs; injection hs
    | some ty =>
      induction hst : Trusted.MirSemantics.getElem? st j with
      | none => rw [hty, hst] at hs; injection hs
      | some s =>
        rw [hty, hst] at hs
        induction s with
        | val a =>
          induction a with
          | any =>
            dsimp only at hs
            induction hr : asRef ty with
            | none => rw [hr] at hs; injection hs
            | some z =>
              exact match z, hr, h.slot hty hst with
              | (mu, pt), hr, ⟨sl, hl, v, hsl, hAV⟩ => by
                subst hsl
                rw [hr] at hs
                dsimp only at hs
                have hT := asRef_eq hr
                subst hT
                induction hL : projectMemoryLayoutV2 pt (q :: qs) with
                | error k => rw [hL] at hs; injection hs
                | ok z =>
                  exact match z, hL with
                  | (leafTy, d), hL => by
                    rw [hL] at hs
                    dsimp only at hs
                    have h1 := bool_and_left hs
                    induction hLay : layoutOfTyV2 leafTy with
                    | none => rw [hLay] at hs; injection bool_and_right hs
                    | some lay =>
                      have hAV' : ValOk B W (.ref mu pt) v := hAV
                      induction hAV'.ref_inv with
                      | inl hS =>
                        exact match hS with
                        | ⟨w, s, _, _, ht, _⟩ => by
                          subst ht
                          injection bool_and_right h1
                      | inr hP =>
                        exact match hP with
                        | ⟨⟨_, o, w⟩, aid, hv, _, hId, _⟩ => by
                          subst hv
                          dsimp only at hId
                          subst hId
                          refine ⟨.memRange aid (o.toNat + d) lay.size, ?_,
                            fun p => rfl⟩
                          unfold srcPlaceCopySpanV2
                          dsimp only
                          rw [hty, hl]
                          change (match resolveIndexProjsV2 tys ls m
                              (q :: qs) with
                            | .error _ => none
                            | .ok rest' => _) = _
                          rw [resolve_allFields _ (bool_and_left h1)]
                          dsimp only
                          rw [hL]
                          dsimp only
                          rw [hLay]
                          rfl
          | _ => injection hs
        | _ => injection hs

theorem immSpan_step (k : LocalId) (aggTy fieldTy : MirTy) (isArray : Bool)
    (idx : Nat) : ∃ p, destAggregateSubSpanV2 (.immPath k []) aggTy fieldTy
      isArray idx = some (.immPath k p) := by
  induction isArray
  · exact ⟨[.field idx], rfl⟩
  · exact ⟨[.index idx], rfl⟩

theorem any_overlap_false {k : LocalId} {sp : CopyPlaceSpanV2}
    (hsp : ∀ p, copySpansOverlapV2 (.immPath k p) sp = false) :
    ∀ {written : List CopyPlaceSpanV2},
      (∀ w, w ∈ written → ∃ p, w = .immPath k p) →
      written.any (fun w => copySpansOverlapV2 w sp) = false
  | [], _ => rfl
  | w :: ws, hw => by
    exact match hw w (.head _) with
    | ⟨p, hp⟩ => by
      subst hp
      change (copySpansOverlapV2 (.immPath k p) sp ||
        ws.any (fun w => copySpansOverlapV2 w sp)) = false
      rw [hsp, any_overlap_false hsp (fun w h => hw w (.tail _ h))]
      rfl

/-- The operands of an aggregate built in an immediate local do not overlap
it. -/
theorem aggregate_loop_ok (h : FrameOk W B tys st ls m) {k : LocalId}
    {aggTy : MirTy} {isArray : Bool} :
    ∀ (ops : List Operand) (fs : List MirTy) (idx : Nat)
      (written : List CopyPlaceSpanV2),
      fs.length = ops.length → ops.all (operandApart tys st k) = true →
      (∀ w, w ∈ written → ∃ p, w = .immPath k p) →
      checkAggregateCopyHazardLoopV2 tys ls m (.immPath k []) aggTy isArray idx
        written fs ops = .ok ()
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _, _ => by injection hl
  | _ :: _, [], _, _, hl, _, _ => by injection hl
  | op :: ops, f :: fs, idx, written, hl, ha, hw => by
    have hA := bool_and_left ha
    exact match immSpan_step k aggTy f isArray idx with
    | ⟨p, hp⟩ => by
      have hw' : ∀ w, w ∈ CopyPlaceSpanV2.immPath k p :: written →
          ∃ p, w = .immPath k p := by
        intro w hm
        cases hm with
        | head => exact ⟨p, rfl⟩
        | tail _ hm => exact hw w hm
      have hRest := aggregate_loop_ok h (aggTy := aggTy) (isArray := isArray)
        ops fs (idx + 1) (.immPath k p :: written)
        (Nat.succ.inj hl) (bool_and_right ha) hw'
      have hPlace : ∀ src : Place, src.projection.isEmpty = true →
          srcApart tys st k src = true →
          operandCopySpanV2 tys ls m op = srcPlaceCopySpanV2 tys ls m src →
          operandDerefBaseSpanV2 tys ls m op = none →
          operandIndexClobberedByV2 tys ls m written op = false →
          (∀ c, op ≠ .constant c) →
          checkAggregateCopyHazardLoopV2 tys ls m (.immPath k []) aggTy isArray
            idx written (f :: fs) (op :: ops) = .ok () := by
        intro src _ hs h1 h2 h3 h4
        exact match srcApart_ok h hs with
        | ⟨sp, hsp, hNo⟩ => by
          have hAny := any_overlap_false hNo hw
          induction op with
          | constant c => exact absurd rfl (h4 c)
          | copy _ =>
            unfold checkAggregateCopyHazardLoopV2
            rw [h1, h2, h3, hsp, hp]
            simp only [hAny, hNo p]
            exact hRest
          | move _ =>
            unfold checkAggregateCopyHazardLoopV2
            rw [h1, h2, h3, hsp, hp]
            simp only [hAny, hNo p]
            exact hRest
      induction op with
      | constant c =>
        unfold checkAggregateCopyHazardLoopV2
        rw [hp]
        exact hRest
      | copy src =>
        exact match src, hA with
        | ⟨j, _ :: _⟩, hA => by injection hA
        | ⟨j, []⟩, hA => by
          exact hPlace ⟨j, []⟩ rfl hA rfl rfl rfl
            (fun c hc => by injection hc)
      | move src =>
        exact match src, hA with
        | ⟨j, _ :: _⟩, hA => by injection hA
        | ⟨j, []⟩, hA => by
          exact hPlace ⟨j, []⟩ rfl hA rfl rfl rfl
            (fun c hc => by injection hc)

theorem length_replicate {α : Type} (x : α) :
    ∀ n, (List.replicate n x).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (length_replicate x n)

/-- `noHazard` is sound for an assignment to a local. -/
theorem noHazard_local (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    {rv : Rvalue} (hr : noHazard tys st (some k) ty rv = true) :
    checkAssignCopyHazardV2 tys ls m (.local k) ty rv = .ok () := by
  have hSpan : isImmSlot st k = true →
      destCopySpanV2 ls (.local k) ty = some (.immPath k []) := by
    intro hi
    exact match isImmSlot_ok h hty hi with
    | ⟨o, ho⟩ => by
      unfold destCopySpanV2
      dsimp only
      rw [ho]
  have hCopy : ∀ src : Place, (!isMemoryCopyReprTyV2 ty ||
      (isImmSlot st k && srcApart tys st k src)) = true →
      (if !isMemoryCopyReprTyV2 ty then Except.ok ()
        else match destCopySpanV2 ls (.local k) ty,
            srcPlaceCopySpanV2 tys ls m src with
          | some dSpan, some sSpan =>
            if copySpansOverlapV2 dSpan sSpan then
              Except.error FaultKind.undefined
            else Except.ok ()
          | _, _ => Except.error FaultKind.unsupported) = .ok () := by
    intro src hs
    induction hm : isMemoryCopyReprTyV2 ty with
    | false => rfl
    | true =>
      rw [hm] at hs
      have hs' : (isImmSlot st k && srcApart tys st k src) = true := hs
      exact match srcApart_ok h (bool_and_right hs') with
      | ⟨sp, h1, h2⟩ => by
        rw [hSpan (bool_and_left hs'), h1]
        dsimp only
        rw [h2]
        rfl
  have hLoop : ∀ {ops : List Operand} {fs : List MirTy} {isArray : Bool},
      opsApart tys st (some k) fs.length ops = true →
      isImmSlot st k = true ∧
      checkAggregateCopyHazardLoopV2 tys ls m (.immPath k []) ty isArray 0 []
        fs ops = .ok () := by
    intro ops fs isArray ho
    have h1 := bool_and_left ho
    exact ⟨bool_and_left h1, aggregate_loop_ok h ops fs 0 []
      (nat_eq_of_beq (bool_and_right h1)) (bool_and_right ho)
      (fun w hw => by cases hw)⟩
  induction rv with
  | use op =>
    induction op with
    | copy src => exact hCopy src hr
    | move src => exact hCopy src hr
    | constant c => rfl
  | useRetag op =>
    induction op with
    | copy src => exact hCopy src hr
    | move src => exact hCopy src hr
    | constant c => rfl
  | binaryOp op l r => rfl
  | unaryOp op o => rfl
  | cast c o t => rfl
  | discriminant p => rfl
  | ref mu p => rfl
  | fakeAddressOf p => rfl
  | aggregateTuple ops =>
    unfold noHazard at hr
    induction hT : asTuple ty with
    | none => rw [hT] at hr; injection hr
    | some fs =>
      rw [hT] at hr
      have hD := asTuple_eq hT
      subst hD
      have hL := hLoop (isArray := false) hr
      unfold checkAssignCopyHazardV2
      induction copyReprOfTyV2 (.tuple fs) with
      | zst a => rfl
      | _ =>
        dsimp only
        rw [hSpan hL.1]
        exact hL.2
  | aggregateStruct sty ops =>
    unfold noHazard at hr
    induction hT : asStruct ty with
    | none => rw [hT] at hr; injection hr
    | some p =>
      exact match p, hT with
      | (l, fs), hT => by
        rw [hT] at hr
        have hD := asStruct_eq hT
        subst hD
        have hL := hLoop (isArray := false) hr
        unfold checkAssignCopyHazardV2
        induction copyReprOfTyV2 (.struct_ l fs) with
        | zst a => rfl
        | _ =>
          dsimp only
          rw [hSpan hL.1]
          exact hL.2
  | aggregateArray ety ops =>
    unfold noHazard at hr
    have hr' : opsApart tys st (some k)
        (List.replicate ops.length ety).length ops = true := by
      rw [length_replicate]
      exact hr
    have hL := hLoop (isArray := true) hr'
    unfold checkAssignCopyHazardV2
    induction copyReprOfTyV2 ty with
    | zst a => rfl
    | _ =>
      dsimp only
      rw [hSpan hL.1]
      exact hL.2
  | aggregateRangeTo ety op => rfl
  | aggregateRangeFrom ety op => rfl
  | aggregateRange ety op1 op2 =>
    unfold noHazard at hr
    have hL := hLoop (fs := [ety, ety]) (isArray := false) hr
    unfold checkAssignCopyHazardV2
    induction copyReprOfTyV2 ty with
    | zst a => rfl
    | _ =>
      dsimp only
      rw [hSpan hL.1]
      exact hL.2
  | aggregateOption i t p =>
    induction p with
    | none => rfl
    | some op =>
      induction op with
      | constant c => rfl
      | copy src =>
        change (if !isMemoryCopyReprTyV2 t then _ else _) = _
        rw [show (!isMemoryCopyReprTyV2 t) = true from hr]
        rfl
      | move src =>
        change (if !isMemoryCopyReprTyV2 t then _ else _) = _
        rw [show (!isMemoryCopyReprTyV2 t) = true from hr]
        rfl
  | _ => injection hr

/-- `noHazard` is sound for an assignment through a reference. -/
theorem noHazard_deref {ty : MirTy} {dest : PlaceDestV2} {rv : Rvalue}
    (hr : noHazard tys st none ty rv = true) :
    checkAssignCopyHazardV2 tys ls m dest ty rv = .ok () := by
  have hCopy : ∀ {X : Except FaultKind Unit},
      (!isMemoryCopyReprTyV2 ty || false) = true →
      (if !isMemoryCopyReprTyV2 ty then Except.ok () else X) = .ok () := by
    intro X hs
    rw [Bool.or_false] at hs
    rw [hs]
    rfl
  induction rv with
  | use op =>
    induction op with
    | copy src => exact hCopy hr
    | move src => exact hCopy hr
    | constant c => rfl
  | useRetag op =>
    induction op with
    | copy src => exact hCopy hr
    | move src => exact hCopy hr
    | constant c => rfl
  | binaryOp op l r => rfl
  | unaryOp op o => rfl
  | cast c o t => rfl
  | discriminant p => rfl
  | ref mu p => rfl
  | fakeAddressOf p => rfl
  | aggregateTuple ops =>
    unfold noHazard at hr
    induction hT : asTuple ty with
    | none => rw [hT] at hr; injection hr
    | some fs => rw [hT] at hr; injection hr
  | aggregateStruct sty ops =>
    unfold noHazard at hr
    induction hT : asStruct ty with
    | none => rw [hT] at hr; injection hr
    | some p => rw [hT] at hr; injection hr
  | aggregateArray ety ops => injection hr
  | aggregateRangeTo ety op => rfl
  | aggregateRangeFrom ety op => rfl
  | aggregateRange ety op1 op2 => injection hr
  | aggregateOption i t p =>
    induction p with
    | none => rfl
    | some op =>
      induction op with
      | constant c => rfl
      | copy src =>
        change (if !isMemoryCopyReprTyV2 t then _ else _) = _
        rw [show (!isMemoryCopyReprTyV2 t) = true from hr]
        rfl
      | move src =>
        change (if !isMemoryCopyReprTyV2 t then _ else _) = _
        rw [show (!isMemoryCopyReprTyV2 t) = true from hr]
        rfl
  | _ => injection hr

end

end Anneal.AutoV2
