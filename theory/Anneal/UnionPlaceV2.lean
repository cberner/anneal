-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics
public import Anneal.MirWp.Reflection

public section

namespace Anneal.UnionPlaceV2

open Trusted.MirAst Trusted.MirSemantics

/-!
# The First Union on a Place (`Anneal.UnionPlaceV2`)

A read of a place in a union in a local starts at the first union that the place
goes into (`unionOnPlaceV2`). The model finds it by the types of the place
(`splitAtUnionV2`) and not by the value, so that a proof about a place without
a union does not depend on the value. `unionOnPlaceV2_eq_spec` shows that this
is the union that one meets by projecting the value step by step. It holds for
every type, value and place, also for one that is not well-typed, and for every
target.
-/

/-! ## The Type after a Projection -/

/-- The type after the projection `proj` of a value of type `ty`, as
`splitAtUnionV2` finds it. -/
noncomputable def typeAfter (proj : ProjectionElem) (ty : MirTy) : MirTy :=
  match proj, ty with
  | .field _ fTy, _ => fTy
  | .constantIndex _ _ _, .array elem _ => elem
  | _, _ => ty

private theorem split_cons {ty : MirTy} (hu : ∀ l fs, ty ≠ .union_ l fs)
    (proj : ProjectionElem) (rest : List ProjectionElem) :
    splitAtUnionV2 (proj :: rest) ty =
      match splitAtUnionV2 rest (typeAfter proj ty) with
      | none => none
      | some (pre, rest') => some (proj :: pre, rest') := by
  cases ty with
  | union_ l fs => exact absurd rfl (hu l fs)
  | _ => rfl

/-- The length of an array does not matter for the split. -/
private theorem split_array (rest : List ProjectionElem) (elem : MirTy)
    (n m : Nat) : splitAtUnionV2 rest (.array elem n) =
      splitAtUnionV2 rest (.array elem m) := by
  induction rest with
  | nil => rfl
  | cons proj rest ih =>
    cases proj with
    | field _ _ | constantIndex _ _ _ => rfl
    | _ =>
      unfold splitAtUnionV2
      dsimp only
      rw [ih]

private theorem ite_ok {α : Type} {b : Bool} {k : FaultKind}
    {x : Except FaultKind α} {r : α}
    (h : (if b then Except.error k else x) = Except.ok r) :
    b = false ∧ x = Except.ok r := by
  cases b with
  | false => exact ⟨rfl, h⟩
  | true => cases h

private theorem ty_eq {a b : MirTy} : (!MirTy.beq a b) = false → a = b := by
  cases h : MirTy.beq a b with
  | false => intro h; cases h
  | true => intro _; exact MirWp.MirTy.beq_iff.mp h

private theorem or_right {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a with
  | false => exact h
  | true => cases h

variable [tp : TargetLayoutProfile] [bo : ByteOrder]

/-- A field of a value has the type that its projection names. -/
theorem projectOneElemV2_field_ty {ty fTy t : MirTy} {v w : Val} {idx : Nat}
    (h : projectOneElemV2 ty v (.field idx fTy) = .ok (t, w)) : t = fTy := by
  have fields : ∀ (ts : List MirTy) (vs : List Val),
      (match Trusted.MirSemantics.getElem? ts idx,
        Trusted.MirSemantics.getElem? vs idx with
      | some a, some x =>
        if !MirTy.beq a fTy then Except.error FaultKind.unsupported
        else Except.ok (a, x)
      | _, _ => Except.error FaultKind.unsupported) = .ok (t, w) →
      t = fTy := by
    intro ts vs
    cases Trusted.MirSemantics.getElem? ts idx <;>
      cases Trusted.MirSemantics.getElem? vs idx <;>
      first
      | (intro h; cases h)
      | (intro h; have h := ite_ok h; cases h.2; exact ty_eq h.1)
  have bounds : ∀ (a b : Bool) (x y : Val),
      (if !MirTy.beq fTy (.int .isize false) then
        Except.error FaultKind.unsupported
      else if a then Except.ok (MirTy.int .isize false, x)
      else if b then Except.ok (MirTy.int .isize false, y)
      else Except.error FaultKind.unsupported) = .ok (t, w) → t = fTy := by
    intro a b x y h
    have h := ite_ok h
    have hTy := (ty_eq h.1).symm
    have h := h.2
    cases a <;> cases b <;> first | (cases h; exact hTy) | cases h
  revert h
  unfold projectOneElemV2
  dsimp only
  cases ty with
  | tuple ts | struct_ _ ts =>
    cases v with
    | tuple vs => exact fields ts vs
    | _ => intro h; cases h
  | recAdt id defn =>
    dsimp only
    cases unfoldRecV2 id defn with
    | struct_ _ ts =>
      cases v with
      | tuple vs => exact fields ts vs
      | _ => intro h; cases h
    | _ => intro h; cases h
  | rangeTo elem | rangeFrom elem =>
    cases elem with
    | int width signed =>
      cases width <;> cases signed <;> cases v <;>
        first
        | (intro h; cases h)
        | (intro h; have h := ite_ok h; cases h.2;
            exact (ty_eq (or_right h.1)).symm)
    | _ => intro h; cases h
  | range elem =>
    cases elem with
    | int width signed =>
      cases width <;> cases signed <;> cases v <;>
        first
        | (intro h; cases h)
        | exact bounds _ _ _ _
    | _ => intro h; cases h
  | union_ l fs =>
    cases v with
    | bytes bs =>
      intro h
      have h := (ite_ok h).2
      revert h
      cases layoutOfTyV2 (.union_ l fs) with
      | none => intro h; cases h
      | some _ =>
        cases Trusted.MirSemantics.getElem? fs idx with
        | none => intro h; cases h
        | some elemTy =>
          intro h
          have h := ite_ok h
          have hTy := ty_eq (or_right h.1)
          have h := h.2
          revert h
          cases layoutOfTyV2 elemTy with
          | none => intro h; cases h
          | some fLay =>
            intro h
            have h := (ite_ok h).2
            revert h
            cases decodeValV2 profileV2TargetEndian elemTy
                (bs.take fLay.size) with
            | error _ => intro h; cases h
            | ok o => cases o <;> (intro h; cases h); exact hTy
    | _ => intro h; cases h
  | _ => intro h; cases h

/-- The split goes on in the same way with the type of the projected value. -/
private theorem split_projected {ty t : MirTy} {v w : Val}
    {proj : ProjectionElem} (h : projectOneElemV2 ty v proj = .ok (t, w))
    (rest : List ProjectionElem) :
    splitAtUnionV2 rest (typeAfter proj ty) = splitAtUnionV2 rest t := by
  cases proj with
  | field idx fTy => rw [projectOneElemV2_field_ty h]; rfl
  | constantIndex off minLen fromEnd =>
    cases ty with
    | array elem len =>
      cases v with
      | array vs =>
        have h := (ite_ok h).2
        revert h
        cases constantIndexOffset len off minLen fromEnd with
        | error _ => intro h; cases h
        | ok idx =>
          dsimp only
          cases Trusted.MirSemantics.getElem? vs idx <;> (intro h; cases h)
          rfl
      | _ => cases h
    | _ => cases h
  | subslice fromIdx toIdx fromEnd =>
    cases ty with
    | array elem len =>
      cases v with
      | array vs =>
        have h := (ite_ok h).2
        revert h
        cases subsliceRange len fromIdx toIdx fromEnd with
        | error _ => intro h; cases h
        | ok _ => intro h; cases h; exact split_array rest elem _ _
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-- A place in field `fi` of variant `vi` goes on from the value of that field,
whose type is the one that the projection names. -/
theorem projectValFieldV2_variant (ty : MirTy) (v : Val) (vi fi : Nat)
    (fTy : MirTy) :
    ∃ r : Except FaultKind Val, ∀ rest,
      projectValFieldV2 ty v (.downcast vi :: .field fi fTy :: rest) =
        match r with
        | .error k => .error k
        | .ok w => projectValFieldV2 fTy w rest := by
  cases v with
  | optionVal o =>
    cases ty with
    | option inner =>
      have go : ∀ rest, projectValFieldV2 (.option inner) (.optionVal o)
          (.downcast vi :: .field fi fTy :: rest) =
          if !Nat.beq vi 1 || !Nat.beq fi 0 || !MirTy.beq inner fTy then
            .error .unsupported
          else
            match o with
            | some w => projectValFieldV2 inner w rest
            | none => .error .undefined := fun _ => rfl
      cases hb : !Nat.beq vi 1 || !Nat.beq fi 0 || !MirTy.beq inner fTy with
      | true =>
        exact ⟨.error .unsupported, fun rest => by rw [go, hb]; rfl⟩
      | false =>
        cases ty_eq (or_right hb)
        cases o with
        | none => exact ⟨.error .undefined, fun rest => by rw [go, hb]; rfl⟩
        | some w => exact ⟨.ok w, fun rest => by rw [go, hb]; rfl⟩
    | _ => exact ⟨.error .unsupported, fun _ => rfl⟩
  | adtVal x payload =>
    have go : ∀ rest, projectValFieldV2 ty (.adtVal x payload)
        (.downcast vi :: .field fi fTy :: rest) =
        match adtVariantsV2 ty with
        | none => .error .unsupported
        | some vs =>
          match Trusted.MirSemantics.getElem? vs vi with
          | none => .error .unsupported
          | some pTy =>
            if !Nat.beq vi x then
              .error .undefined
            else
              match projectOneElemV2 pTy payload (.field fi fTy) with
              | .error k => .error k
              | .ok (t, w) => projectValFieldV2 t w rest := by
      intro rest
      cases ty <;> rfl
    cases hv : adtVariantsV2 ty with
    | none => exact ⟨.error .unsupported, fun rest => by rw [go, hv]⟩
    | some vs =>
      cases hp : Trusted.MirSemantics.getElem? vs vi with
      | none =>
        exact ⟨.error .unsupported, fun rest => by
          rw [go, hv]; dsimp only; rw [hp]⟩
      | some pTy =>
        cases hw : Nat.beq vi x with
        | false =>
          exact ⟨.error .undefined, fun rest => by
            rw [go, hv]; dsimp only; rw [hp]; dsimp only; rw [hw]; rfl⟩
        | true =>
          cases hOne : projectOneElemV2 pTy payload (.field fi fTy) with
          | error k =>
            exact ⟨.error k, fun rest => by
              rw [go, hv]; dsimp only; rw [hp]; dsimp only; rw [hw, hOne]; rfl⟩
          | ok r =>
            cases r with
            | mk t w =>
              cases projectOneElemV2_field_ty hOne
              exact ⟨.ok w, fun rest => by
                rw [go, hv]; dsimp only; rw [hp]; dsimp only; rw [hw, hOne]
                rfl⟩
  | _ => cases ty <;> exact ⟨.error .unsupported, fun _ => rfl⟩

/-! ## Both Walks Agree -/

/-- Specification of `unionOnPlaceV2`: project the value `v` of type `ty` step
by step, and stop at the first union. The result is the type of the union, its
bytes, and the projections from there on. -/
noncomputable def unionOnPlaceSpec : MirTy → Val → List ProjectionElem →
    Option (MirTy × List AllocByte × List ProjectionElem)
  | _, _, [] => none
  | .union_ l fs, .bytes bytes, proj :: rest =>
    some (.union_ l fs, bytes, proj :: rest)
  | ty, v, .downcast vi :: .field fi fTy :: rest =>
    match projectValFieldV2 ty v [.downcast vi, .field fi fTy] with
    | .error _ => none
    | .ok (elemTy, elemVal) => unionOnPlaceSpec elemTy elemVal rest
  | ty, v, proj :: rest =>
    match projectOneElemV2 ty v proj with
    | .error _ => none
    | .ok (elemTy, elemVal) => unionOnPlaceSpec elemTy elemVal rest

/-- Both walks find the same union on the place `projs`. -/
private def Agree (projs : List ProjectionElem) : Prop :=
  ∀ ty v, unionOnPlaceV2 ty v projs = unionOnPlaceSpec ty v projs

private theorem agree_nil : Agree [] := by
  intro ty v
  cases ty <;> cases v <;> rfl

/-- One projection, which is no downcast. -/
private theorem agree_one {ty : MirTy} (hu : ∀ l fs, ty ≠ .union_ l fs)
    (v : Val) {proj : ProjectionElem} (hp : ∀ vi, proj ≠ .downcast vi)
    {rest : List ProjectionElem} (ih : Agree rest) :
    unionOnPlaceV2 ty v (proj :: rest) =
      unionOnPlaceSpec ty v (proj :: rest) := by
  have value : ∀ pre, projectValFieldV2 ty v (proj :: pre) =
      match projectOneElemV2 ty v proj with
      | .error k => .error k
      | .ok (t, w) => projectValFieldV2 t w pre := by
    intro pre
    cases proj with
    | downcast vi => exact absurd rfl (hp vi)
    | _ => rfl
  have spec : unionOnPlaceSpec ty v (proj :: rest) =
      match projectOneElemV2 ty v proj with
      | .error _ => none
      | .ok (t, w) => unionOnPlaceSpec t w rest := by
    cases ty with
    | union_ l fs => exact absurd rfl (hu l fs)
    | _ =>
      cases proj with
      | downcast vi => exact absurd rfl (hp vi)
      | _ => rfl
  rw [spec]
  unfold unionOnPlaceV2
  rw [split_cons hu]
  cases h : projectOneElemV2 ty v proj with
  | error _ =>
    cases splitAtUnionV2 rest (typeAfter proj ty) with
    | none => rfl
    | some r => cases r with | mk _ _ => dsimp only; rw [value, h]
  | ok r =>
    cases r with
    | mk t w =>
      dsimp only
      rw [← ih t w, split_projected h]
      unfold unionOnPlaceV2
      cases splitAtUnionV2 rest t with
      | none => rfl
      | some r => cases r with | mk _ _ => dsimp only; rw [value, h]

/-- The field of a variant. -/
private theorem agree_variant {ty : MirTy} (hu : ∀ l fs, ty ≠ .union_ l fs)
    (v : Val) (vi fi : Nat) (fTy : MirTy) {rest : List ProjectionElem}
    (ih : Agree rest) :
    unionOnPlaceV2 ty v (.downcast vi :: .field fi fTy :: rest) =
      unionOnPlaceSpec ty v (.downcast vi :: .field fi fTy :: rest) := by
  have spec : unionOnPlaceSpec ty v (.downcast vi :: .field fi fTy :: rest) =
      match projectValFieldV2 ty v [.downcast vi, .field fi fTy] with
      | .error _ => none
      | .ok (t, w) => unionOnPlaceSpec t w rest := by
    cases ty with
    | union_ l fs => exact absurd rfl (hu l fs)
    | _ => rfl
  rw [spec]
  unfold unionOnPlaceV2
  rw [split_cons hu]
  dsimp only [typeAfter]
  rw [split_cons hu]
  dsimp only [typeAfter]
  cases projectValFieldV2_variant ty v vi fi fTy with
  | intro r value =>
    rw [value]
    cases r with
    | error _ =>
      cases splitAtUnionV2 rest fTy with
      | none => rfl
      | some r => cases r with | mk _ _ => dsimp only; rw [value]
    | ok w =>
      dsimp only [projectValFieldV2]
      rw [← ih fTy w]
      unfold unionOnPlaceV2
      cases splitAtUnionV2 rest fTy with
      | none => rfl
      | some r => cases r with | mk _ _ => dsimp only; rw [value]

/-- A downcast without a field after it is no place of the model. -/
private theorem agree_downcast {ty : MirTy} (hu : ∀ l fs, ty ≠ .union_ l fs)
    (v : Val) (vi : Nat) {rest : List ProjectionElem}
    (hr : ∀ fi fTy r, rest ≠ .field fi fTy :: r) :
    unionOnPlaceV2 ty v (.downcast vi :: rest) =
      unionOnPlaceSpec ty v (.downcast vi :: rest) := by
  have spec : unionOnPlaceSpec ty v (.downcast vi :: rest) = none := by
    cases ty with
    | union_ l fs => exact absurd rfl (hu l fs)
    | _ =>
      cases rest with
      | nil => rfl
      | cons proj rest =>
        cases proj with
        | field fi fTy => exact absurd rfl (hr fi fTy rest)
        | _ => rfl
  rw [spec]
  unfold unionOnPlaceV2
  rw [split_cons hu]
  dsimp only [typeAfter]
  cases rest with
  | nil => rfl
  | cons proj rest =>
    rw [split_cons hu]
    cases splitAtUnionV2 rest (typeAfter proj ty) with
    | none => rfl
    | some r =>
      cases proj with
      | field fi fTy => exact absurd rfl (hr fi fTy rest)
      | _ => cases r; rfl

private theorem agree_cons {proj : ProjectionElem} {rest : List ProjectionElem}
    (ih : Agree rest) (ih2 : ∀ p r, rest = p :: r → Agree r) :
    Agree (proj :: rest) := by
  intro ty v
  have go : (∀ l fs, ty ≠ .union_ l fs) → unionOnPlaceV2 ty v (proj :: rest) =
      unionOnPlaceSpec ty v (proj :: rest) := by
    intro hu
    cases proj with
    | downcast vi =>
      cases rest with
      | nil => exact agree_downcast hu v vi (by intro _ _ _ h; cases h)
      | cons p r =>
        cases p with
        | field fi fTy => exact agree_variant hu v vi fi fTy (ih2 _ r rfl)
        | _ => exact agree_downcast hu v vi (by intro _ _ _ h; cases h)
    | _ => exact agree_one hu v (by intro _ h; cases h) ih
  cases ty with
  | union_ l fs =>
    cases v with
    | bytes _ => rfl
    | _ =>
      cases proj with
      | downcast _ =>
        cases rest with
        | nil => rfl
        | cons p _ => cases p <;> rfl
      | _ => rfl
  | _ => exact go (by intro _ _ h; cases h)

private theorem agree : ∀ projs : List ProjectionElem,
    Agree projs ∧ ∀ p r, projs = p :: r → Agree r
  | [] => ⟨agree_nil, by intro _ _ h; cases h⟩
  | _ :: rest =>
    ⟨agree_cons (agree rest).1 (agree rest).2,
      by intro _ _ h; cases h; exact (agree rest).1⟩

/-- The union that the types of a place find is the first one that the
projections of the value meet. This holds for every type, value, and place. -/
theorem unionOnPlaceV2_eq_spec (ty : MirTy) (v : Val)
    (projs : List ProjectionElem) :
    unionOnPlaceV2 ty v projs = unionOnPlaceSpec ty v projs :=
  (agree projs).1 ty v

/-- `readUnionPartV2` by the fault `k` of the projection of the value. The
definition looks for the union first, so that it is `.error k` for a place
without one, also if `k` is a variable. -/
theorem readUnionPartV2_by_fault (ty : MirTy) (v : Val)
    (projs : List ProjectionElem) (k : FaultKind) :
    readUnionPartV2 ty v projs k =
      match k with
      | .unsupported => .error .unsupported
      | .undefined =>
        match unionPlaceV2 ty v projs with
        | .error k' => .error k'
        | .ok none => .error .undefined
        | .ok (some (mem, uTy, projs', leafTy, off)) =>
          match loadPlaceLeafAtV2 mem uTy projs' leafTy ⟨1, off⟩ with
          | .error .unsupported => .error .unsupported
          | .error .undefined => .ok (leafTy, none)
          | .ok optVal => .ok (leafTy, optVal) := by
  unfold readUnionPartV2
  cases unionPlaceV2 ty v projs with
  | error _ => cases k <;> rfl
  | ok o => cases o <;> cases k <;> rfl

end Anneal.UnionPlaceV2
