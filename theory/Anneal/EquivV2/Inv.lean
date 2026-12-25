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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Shim

public section

/-!
# What a successful evaluation went through (`Anneal.EquivV2.Inv`)

An evaluator checks many conditions, and each may fail. If it has a result, then
every check passed.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A check that fails with an error passed. -/
theorem ok_check {β : Type} {b : Bool} {k : FaultKind} {r : β}
    {x : Except FaultKind β}
    (h : (if b = true then .error k else x) = .ok r) :
    b = false ∧ x = .ok r := by
  cases b with
  | true => injection h
  | false => exact ⟨rfl, h⟩

/-- Two checks that both fail, of which a condition selects one. -/
theorem either_error {c : Bool} {x y : Except FaultKind Unit}
    (hx : x ≠ .ok ()) (hy : y ≠ .ok ()) : (if c = true then x else y) ≠ .ok () :=
  match c with
  | true => hx
  | false => hy

/-- A valid reference to a place that holds references points into memory. -/
theorem holder_live {m : MemoryState} {mu : Mutability} {pt : MirTy}
    {p : PtrVal} {a : AllocId} (h : refHolderValidV2 m mu pt p = .ok ())
    (ha : p.allocId = some a) :
    ∃ al, findAllocation a m.allocations = some al ∧ al.live = true := by
  unfold refHolderValidV2 at h
  have h := (ok_check h).2
  cases hL : loadRefHolderV2 m (Mutability.beq mu .mut) pt p with
  | error k => rw [hL] at h; injection h
  | ok q =>
    unfold loadRefHolderV2 at hL
    rw [ha] at hL
    cases hT : layoutOfTyV2 pt with
    | none => rw [hT] at hL; injection hL
    | some lay =>
      rw [hT] at hL
      dsimp only at hL
      cases hA : findAllocation a m.allocations with
      | none => rw [hA] at hL; injection hL
      | some al =>
        rw [hA] at hL
        have hC := (ok_check hL).1
        refine ⟨al, rfl, ?_⟩
        cases hD : al.live with
        | true => rfl
        | false => rw [hD] at hC; injection hC

/-! ## Borrows

`&*p` for a panic location `p` refers to no memory, and `evalRvalueV2` treats it
apart (`reborrowPanicLocation`). Every other borrow is `evalRefRvalueV2`. -/

section
variable {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState} {d : MirTy}
  {vt : List VTableDesc} {mu : Mutability} {k : LocalId}
  {ps : List ProjectionElem} {x : Val × List LocalSlot × MemoryState}

theorem ref_eval (h : ps = [.deref] → d ≠ .opaquePanicLocation) :
    evalRvalueV2 tys ls m d (.ref mu ⟨k, ps⟩) vt =
      evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    cases p with
    | deref =>
      cases ps with
      | cons _ _ => rfl
      | nil =>
        cases d with
        | opaquePanicLocation => exact absurd rfl (h rfl)
        | _ => rfl
    | _ => rfl

/-- The borrow is a copy of the panic location in local `k`. -/
@[expose] def BorrowsLocation (tys : List MirTy) (ls : List LocalSlot)
    (m : MemoryState) (d : MirTy) (mu : Mutability) (k : LocalId)
    (ps : List ProjectionElem) (x : Val × List LocalSlot × MemoryState) :
    Prop :=
  ps = [.deref] ∧ d = .opaquePanicLocation ∧
    Trusted.MirSemantics.getElem? tys k = some .opaquePanicLocation ∧
    ∃ s v, Trusted.MirSemantics.getElem? ls k = some s ∧
      reborrowPanicLocation s .opaquePanicLocation mu = .ok v ∧ x = (v, ls, m)

theorem ref_inv (h : evalRvalueV2 tys ls m d (.ref mu ⟨k, ps⟩) vt = .ok x) :
    evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt = .ok x ∨
      BorrowsLocation tys ls m d mu k ps x := by
  have hOther := fun hc : ps = [.deref] → d ≠ .opaquePanicLocation =>
    (ref_eval (tys := tys) (ls := ls) (m := m) (vt := vt) (mu := mu) (k := k)
      hc).symm.trans h
  cases ps with
  | nil => exact .inl (hOther fun hc => by cases hc)
  | cons p ps =>
    cases p with
    | deref =>
      cases ps with
      | cons _ _ => exact .inl (hOther fun hc => by cases hc)
      | nil =>
        cases d with
        | opaquePanicLocation =>
          change (match Trusted.MirSemantics.getElem? tys k,
              Trusted.MirSemantics.getElem? ls k with
            | some .opaquePanicLocation, some slot =>
              match reborrowPanicLocation slot .opaquePanicLocation mu with
              | .error k => Except.error k
              | .ok v => Except.ok (v, ls, m)
            | _, _ => Except.error FaultKind.unsupported) = .ok x at h
          cases ht : Trusted.MirSemantics.getElem? tys k with
          | none => rw [ht] at h; injection h
          | some t =>
            rw [ht] at h
            cases t with
            | opaquePanicLocation =>
              cases hs : Trusted.MirSemantics.getElem? ls k with
              | none => rw [hs] at h; injection h
              | some s =>
                rw [hs] at h
                dsimp only at h
                cases hr : reborrowPanicLocation s .opaquePanicLocation mu with
                | error e => rw [hr] at h; injection h
                | ok v =>
                  rw [hr] at h
                  injection h with h
                  exact .inr ⟨rfl, rfl, rfl, s, v, rfl, hr, h.symm⟩
            | _ => injection h
        | _ => exact .inl h
    | _ => exact .inl (hOther fun hc => by cases hc)

/-- A borrow that refers to memory. -/
theorem ref_lift
    (h : evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt = .ok x) :
    evalRvalueV2 tys ls m d (.ref mu ⟨k, ps⟩) vt = .ok x := by
  refine (ref_eval fun hp hd => ?_).trans h
  subst hp
  subst hd
  unfold evalRefRvalueV2 at h
  dsimp only at h
  cases ht : Trusted.MirSemantics.getElem? tys k with
  | none => rw [ht] at h; injection h
  | some t =>
    rw [ht] at h
    cases hs : Trusted.MirSemantics.getElem? ls k with
    | none => rw [hs] at h; injection h
    | some s =>
      rw [hs] at h
      cases t with
      | ref sm pt =>
        cases s with
        | dead => injection h
        | _ =>
          dsimp only at h
          cases hc : (Mutability.beq sm .shared && Mutability.beq mu .mut) with
          | true => rw [hc] at h; injection h
          | false => rw [hc] at h; injection h
      | _ => cases s <;> injection h

theorem location_eval (ht : Trusted.MirSemantics.getElem? tys k =
      some .opaquePanicLocation) {s : LocalSlot} {v : Val}
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (hr : reborrowPanicLocation s .opaquePanicLocation mu = .ok v) :
    evalRvalueV2 tys ls m .opaquePanicLocation (.ref mu ⟨k, [.deref]⟩) vt =
      .ok (v, ls, m) := by
  change (match Trusted.MirSemantics.getElem? tys k,
      Trusted.MirSemantics.getElem? ls k with
    | some .opaquePanicLocation, some slot =>
      match reborrowPanicLocation slot .opaquePanicLocation mu with
      | .error k => Except.error k
      | .ok v => Except.ok (v, ls, m)
    | _, _ => Except.error FaultKind.unsupported) = _
  rw [ht, hs]
  dsimp only
  rw [hr]

end

end Anneal.EquivV2
