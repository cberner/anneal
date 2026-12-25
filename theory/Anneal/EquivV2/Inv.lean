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

end Anneal.EquivV2
