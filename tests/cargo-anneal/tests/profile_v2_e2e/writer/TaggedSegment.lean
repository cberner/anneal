-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedBuilder

namespace FirstInsert.Tagged
open Trusted.MirSemantics Update Update.Machine EditCheck CallPause

-- Cross a service edge only at its occurrence in the recorded
-- sequence. Record the raw progress needed by both the event log
-- and the controller's call checker.
variable {σ : Type} (t : Case σ)

private noncomputable def one (ids : List Nat) (x : σ) :
    Option (σ × List Nat) :=
  match t.e.tick x with
  | .step y =>
    if decide (t.e.depth x ≤ t.e.depth y + 1) then some (y, ids)
    else none
  | .fault .unsupported =>
    match ids, t.f x with
    | i :: tail, some (j, y) =>
      if Nat.beq i j && edge t.e x y i then some (y, tail)
      else none
    | _, _ => none
  | _ => none

private theorem advanced {x y : σ} {ids more : List Nat}
    (got : one t ids x = some (y, more)) :
    proceed t.e t.f x = some y ∧
    ∀ n, EmptyEdit.first t.e t.f (n+1) ids x = EmptyEdit.first t.e t.f n more y := by
  unfold one at got
  unfold proceed
  split at got
  · rename_i step
    split at got
    · rename_i depth
      cases got
      refine ⟨by rw [step], ?_⟩
      intro n
      rw [EmptyEdit.first.eq_def]
      simp only [step, depth, ite_true]
    · cases got
  · rename_i fault
    split at got
    · rename_i i xs j z list served
      split at got
      · rename_i ok
        cases got
        rw [Bool.and_eq_true, Nat.beq_eq] at ok
        obtain ⟨rfl, valid⟩ := ok
        refine ⟨?_, ?_⟩
        · simp only [fault, served, valid, ite_true]
        · intro n
          rw [EmptyEdit.first.eq_def]
          simp only [fault, served, Nat.beq_refl, EmptyEdit.edge, valid, Bool.true_and, ite_true]
      · cases got
    · cases got
  · cases got

-- A leaf builder runs below the public, helper and worker frames.
-- Check the counter along every transition up to the next cut.
noncomputable def segment : Nat → List Nat → σ → Option σ
  | 0, ids, x => if ids.isEmpty then some x else none
  | n + 1, ids, x =>
    match one t ids x with
    | none => none
    | some (y, more) =>
      if decide (t.posted x ≤ t.posted y) && decide (3 < t.e.depth y) then
        segment n more y
      else none

def skip (_ : Unit) (_ : σ × σ) := ()
private def stop (k : Nat) (_ : σ) := k == 0

theorem joined {x y : σ} {ids n}
    (got : segment t n ids x = some y) :
    EmptyEdit.first t.e t.f n ids x = some y ∧
      collectUntil t 3 skip stop (n+1) x () = some (y, ()) := by
  induction n generalizing ids x with
  | zero =>
    cases ids with
    | nil => cases Option.some.inj (show some x = some y from got); exact ⟨rfl, rfl⟩
    | cons => cases got
  | succ n ih =>
    rw [segment] at got
    split at got
    · cases got
    · rename_i z next ran
      split at got
      · rename_i ordered
        obtain ⟨step, fwd⟩ := advanced t ran
        obtain ⟨taken, paid⟩ := ih got
        refine ⟨(fwd n).trans taken, ?_⟩
        rw [collectUntil]
        have more : stop (n+1) x = false := rfl
        simp only [more, Bool.false_eq_true, ite_false, step, ordered, ite_true]
        exact paid
      · cases got

end FirstInsert.Tagged
