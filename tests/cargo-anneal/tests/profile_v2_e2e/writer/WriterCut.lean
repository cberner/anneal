-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyEdit

namespace EmptyEdit
open Trusted.MirSemantics Trusted.Framework Update.Machine

variable {σ : Type} (e : Engine σ) (reply : Stub σ)

-- Cut before the remaining service calls, keeping every frame and
-- allocation. Joining the two proofs restores the original budget.
noncomputable def first : Nat → List Nat → σ → Option σ
  | 0, ids, x => if ids.isEmpty then some x else none
  | n + 1, ids, x =>
    match e.tick x with
    | .step y =>
      if decide (e.depth x ≤ e.depth y + 1) then first n ids y
      else none
    | .fault .unsupported =>
      match ids, reply x with
      | i :: tail, some (j, y) =>
        if Nat.beq i j && EmptyEdit.edge e x y i then first n tail y else none
      | _, _ => none
    | _ => none

theorem after {n ids x y} (h : first e reply n ids x = some y)
    (m : Nat) (more : List Nat) :
    EmptyEdit.execute e reply (m + n) (ids ++ more) x =
      EmptyEdit.execute e reply m more y := by
  induction n generalizing ids x with
  | zero =>
    cases ids with
    | nil => cases Option.some.inj (show some x = some y from h); rfl
    | cons => cases h
  | succ n ih =>
    rw [first.eq_def] at h
    rw [Nat.add_succ, EmptyEdit.execute.eq_def]
    dsimp only at h ⊢
    split at h
    · rename_i step
      split at h
      · rename_i below
        simp only [step, below, ite_true]
        exact ih h
      · cases h
    · rename_i fault
      rw [fault]
      split at h
      · rename_i next
        split at h
        · rename_i yes
          simp only [List.cons_append, next, yes, ite_true]
          exact ih h
        · cases h
      · cases h
    · cases h

end EmptyEdit
