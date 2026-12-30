-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallBoundary

namespace CallPause
open Update Update.Machine EditCheck EditCheck.Worker

variable {σ : Type} {t : Case σ} {d n k : Nat} {x y z : σ}

variable {α : Type} {step : α → σ × σ → α} {a b c : α}

noncomputable def finish (t : Case σ) (d : Nat) (step : α → σ × σ → α)
    (k : Nat) (x : σ) (a : α) (check : Option (σ × σ) → Bool) : Option (σ × α) :=
  match t.trail d k x with
  | some (z, path) =>
    if ascending t.posted (t.visible z) 0 path && check path.getLast? then
      some (z, path.foldl step a)
    else none
  | none => none

-- A checkpoint preserves the entire state and the observation
-- accumulated on the way there. Every check on the final edge
-- is preserved, in particular the saved return link. Chaining
-- cuts spends the sum of the individual budgets.
def Prefix (t : Case σ) (d : Nat) (step : α → σ × σ → α)
    (n : Nat) (x y : σ) (a b : α) :=
  ∀ k z c check, finish t d step k y b check = some (z, c) →
    finish t d step (k + n) x a check = some (z, c)

theorem prefixOf {stop}
    (checked : collectUntil t d step stop n x a = some (y, b)) :
    Prefix t d step n x y a b := by
  intro m z u check done
  unfold finish at done
  split at done
  · rename_i w path found
    split at done
    · rename_i ordered
      cases done
      obtain ⟨asc, link⟩ := (Bool.and_eq_true _ _).mp ordered
      obtain ⟨xs, run, order, same, final⟩ := extend checked found asc
      simp only [finish, run, order, final, link, Bool.and_self, ite_true, same]
    · cases done
  · cases done

theorem Prefix.next (p : Prefix t d step n x y a b)
    (q : Prefix t d step k y z b c) :
    Prefix t d step (k + n) x z a c := by
  intro m u v check done
  rw [← Nat.add_assoc]
  exact p _ _ _ check (q m u v check done)

def Observed (w : Worker σ) (step : α → σ × σ → α) (x z : σ) (a c : α) :=
  ∃ path, w.t.trail (w.t.e.depth x) w.fuel x = some (z, path) ∧
    ascending w.t.posted (w.t.visible z) 0 path = true ∧
    path.foldl step a = c

theorem Prefix.finished {w : Worker σ} {i : Nat}
    (p : Prefix w.raw d step n x y a b) (level : w.raw.e.depth x = d)
    (budget : w.fuel = i + n)
    (returned : finish w.raw d step i y b (linked w x) = some (z, c)) :
    Observed w step x z a c ∧ Valid w (fun _ => some z) x := by
  have endAt := p i z c (linked w x) returned
  rw [← budget, finish] at endAt
  change w.t.e.depth x = d at level
  split at endAt
  · rename_i _ path found
    split at endAt
    · rename_i seen
      cases endAt
      have trail : w.t.trail (w.t.e.depth x) w.fuel x = some (z, path) := by
        rw [sameTrail, level]
        exact found
      obtain ⟨asc, link⟩ := (Bool.and_eq_true _ _).mp seen
      refine ⟨⟨path, trail, asc, rfl⟩, ?_⟩
      intro u h
      cases h
      exact ⟨path, trail, asc, link⟩
    · cases endAt
  · cases endAt

end CallPause
