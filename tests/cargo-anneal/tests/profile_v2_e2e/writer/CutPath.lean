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
    (k : Nat) (x : σ) (a : α) : Option (σ × α) :=
  match t.trail d k x with
  | some (z, path) =>
    if ascending t.posted (t.visible z) 0 path then
      some (z, path.foldl step a)
    else none
  | none => none

-- A checkpoint preserves the entire state and the observation
-- accumulated on the way there. Chaining cuts spends the sum
-- of the individual budgets.
def Prefix (t : Case σ) (d : Nat) (step : α → σ × σ → α)
    (n : Nat) (x y : σ) (a b : α) :=
  ∀ k z c, finish t d step k y b = some (z, c) →
    finish t d step (k + n) x a = some (z, c)

theorem prefixOf {stop}
    (checked : collectUntil t d step stop n x a = some (y, b)) :
    Prefix t d step n x y a b := by
  intro m z u done
  unfold finish at done
  split at done
  · rename_i w path found
    split at done
    · rename_i ordered
      cases done
      obtain ⟨xs, run, order, same⟩ := extend checked found ordered
      simp only [finish, run, order, ite_true, same]
    · cases done
  · cases done

theorem Prefix.next (p : Prefix t d step n x y a b)
    (q : Prefix t d step k y z b c) :
    Prefix t d step (k + n) x z a c := by
  intro m u v done
  rw [← Nat.add_assoc]
  exact p _ _ _ (q m u v done)

def Observed (w : Worker σ) (step : α → σ × σ → α) (x z : σ) (a c : α) :=
  ∃ path, w.t.trail (w.t.e.depth x) w.fuel x = some (z, path) ∧
    ascending w.t.posted (w.t.visible z) 0 path = true ∧
    path.foldl step a = c

theorem Prefix.finished {w : Worker σ} {i : Nat}
    (p : Prefix w.raw d step n x y a b) (level : w.raw.e.depth x = d)
    (budget : w.fuel = i + n)
    (returned : finish w.raw d step i y b = some (z, c)) :
    Observed w step x z a c := by
  have endAt := p i z c returned
  rw [← budget, finish] at endAt
  rw [Observed, sameTrail]
  change w.t.e.depth x = d at level
  rw [level]
  split at endAt
  · rename_i _ path found
    split at endAt
    · rename_i seen
      cases endAt
      exact ⟨path, found, seen, rfl⟩
    · cases endAt
  · cases endAt

theorem Observed.valid {w : Worker σ} (checked : Observed w step x z a c) :
    Valid w (fun _ => some z) x := by
  intro u h
  cases h
  obtain ⟨path, run, order, _⟩ := checked
  exact ⟨path, run, order⟩

end CallPause
