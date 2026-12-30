-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditProof

namespace CallPause
open Spec Update Update.Machine EditCheck EditCheck.Worker

variable {σ : Type} (t : Case σ) (d : Nat)

-- The worker supplies the request list when it validates the
-- insertion lease. Collecting the execution path itself depends
-- only on the engine and handler, so the raw checkpoints still apply.
theorem sameTrail (w : Worker σ)
    (d n : Nat) (x : σ) : w.t.trail d n x = w.raw.trail d n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Case.trail, Case.trail]
    simp only [ih]
    rfl

-- A cut inside an ordinary controller call. Preserve the entire
-- machine state. Reject any reversed publication, early return or
-- failed step. Only the caller of the test selects a stopping point.
noncomputable def collectUntil {α : Type} (step : α → σ × σ → α)
    (stop : Nat → σ → Bool) : Nat → σ → α → Option (σ × α)
  | 0, _, _ => none
  | n + 1, x, acc =>
    if stop n x then some (x, acc)
    else
      match proceed t.e t.f x with
      | none => none
      | some y =>
        if decide (t.posted x ≤ t.posted y) && decide (d < t.e.depth y) then
          collectUntil step stop n y (step acc (x, y))
        else none

noncomputable def untilAt (stop : σ → Bool) (n : Nat) (x : σ) :=
  (collectUntil t d (fun _ _ => ()) (fun _ => stop) n x ()).map Prod.fst

noncomputable def tail (n : Nat) (accept : Option (σ × σ) → Bool)
    (x : σ) : Option σ :=
  match t.trail d n x with
  | some (y, path) =>
    if ascending t.posted (t.visible y) 0 path && accept path.getLast? then
      some y
    else none
  | none => none

-- The original call site checks the last edge of the same trail
-- that paid for the publications, even across a checkpoint.
def Sound (n : Nat) (accept : σ → Option (σ × σ) → Bool)
    (resume : σ → Option σ) :=
  ∀ x y, resume x = some y → ∃ path, t.trail d n x = some (y, path) ∧
    ascending t.posted (t.visible y) 0 path = true ∧ accept x path.getLast? = true

variable {t d} {x y : σ} {n k : Nat}

private theorem more {path}
    (h : t.trail d n x = some (y, path)) :
    t.trail d (k + n) x = some (y, path) := by
  induction n generalizing x y path with
  | zero => cases h
  | succ n ih =>
    rw [Nat.add_succ, Case.trail]
    rw [Case.trail] at h
    split at h
    · cases h
    · rename_i z step
      split at h
      · rename_i returned
        rw [ite_eq_left returned]
        exact h
      · rename_i lower
        rw [ite_eq_right lower]
        split at h
        · rename_i nested
          rw [ite_eq_left nested]
          split at h
          · rename_i exit rest ran
            rw [ih ran]
            exact h
          · cases h
        · cases h

-- Every successful segment starts with a transition from its input.
-- This permits a checkpoint after a partial batch of publications.
private theorem begins {path} (h : t.trail d n x = some (y, path)) :
    ∃ z rest, path = (x, z) :: rest := by
  cases n with
  | zero => cases h
  | succ n =>
    rw [Case.trail] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, _, rfl⟩
      · split at h
        · split at h
          · cases h; exact ⟨_, _, rfl⟩
          · cases h
        · cases h

variable {α : Type} {step : α → σ × σ → α} {a b : α}

-- The same observation is obtained on the uncut trail. In
-- particular, the edge entering a checkpoint is counted once.
theorem extend {z rest} {stop : Nat → σ → Bool}
    (first : collectUntil t d step stop n x a = some (y, b))
    (last : t.trail d k y = some (z, rest))
    (sorted : ascending t.posted (t.visible z) 0 rest = true) :
    ∃ path, t.trail d (k + n) x = some (z, path) ∧
      ascending t.posted (t.visible z) 0 path = true ∧
      path.foldl step a = rest.foldl step b ∧ path.getLast? = rest.getLast? := by
  induction n generalizing x a with
  | zero => cases first
  | succ n ih =>
    rw [collectUntil] at first
    split at first
    · cases first
      rw [Nat.add_comm k]
      exact ⟨rest, more last, sorted, rfl, rfl⟩
    · split at first
      · cases first
      · rename_i u action
        split at first
        · rename_i active
          simp only [Bool.and_eq_true, decide_eq_true_eq] at active
          obtain ⟨path, trace, order, same, final⟩ := ih first
          have distinct : ¬(t.e.depth u).beq d = true :=
            fun eq => (Nat.ne_of_gt active.2) (Nat.beq_eq.mp eq)
          refine ⟨(x, u) :: path, ?_, ?_, same, ?_⟩
          case refine_3 =>
            obtain ⟨v, tail, rfl⟩ := begins trace
            exact final
          · rw [Nat.add_succ, Case.trail, action]
            simp only [ite_eq_right distinct, ite_eq_left active.2, trace]
          · obtain ⟨v, tail, rfl⟩ := begins trace
            simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at order ⊢
            exact ⟨Nat.zero_le _, active.1, order.2⟩
        · cases first

theorem composed (stop : σ → Bool) (accept : σ → Option (σ × σ) → Bool) :
    Sound t d (k + n) accept
      (fun x => (untilAt t d stop n x).bind (tail t d k (accept x))) := by
  intro x y h
  change (untilAt t d stop n x).bind (tail t d k (accept x)) = some y at h
  unfold untilAt at h
  cases seen : collectUntil t d (fun _ _ => ()) (fun _ => stop) n x () with
  | none => rw [seen] at h; cases h
  | some p =>
    obtain ⟨u, acc⟩ := p
    rw [seen] at h
    change tail t d k (accept x) u = some y at h
    unfold tail at h
    split at h
    · rename_i z path trail
      split at h
      · rename_i checked
        cases h
        obtain ⟨sorted, last⟩ := Bool.and_eq_true _ _ |>.mp checked
        obtain ⟨xs, run, order, _, eq⟩ := extend seen trail sorted
        exact ⟨xs, run, order, eq.symm ▸ last⟩
      · cases h
    · cases h

end CallPause
