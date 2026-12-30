-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFrameSpec
import EditSteps
import Init.Data.Nat.Basic

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine

theorem Case.checked {σ : Type} {t : Case σ} {b : Bool}
    (h : t.control b = true) (source : t.source = .installed) : b = true := by
  rw [Case.control, source] at h
  exact h

theorem same {a b} (h : compare a b = true) : a = b := by
  induction a using Data.rec_1
      (motive_1 := fun x => ∀ {y}, sameValue x y = true → x = y)
      generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => cases h
  | cons x xs ih it =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [compare, Bool.and_eq_true] at h
      rw [ih h.1, it h.2]
  | _ =>
    rename_i y eq
    cases y
    all_goals
      first
      | exact False.elim (Bool.false_ne_true eq)
      | simp only [sameValue, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at eq
        first
        | rw [eq]
        | rw [eq.1, eq.2]
        | rename_i ih _
          rw [ih eq]
        | rename_i ih _ _
          rw [eq.1, ih eq.2]

theorem matched {v d} (h : matchesData v d = true) : v = some d := by
  cases v with
  | none => cases h
  | some w =>
    change sameValue w d = true at h
    have check : compare [w] [d] = true := by
      rw [compare, h, compare]
      rfl
    cases same check
    rfl

theorem consistent {p q} (h : agreeReads p q = true) : p = q := by
  cases q with
  | none => cases h
  | some v => exact matched h

variable {σ : Type} {e : Engine σ} {s : σ} {xs : List Data}
  {a : Layout σ} {id : Nat}

theorem incoming {accept} (h : argumentsAt e a s accept xs = true) : Incoming e a s xs := by
  unfold argumentsAt at h
  split at h
  · rename_i f frame
    split at h
    · rename_i b regular body
      split at h
      · rename_i bb block
        split at h
        · rename_i call
          split at h
          · rename_i ys args
            simp only [Bool.and_eq_true, Nat.beq_eq, callMatches] at h
            have eq := same h.2.2
            rw [eq] at args
            exact ⟨f, b, bb, _, _, _, _, frame, regular, body, block,
              h.1, call, args⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem returned (h : returnedAt e id s = true) : ReturnsAt e id s := by
  unfold returnedAt at h
  split at h
  · rename_i f frame
    split at h
    · rename_i b regular body
      split at h
      · rename_i bb block
        split at h
        · rename_i ret
          simp only [Bool.and_eq_true, Nat.beq_eq] at h
          exact ⟨f, b, bb, frame, regular, h.1, body, block, h.2, ret⟩
        · cases h
      · cases h
    · cases h
  · cases h

namespace Case

theorem crossed {w : Case σ} {d i : Nat} {x z : σ} {path : List (σ × σ)}
    (h : trail w d i x = some (z, path)) :
    Segment w.e w.view.service d x z path := by
  induction i generalizing x path with
  | zero => cases h
  | succ _ ih =>
    rw [trail] at h
    split at h
    · cases h
    · rename_i first
      split at h
      · rename_i atDepth
        cases h
        exact .stop (EditCheck.next first) (Nat.beq_eq.mp atDepth)
      · split at h
        · rename_i above
          split at h
          · rename_i rest
            cases h
            exact .more (EditCheck.next first) above (ih rest)
          · cases h
        · cases h

theorem account {τ : Type} (t : Case σ) (store : Nat → τ)
    (publish : σ × σ → List PageLog.Request) (z : σ) :
    (t.viewWith store publish).state z = store (t.visible z) := by
  have state (st : Nat → τ) :
      (t.viewWith st publish).state z =
        if Memory.first t.e t.id z then st (t.posted z)
        else match Memory.last t.e z with
          | some out => st (t.saved out.callerMem)
          | none => st (t.posted z) := rfl
  rw [state]
  unfold visible
  cases h : t.publication with
  | none =>
    have prior : t.posted z = 0 := by unfold posted; rw [h]; rfl
    split
    · exact congrArg store prior
    · split
      · rename_i out _
        have final : t.saved out.callerMem = 0 := by unfold saved; rw [h]; rfl
        exact congrArg store final
      · exact congrArg store prior
  | some =>
    change _ = store (if Memory.first t.e t.id z then t.posted z
        else match Memory.last t.e z with
          | some out => t.saved out.callerMem
          | none => t.posted z)
    split
    · rfl
    · split <;> rfl

variable {t : Case σ} {x y z : σ} {d : Nat}

theorem valid (h : t.mayExit z = true) : t.view.validExit z := by
  change if Nat.beq (t.e.depth z) 1 then
    Memory.first t.e t.id z = false ∧ ∃ out, t.e.tick z = .done (.returned out)
    else ∃ w, t.e.tick z = .step w ∧ t.e.depth w < t.e.depth z
  unfold mayExit at h
  split at h
  · rename_i w done
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1]
    exact ⟨h.2, w, done⟩
  · rename_i w stepped
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rw [h.1]
    exact ⟨w, stepped, h.2⟩
  · cases h

theorem lower (ok : t.view.validExit z) (step : Next t.e t.view.service z y) :
    t.e.depth y < t.e.depth z := by
  change (if Nat.beq (t.e.depth z) 1 then
    Memory.first t.e t.id z = false ∧ ∃ out, t.e.tick z = .done (.returned out)
    else ∃ w, t.e.tick z = .step w ∧ t.e.depth w < t.e.depth z) at ok
  have fixed : Determinate t.e t.view.service := one
  split at ok
  · obtain ⟨_, out, done⟩ := ok
    exact False.elim (fixed.2 _ out _ done step)
  · obtain ⟨w, next, less⟩ := ok
    rw [fixed.1 z y w step (.tick next)]
    exact less

-- Any candidate exit is reached without popping this frame. The next
-- step would pop it. Determinacy then fixes the exact return state.
theorem sameExit {a b : σ}
    (u : Span t.e t.view.service d x a) (v : Span t.e t.view.service d x b)
    (za : t.view.validExit a) (zb : t.view.validExit b)
    (da : t.e.depth a = d) (db : t.e.depth b = d) : a = b := by
  induction u with
  | nil =>
    cases v with
    | nil => rfl
    | cons step bound _ =>
      rw [← da] at bound
      exact False.elim (Nat.not_lt_of_ge bound (lower za step))
  | cons step bound _ ih =>
    cases v with
    | nil =>
      rw [← db] at bound
      exact False.elim (Nat.not_lt_of_ge bound (lower zb step))
    | cons step' _ tail =>
      have fixed : Determinate t.e t.view.service := one
      cases fixed.1 _ _ _ step step'
      exact ih tail za da

end Case



def Reply.exits (r : Reply σ) (t : Case σ) (id : Nat) (x : σ) :=
  AtExit t.e t.view id x r.exit r.data (some r.root)

variable {r : Reply σ} {t : Case σ} {id : Nat} {x y z : σ}

theorem Reply.agrees {v p} (h : r.exits t id x)
    (other : AtExit t.e t.view id x z v (some p)) :
    z = r.exit ∧ v = r.data ∧ p = r.root := by
  obtain ⟨a, da, _, za, data, root⟩ := h
  obtain ⟨b, db, _, zb, value, cell⟩ := other
  have eq := Case.sameExit a b za zb da db
  subst z
  exact ⟨rfl, Option.some.inj (value.symm.trans data),
    Option.some.inj (cell.symm.trans root)⟩

theorem Reply.before (h : r.exits t id y)
    (path : Span t.e t.view.service (t.e.depth x) x y)
    (depth : t.e.depth y = t.e.depth x) : r.exits t id x := by
  obtain ⟨a, da, read⟩ := h
  rw [depth] at a da
  exact ⟨path.join a, da, read⟩

theorem finished {v root} (h : finish t id z v root = some r) :
    r = ⟨z, v, root⟩ ∧ r.exits t id z := by
  unfold finish at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true] at ok
    exact ⟨rfl, .nil, rfl, returned ok.1.1.1, Case.valid ok.1.1.2,
      matched ok.1.2, matched ok.2⟩
  · cases h

end EditCheck
