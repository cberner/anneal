-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MirEvalClient

namespace MVCC.MirEval
open ControllerPath
open MirView (Body Block Edge Statement)

variable {M : Type} {d : Device M} {x y : M}

theorem deterministic (d : Device M) : TypedPath.Deterministic d.machine := by
  intro pc op x y z a b
  exact Option.some.inj (Eq.trans (Eq.symm a) b)

theorem listIff {pc ss} :
    statements d pc x ss = some y ↔ Statements d.machine pc x ss y := by
  induction ss generalizing x with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons s ss ih =>
    rw [statements, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨mid, first, rest⟩
      exact .cons first (ih.mp rest)
    · intro h
      cases h with
      | cons first rest => exact ⟨_, first, ih.mpr rest⟩

theorem nextIff {e value target} :
    next d x e = some (value, target) ↔ Successor d.machine x e value target := by
  constructor
  · intro h
    cases e with
    | jump k => cases h; exact .jump
    | drop p k r => cases h; exact .drop
    | call f as dest k =>
      cases k with
      | none => cases h
      | some k => cases h; exact .call
    | check a ok k what as =>
      simp only [next, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨n, read, step⟩ := h
      by_cases eq : n = (if ok then 1 else 0)
      · rw [ite_eq_left eq] at step
        subst n
        cases step
        exact .check read
      · rw [ite_eq_right eq] at step
        cases step
    | switch a arms other =>
      simp only [next, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨n, read, step⟩ := h
      cases step
      exact .branch read
    | done => cases h; exact .done
    | unreachable => cases h
  · intro h
    cases h with
    | jump | call | drop | done => rfl
    | check read =>
      simp only [Device.machine] at read
      simp only [next, read, Option.bind_eq_bind, Option.bind_some, ite_true]
    | branch read =>
      simp only [Device.machine] at read
      simp only [next, read, Option.bind_eq_bind, Option.bind_some]

theorem fetchEq (b : Body) (pc : Nat) : fetchBlock b pc = MirView.fetch b pc := by
  unfold fetchBlock
  split
  · rename_i small
    rw [MirView.fetch, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  · rfl

theorem computed {b : Body} {pc vs n} (w : Run b d.machine pc x vs y)
    (size : vs.length ≤ n) : run d b n pc x = some (vs, y) := by
  induction w generalizing n with
  | endAt => cases n <;> rfl
  | block found body go edge tail ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ size)
    | succ n =>
      have h := ih (Nat.le_of_succ_le_succ size)
      simp only [Device.machine] at edge
      simp only [run, tick, fetchEq, found, listIff.mpr body, nextIff.mpr go, edge, h,
        Option.bind_eq_bind, Option.bind_some]

theorem sound {b : Body} {pc vs n} (r : run d b n pc x = some (vs, y)) :
    Run b d.machine pc x vs y ∧ vs.length ≤ n := by
  induction n generalizing pc x vs with
  | zero =>
    cases pc with
    | none => cases r; exact ⟨.endAt, Nat.le_refl _⟩
    | some pc => cases r
  | succ n ih =>
    cases pc with
    | none => cases r; exact ⟨.endAt, Nat.zero_le _⟩
    | some pc =>
      simp only [run, tick, fetchEq, Option.bind_eq_bind, Option.bind_eq_some_iff] at r
      obtain ⟨t, ⟨code, found, mid, body, ⟨value, target⟩, go, z, edge, step⟩,
        ⟨rest, last⟩, tail, ret⟩ := r
      cases step
      cases ret
      obtain ⟨suffix, len⟩ := ih tail
      exact ⟨.block found (listIff.mp body) (nextIff.mp go) edge suffix, Nat.succ_le_succ len⟩

theorem law : Law := by
  intro M d
  exact ⟨deterministic d, fun _ _ _ _ _ _ => ⟨sound, fun w => computed w.1 w.2⟩⟩

end MVCC.MirEval
