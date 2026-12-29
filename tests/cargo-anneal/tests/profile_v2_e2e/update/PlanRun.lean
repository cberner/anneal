-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanSpec
import EditProof

namespace Update.Plan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine EditCheck

variable {σ τ : Type} {a : Trial σ τ} {b : Direct.Instance} {m : Call.Method}
    {init : Regs} {id : Nat} {w : Work} {c : Config}

theorem count {read i rs xs}
    (h : Payment.check c read i rs xs = true) : rs.length = xs.length := by
  induction rs generalizing i xs with
  | nil => cases xs <;> cases h; rfl
  | cons r rs ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      obtain ⟨p, v⟩ := x
      rw [Payment.check, Bool.and_eq_true] at h
      exact congrArg Nat.succ (ih h.2)

private theorem certified {e : Engine σ} {db : Direct.Backend τ} {x q post}
    (engine : Installed id e) (runs : Launch id m b init db x q post) :
    Caller.Certified e id m b init db x q post := by
  cases engine with
  | ordinary => exact runs.1.2.1
  | tagged => exact runs.1.2.2

theorem Trial.Ran.map {p q : Out → Prop} (h : a.Ran c w p)
    (apply : ∀ out, p out → q out) : a.Ran c w q := by
  obtain ⟨out, n, works, only, saved, size, run, post⟩ := h
  exact ⟨out, n, works, only, saved, size, run, apply out post⟩

noncomputable def Trial.result (trial : Trial σ τ) :=
  Memory.result trial.raw.pages trial.raw.e.program trial.raw.id trial.raw.q

def Trial.Observed (trial : Trial σ τ) (fixed : Bool) :=
  Memory.Observes trial.raw.e.program trial.raw.id fixed trial.raw.pages
    trial.raw.q (trial.db.read trial.held)

-- Tie the validated call to the engine that ran it, including all
-- successful budgets. Obtain the held version from the service log.
theorem Trial.executed {post : τ → Machine.Result → Prop}
    (valid : a.Valid m.fixed m.config id)
    (owner : m.outer.owner = account m.config Public.slot)
    (launch : Launch id m b init a.db a.before w.q post)
    (accepted : a.check b m init w = true) :
    a.Ran m.config w (fun out =>
      post a.held (a.result out) ∧ a.Observed m.fixed out) := by
  have installed := certified valid.engine launch
  rw [← valid.entry] at installed
  rw [Trial.check, Bool.and_eq_true] at accepted
  have size : w.q.requests.length = a.history.writes.length := count accepted.1
  have prepared : (a.worker b m w).Prepared m a.db a.history := by
    refine ⟨owner, valid.config.symm, valid.fixedWidth.symm, rfl, valid.service, ?_⟩
    change a.history.accepts a.db a.raw.c w.q = true
    rw [valid.config]
    exact accepted.1
  obtain ⟨_, actual⟩ := Worker.verified.2 _ _ _ _ _ _ _ prepared accepted.2
  obtain ⟨out, n, works, only, paid, effect, good, read⟩ := actual post installed
  refine ⟨out, n, works, only, paid.trans size, size, ?_, ?_, ?_⟩
  · unfold Trial.held
    rw [← size]
    exact effect
  · unfold Trial.held
    rw [← size]
    exact good
  · unfold Trial.Observed Trial.held
    rw [← size]
    exact read

end Update.Plan
