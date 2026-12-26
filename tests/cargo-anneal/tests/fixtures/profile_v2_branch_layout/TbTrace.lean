-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Anneal.MirWp.TbFraming

namespace TbTrace
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

-- The proof can follow the evaluator from one program point to
-- another, or through an actual return. Runs disables the former
-- endpoint so a complete execution must reach a terminal result.
inductive Chain (p : Program) (mi : TbProgramMeta)
    (post : TerminalOut → Prop) (stop : StateTb → Prop) : StateTb → Prop where
  | reached {s : StateTb} (goal : stop s) : Chain p mi post stop s
  | step {s t : StateTb} (actual : evalStepTbWith p mi 0 s = .step t)
      (next : Chain p mi post stop t) : Chain p mi post stop s
  | done {s : StateTb} {o : TerminalOut}
      (actual : evalStepTbWith p mi 0 s = .done o) (result : post o) :
    Chain p mi post stop s

abbrev Runs (p : Program) (mi : TbProgramMeta) (post : TerminalOut → Prop) :=
  Chain p mi post (fun _ => False)

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {s t : StateTb} {stop : StateTb → Prop}

theorem steps (n : Nat) (eq : runNStepsTb p mi n s = some t)
    (next : Chain p mi post stop t) : Chain p mi post stop s := by
  induction n generalizing s with
  | zero => exact Option.some.inj eq ▸ next
  | succ n ih =>
    rw [runNStepsTb] at eq
    cases e : evalStepTbWith p mi 0 s with
    | step t => rw [e] at eq; exact .step e (ih eq)
    | fault _ | done _ => rw [e] at eq; cases eq

private theorem Runs.exec (h : Runs p mi post s) :
    ∃ fuel, execOutcomeStateTb p mi post (fun _ => False) fuel s := by
  induction h with
  | reached h => exact False.elim h
  | step e _ ih =>
    let ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [execOutcomeStateTb, e]; exact hn⟩
  | done e ho => exact ⟨1, by rw [execOutcomeStateTb, e]; exact ho⟩

private theorem Runs.finite (h : Runs p mi post s) (trace : Nat → StateTb)
    (moves : ∀ n, StepTbWith p mi (trace n) (.step (trace (n + 1))))
    (i : Nat) (atStep : trace i = s) : False := by
  have step (n : Nat) :
      evalStepTbWith p mi 0 (trace n) = .step (trace (n + 1)) := by
    let ⟨c, hc, heval⟩ := moves n
    rw [show c = 0 from hc] at heval
    exact heval
  induction h generalizing i with
  | reached h => exact False.elim h
  | step e _ ih =>
    have next := step i
    rw [atStep, e] at next
    exact ih (i + 1) (StepResult.step.inj next).symm
  | done e _ =>
    have next := step i
    rw [atStep, e] at next
    cases next

theorem Runs.result (h : Runs p mi post s) :
    ∃ t o, ReachesTbWith p mi s t ∧ StepTbWith p mi t (.done o) ∧ post o := by
  induction h with
  | reached h => exact False.elim h
  | step e _ ih =>
    let ⟨t, o, reach, last, ok⟩ := ih
    exact ⟨t, o, reachesTbWith_prepend ⟨0, rfl, e⟩ reach, last, ok⟩
  | done e ho => exact ⟨_, _, .refl _, ⟨0, rfl, e⟩, ho⟩

theorem outcome {q : Query} {out : TerminalOut}
    (start : initStateTbWith p mi q = .ok s)
    (h : Runs p mi (fun o => o = out) s) :
    WellFormedTbWith p mi q ∧ ¬ DivergesTbWith p mi q ∧
      BehaviorTbWith p mi q out ∧
      ∀ o, BehaviorTbWith p mi q o → o = out := by
  let ⟨n, hn⟩ := h.exec
  let good := wellFormed_and_post_of_execOutcomeStateTb p mi q n _ _ start hn
  refine ⟨good.1, ?_, ?_, good.2⟩
  · intro infinite
    let ⟨_, init, trace, first, step⟩ := infinite
    exact h.finite trace step 0 (first.trans (Except.ok.inj (init.symm.trans start)))
  · let ⟨last, o, reach, step, ok⟩ := h.result
    unfold BehaviorTbWith ReachesResultTbWith
    rw [start]
    exact ⟨last, reach, ok ▸ step⟩

end TbTrace
