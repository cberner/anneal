-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.Core
public import Anneal.Framework.StepWp

/-!
# Runs of programs with a choice of results

`execProgV2` follows one run. That is enough for a program without an operation
that has a choice of results (`isChoiceOpV2`). `wpProgV2` asks for the outcome
of every run, so it also covers a call of such an operation, for example
`CoreCallOp.ptrAlignOffset`.
-/

public section

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp

/-- Every run from `s` ends within `fuel` steps with an outcome that satisfies
`post`. -/
@[expose] def wpStateV2 (p : Program) (fuel : Nat) (s : State)
    (post : TerminalOut → Prop) : Prop :=
  wpStepPred (ValidChoiceV2 p) (evalStepV2Choice p) (fun _ => post)
    (fun _ _ => False) fuel s

/-- Every run of `p` from `q` ends within `fuel` steps with an outcome that
satisfies `post`. -/
@[expose] def wpProgV2 (p : Program) (fuel : Nat) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  match initStateV2 p q with
  | .error _ => False
  | .ok s₀ => wpStateV2 p fuel s₀ post

variable {p : Program} {q : Query} {post : TerminalOut → Prop} {fuel : Nat}
  {s s' : State}

private theorem choice_eq {r : StepResult State TerminalOut}
    (h : evalStepV2 p s = r) (supported : r ≠ .fault .unsupported) (c : Choice) :
    evalStepV2Choice p c s = r := by
  subst h
  exact evalStepV2Choice_eq_of_ne_unsupported c supported

/-- A step for which the evaluator has no choice. -/
theorem wpStateV2_step (h : evalStepV2 p s = .step s')
    (rest : wpStateV2 p fuel s' post) : wpStateV2 p (fuel + 1) s post := by
  refine ⟨⟨0, validChoiceV2_zero p s⟩, fun c _ => ?_⟩
  rw [choice_eq h (fun h => nomatch h) c]
  exact rest

/-- The last step of a run if the evaluator has no choice there. -/
theorem wpStateV2_done {out : TerminalOut} (h : evalStepV2 p s = .done out)
    (holds : post out) : wpStateV2 p (fuel + 1) s post := by
  refine ⟨⟨0, validChoiceV2_zero p s⟩, fun c _ => ?_⟩
  rw [choice_eq h (fun h => nomatch h) c]
  exact holds

/-- A step with a choice of results. -/
theorem wpStateV2_choice
    (rest : ∀ c : Choice, ValidChoiceV2 p s c →
      ∃ s', evalStepV2Choice p c s = .step s' ∧ wpStateV2 p fuel s' post) :
    wpStateV2 p (fuel + 1) s post := by
  refine ⟨⟨0, validChoiceV2_zero p s⟩, fun c valid => ?_⟩
  let ⟨s', h, holds⟩ := rest c valid
  rw [h]
  exact holds

private theorem reaches_iff {s₁ s₂ : State} :
    ReachesV2 p s₁ s₂ ↔
      StepReaches (ValidChoiceV2 p) (evalStepV2Choice p) s₁ s₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih step
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih step

/-- A program that satisfies `wpProgV2` is well-formed from `q`, every behavior
satisfies `post`, and there is one. -/
theorem wellFormed_and_spec_of_wpV2 (h : wpProgV2 p fuel q post) :
    SatisfiesPostV2 p q post ∧ ¬ DivergesV2 p q ∧
      ∃ out, BehaviorV2 p q out ∧ post out := by
  unfold wpProgV2 at h
  cases init : initStateV2 p q with
  | error _ => rw [init] at h; exact h.elim
  | ok s₀ =>
    rw [init] at h
    have ends {s : State} {r : StepResult State TerminalOut}
        (reach : ReachesV2 p s₀ s) (step : StepV2 p s r) :
        match r with
        | .step _ => True
        | .done out => post out
        | .fault _ => False := by
      let ⟨fuel', here⟩ := wpStepPred_of_reaches h (reaches_iff.mp reach)
      let ⟨c, valid, eval⟩ := step
      cases fuel' with
      | zero => exact here.elim
      | succ _ =>
        have branch := here.2 c valid
        rw [eval] at branch
        cases r with
        | step _ => trivial
        | done _ => exact branch
        | fault _ => exact branch
    refine ⟨⟨⟨⟨s₀, init, fun s _ => ⟨0, validChoiceV2_zero p s⟩⟩, ?_⟩, ?_⟩,
      ?_, ?_⟩
    · intro k bad
      unfold ReachesResultV2 at bad
      rw [init] at bad
      let ⟨_, reach, step⟩ := bad
      exact ends reach step
    · intro out behavior
      unfold BehaviorV2 ReachesResultV2 at behavior
      rw [init] at behavior
      let ⟨_, reach, step⟩ := behavior
      exact ends reach step
    · intro ⟨s, init', trace, start, steps⟩
      rw [init] at init'
      cases init'
      rw [← start] at h
      exact not_infinite_trace_of_wpStepPred trace h steps
    · let ⟨s, r, reach, step, holds⟩ := exists_terminal_of_wpStepPred h
      cases r with
      | step _ => exact holds.elim
      | fault _ => exact holds.elim
      | done out =>
        refine ⟨out, ?_, holds⟩
        unfold BehaviorV2 ReachesResultV2
        rw [init]
        exact ⟨s, reaches_iff.mpr reach, step⟩

end Anneal.MirWp

end
