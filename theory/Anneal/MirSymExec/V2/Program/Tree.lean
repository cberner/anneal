-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.InitLemmas
public import Anneal.MirWp.V2StepShield

public section

/-!
# Symbolic execution across frames

A branch tests a symbolic Lean Boolean. A requirement records an obligation
on the path that reaches it. For instance, a write of a symbolic integer
requires that its bits fit its MIR type. A stuck path cannot establish any
postcondition. A segment can stop at the fuel limit and leave a residual
proof obligation for the caller.

We specialize one transition at a time. Each specialization has to prove
`Represents` for the *actual* transition. This lets us compose instruction
rules before choosing the postcondition, and keeps ordinary steps that
already reduce on symbolic inputs in the trusted evaluator.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

inductive Plan (α : Type) where
  | leaf (value : α)
  | require (condition : Prop) (next : Plan α)
  | branch (test : Bool) (yes no : Plan α)
  | stuck

namespace Plan

@[expose] def bind {α β : Type} (k : α → Plan β) : Plan α → Plan β
  | .leaf x => k x
  | .require h t => .require h (bind k t)
  | .branch b t e => .branch b (bind k t) (bind k e)
  | .stuck => .stuck

@[expose] def Holds {α : Type} (post : α → Prop) : Plan α → Prop
  | .leaf x => post x
  | .require h t => h ∧ Holds post t
  | .branch b t e => if b then Holds post t else Holds post e
  | .stuck => False

@[expose] def Represents {α : Type} (x : α) (t : Plan α) : Prop :=
  ∀ post, t.Holds post → post x

theorem holds_bind {α β : Type} (post : β → Prop) (k : α → Plan β)
    (t : Plan α) :
    (t.bind k).Holds post ↔ t.Holds (fun x => (k x).Holds post) := by
  induction t with
  | leaf _ => exact Iff.rfl
  | require _ _ ih => exact and_congr_right (fun _ => ih)
  | branch b _ _ h₁ h₂ =>
    cases b with
    | true => exact h₁
    | false => exact h₂
  | stuck => exact Iff.rfl

theorem represents_bind {α β : Type} {x : α} {t : Plan α}
    {k : α → Plan β} {y : β}
    (ht : t.Represents x) (hk : (k x).Represents y) :
    (t.bind k).Represents y := by
  intro post h
  exact hk post (ht _ ((holds_bind post k t).mp h))

theorem represents_leaf {α : Type} (x : α) :
    (leaf x).Represents x := fun _ h => h

theorem represents_stuck {α : Type} (x : α) :
    (stuck : Plan α).Represents x := fun _ h => False.elim h

theorem represents_require {α : Type} {x : α} {t : Plan α} {c : Prop}
    (h : c → t.Represents x) : (require c t).Represents x :=
  fun post hh => h hh.1 post hh.2

/-- Keep a value symbolic even if a test inside its definition is stuck.
The equality is a proof obligation, never an assumption. -/
@[expose] def predict {α : Type} (x y : α) : Plan α :=
  .require (x = y) (.leaf y)

theorem represents_predict {α : Type} (x y : α) :
    (predict x y).Represents x := by
  apply represents_require
  intro h
  cases h
  exact represents_leaf _

end Plan

theorem splitPath {α : Type} {post : α → Prop} {b : Bool} {t f : Plan α}
    (yes : b = true → t.Holds post) (no : b = false → f.Holds post) :
    (Plan.branch b t f).Holds post := by
  cases b with
  | true => exact yes rfl
  | false => exact no rfl

abbrev Transition := StepResult State TerminalOut

/-- Execute up to `fuel` transitions or a chosen cutpoint. An unfinished
path carries the entire state. Its continuation has to prove `RunsV2`
there, even if the fuel ran out before the cutpoint. -/
@[expose] def explore {α : Type}
    (step : α → State → Plan Transition) (remember : α → State → α)
    (stop : State → Bool) : Nat → α → State → Plan Transition
  | 0, _, s => .leaf (.step s)
  | n + 1, hint, s =>
    if stop s then .leaf (.step s)
    else
      (step hint s).bind (fun r =>
        match r with
        | .step t => explore step remember stop n (remember hint s) t
        | .done out => .leaf (.done out)
        | .fault _ => .stuck)

@[expose] def Continues (p : Program) (post : TerminalOut → Prop) :
    Transition → Prop
  | .step s => RunsV2 p post s
  | .done o => post o
  | .fault _ => False

theorem explore_sound {α : Type} {p : Program}
    {step : α → State → Plan Transition} {remember : α → State → α}
    {stop : State → Bool}
    (h : ∀ hint s, (step hint s).Represents (evalStepV2 p s))
    (post : TerminalOut → Prop) (n : Nat) (hint : α) (s : State)
    (ht : (explore step remember stop n hint s).Holds (Continues p post)) :
    RunsV2 p post s := by
  induction n generalizing hint s with
  | zero => exact ht
  | succ n ih =>
    rw [explore] at ht
    cases hs : stop s with
    | true => rw [hs] at ht; exact ht
    | false =>
      rw [ite_bool_false hs] at ht
      have hNext := h hint s _ ((Plan.holds_bind _ _ _).mp ht)
      cases he : evalStepV2 p s with
      | fault _ => rw [he] at hNext; exact False.elim hNext
      | done out => rw [he] at hNext; exact runsV2_done he hNext
      | step t => rw [he] at hNext; exact runsV2_step he (ih _ t hNext)

/-- A complete run requires an actual terminal result on the taken path.
Neither reaching a cut nor using up the budget counts as a result. -/
@[expose] def finish : Transition → Plan TerminalOut
  | .done o => .leaf o
  | _ => .stuck

theorem finish_sound {p : Program} {post : TerminalOut → Prop}
    {t : Plan Transition} (h : (t.bind finish).Holds post) :
    t.Holds (Continues p post) := by
  induction t with
  | stuck => exact False.elim h
  | leaf r =>
    cases r with
    | done _ => exact h
    | _ => exact False.elim h
  | require _ _ ih => exact ⟨h.1, ih h.2⟩
  | branch b _ _ ht he =>
    cases b with
    | true => exact ht h
    | false => exact he h

end Anneal.MirSymExec.V2.ProgramExec
