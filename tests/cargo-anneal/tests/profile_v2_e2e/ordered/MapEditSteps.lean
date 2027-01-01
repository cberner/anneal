-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MapEditSpec
import ReturnWorker

namespace Ordered.Edit
open Trusted.MirSemantics
open Spec Dispatch TreeFlow Update Update.Machine Update.Machine.Caller

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {x y z : σ}
    {fixed : Bool} {c : Config} {s : Table.Snapshot τ} {k : Bytes}
    {value : Option Bytes} {i : Table.Invocation σ τ} {out : Out}

-- The first step reaches the same depth or pushes a frame. Only
-- recurse while strictly deeper. Stack preservation prevents a pop
-- from skipping the calling frame.
private theorem back (shape : Shape e h x) (enabled : Enabled e h x)
    {d : Nat} (pos : 0 < d) (past : Past e h x y) (deep : d < e.depth y)
    (acc : Acc (fun v u => Next e h u v ∧ d < e.depth v) y) :
    ∃ w path, Segment e h d y w path := by
  induction acc with
  | intro y _ ih =>
    obtain ⟨w, step⟩ := enabled y past (by
      intro final done
      rw [shape.endOfRun _ _ past done] at deep
      exact Nat.not_lt_of_ge pos deep)
    have le := Nat.le_of_succ_le_succ (Nat.le_trans deep (shape.pop _ _ past step))
    cases Nat.lt_or_eq_of_le le with
    | inl high =>
      obtain ⟨_, _, rest⟩ := ih w ⟨step, high⟩ (.step past step) high
      exact ⟨_, _, .more step high rest⟩
    | inr same => exact ⟨_, _, .stop step same.symm⟩

theorem guide (steps : Statements e) (stack : Stack.Sound e)
    (enabled : Enabled e h x) : Guide e h x (Below e h) := by
  have shape := shapeAt steps stack enabled
  refine ⟨shape, ?_, ?_⟩
  · intro y past rule moves
    obtain ⟨z, edge⟩ := enabled y past moves.1
    exact ⟨z, edge, moves.2 z edge⟩
  intro y past pos stays helper
  obtain ⟨z, step⟩ := enabled y past stays.1
  cases Nat.lt_or_eq_of_le (stays.2 z step) with
  | inl high =>
    obtain ⟨_, _, rest⟩ := back shape enabled pos (.step past step) high
      (Acc.inv helper ⟨step, high⟩)
    exact ⟨_, _, .more step high rest⟩
  | inr same => exact ⟨_, _, .stop step same.symm⟩

-- Conversely, with a fixed handler every reachable state lies on
-- the same run. A successful suffix bounds every nested excursion,
-- even if the service never supplied an explicit bound.
private theorem bounded (one : Determinate e h) (d : Nat)
    (run : Machine.Run e h (.done (.returned out)) y) :
    Acc (fun v u => Next e h u v ∧ d < e.depth v) y := by
  generalize result :
    (StepResult.done (.returned out) : StepResult σ TerminalOut) = r at run
  induction run with
  | stop done =>
    cases result
    exact Acc.intro _ (fun _ edge => False.elim (one.2 _ _ _ done edge.1))
  | more go _ ih =>
    refine Acc.intro _ ?_
    intro z edge
    cases one.1 _ _ _ edge.1 (.tick go)
    exact ih result
  | leaf call reply _ ih =>
    refine Acc.intro _ ?_
    intro z edge
    cases one.1 _ _ _ edge.1 (.external call reply)
    exact ih result
  | direct => cases result

theorem available (run : Machine.Run i.e (serve i.e i.handler) (.done (.returned out)) x) :
    Available fixed c s k value i x := by
  have short : ∀ z, Past i.e (serve i.e i.handler) x z →
      Below i.e (serve i.e i.handler) z :=
    fun _ reach => bounded one _ (Execution.along one run reach)
  exact ⟨fun _ reach => advances (Execution.along one run reach),
    fun _ _ _ _ _ _ _ _ _ _ _ _ => short _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => short _,
    fun _ _ _ _ => short _⟩

theorem replay {n : Nat}
    (run : Caller.invoke i.e i.handler i.input n = some out) :
    ∃ x, i.e.initial i.input x ∧ Available fixed c s k value i x := by
  unfold Caller.invoke at run
  cases boot : i.e.boot i.input with
  | error => rw [boot] at run; cases run
  | ok x =>
    rw [boot] at run
    exact ⟨x, boot, available (sound run)⟩

end Ordered.Edit
