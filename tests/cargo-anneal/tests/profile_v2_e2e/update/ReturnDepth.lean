-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnTagged
import CallerReplay
import StackSeq
import StackTagged

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out} {f : Handler σ}

private theorem ended (bounds : Stack.Sound e)
    (last : e.tick x = .done (.returned out)) : e.depth x = 1 := by
  have h := bounds x
  rw [last] at h
  exact h

-- A reply is external only at a checked call and continuation.
-- Called explicitly compares the depths on both sides of the service.
private theorem moved (bounds : Stack.Sound e) (move : Next e h x y) :
    e.depth x ≤ e.depth y + 1 := by
  cases move with
  | tick step =>
    have ok := bounds x
    rw [step] at ok
    exact ok
  | external call _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, depth⟩ := call
    rw [depth]
    exact Nat.le_succ _

private theorem track {n} (bounds : Stack.Sound e)
    (got : execute e f n x = some out) : levels e f n x = true := by
  induction n generalizing x with
  | zero => cases got
  | succ n ih =>
    rw [execute.eq_def] at got
    dsimp only at got
    split at got
    · rename_i done
      rw [levels, done, ended bounds done]
      rfl
    · rename_i step
      rw [levels, step]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih got, and_true]
      exact moved (h := serve e f) bounds (.tick step)
    · rename_i stuck
      split at got
      · rename_i next
        split at got
        · rename_i ok
          rw [levels, stuck, next]
          simp only [Bool.and_eq_true, decide_eq_true_eq, ih got, and_true]
          exact moved (h := serve e f) bounds (.external (called ok) ⟨next, stuck⟩)
        · cases got
      · cases got
    · cases got

-- A reachable block needs only a next step at a nonterminal state.
-- No terminating suffix is needed to recover its statement list.
theorem shapeAt (steps : Statements e) (bounds : Stack.Sound e)
    (move : ∀ x, Past e h start x → (∀ o, e.tick x ≠ .done (.returned o)) →
      ∃ y, Next e h x y) : Shape e h start := by
  refine ⟨fun _ _ _ => ended bounds, fun _ _ _ => moved bounds,
    ?_, fun _ _ _ _ _ _ pos lt => statementAt steps pos lt⟩
  intro id pc y p here
  exact haveBlock steps (move y p) here

theorem advances (run : Run e h (.done (.returned out)) x)
    (live : ∀ o, e.tick x ≠ .done (.returned o)) : ∃ y, Next e h x y := by
  cases run with
  | stop terminal => exact False.elim (live _ terminal)
  | more go _ => exact ⟨_, .tick go⟩
  | leaf call reply _ => exact ⟨_, .external call reply⟩

theorem shapeOf (steps : Statements e) (bounds : Stack.Sound e)
    (future : ∀ {x}, Past e h start x → Run e h (.done (.returned out)) x) :
    Shape e h start :=
  shapeAt steps bounds fun _ p => advances (future p)

theorem depthLaw (steps : Statements e) (bounds : Stack.Sound e) : DepthLaw e := by
  intro reply n x out got
  exact ⟨track bounds got, shapeOf steps bounds (fun p => Execution.along one (sound got) p)⟩

end Update.Machine.Caller
