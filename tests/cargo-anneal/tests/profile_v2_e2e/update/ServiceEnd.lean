-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceFilter

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {start x y z : σ}
    {id pc i d : Nat} {b : Direct.Instance} {m : Call.Method} {q : Schedule}
    {db : Direct.Backend τ} {init : Regs} {c : Config} {out : Out}

namespace Restrict

variable {h : Service σ}

-- Different paths may return the same bytes. Pin the actual last
-- state before reading its publication count or slot zero.
def toState (e : Engine σ) (h : Service σ) (z x : σ) := Span e h 0 x z

theorem endpoint (p : Run e h (.done (.returned out)) start) :
    ∃ z, toState e h z start ∧ e.tick z = .done (.returned out) := by
  generalize last : (StepResult.done (TerminalOut.returned out) :
    StepResult σ TerminalOut) = r at p
  induction p with
  | stop tick =>
    cases last
    exact ⟨_, .nil, tick⟩
  | more tick _ ih =>
    obtain ⟨_, suffix, done⟩ := ih last
    exact ⟨_, .cons (.tick tick) (Nat.zero_le _) suffix, done⟩
  | leaf call reply _ ih =>
    obtain ⟨_, suffix, done⟩ := ih last
    exact ⟨_, .cons (.external call reply) (Nat.zero_le _) suffix, done⟩
  | direct => cases last

theorem path (p : Past e h start z) : toState e h z start := by
  induction p with
  | first => exact .nil
  | step _ step ih => exact Span.join ih (.cons step (Nat.zero_le _) .nil)

private theorem remaining (boundary : External e h)
    (last : e.tick z = .done (.returned out)) (p : toState e h z start)
    (seen : Past e (service h (toState e h z)) start x) : toState e h z x := by
  induction seen with
  | first => exact p
  | step _ edge ih =>
    cases edge with
    | external _ reply => exact reply.2
    | tick step =>
      cases ih with
      | nil => rw [step] at last; cases last
      | cons next _ suffix =>
        cases next with
        | tick other =>
          rw [step] at other
          cases other
          exact suffix
        | external call reply =>
          rw [boundary _ _ _ call reply] at step
          cases step

private theorem runTail (last : e.tick z = .done (.returned out))
    (p : toState e h z x) :
    Run e (service h (toState e h z)) (.done (.returned out)) x := by
  induction p with
  | nil => exact .stop last
  | cons edge _ suffix ih =>
    cases edge with
    | tick step => exact .more step (ih last)
    | external call reply => exact .leaf call ⟨reply, suffix⟩ (ih last)

theorem follows (steps : Statements e) (bounds : Stack.Sound e)
    (boundary : External e h) (p : toState e h z start)
    (last : e.tick z = .done (.returned out)) :
    Execution e (service h (toState e h z)) start out := by
  have suffix : ∀ {w}, Past e (service h (toState e h z)) start w →
      Run e (service h (toState e h z)) (.done (.returned out)) w :=
    fun seen => runTail last (remaining boundary last p seen)
  exact ⟨shapeOf steps bounds suffix, suffix⟩

theorem exactEnd {answer} (boundary : External e h)
    (p : toState e h z start) (last : e.tick z = .done (.returned out))
    (seen : Span e (service h (toState e h z)) d start x)
    (done : e.tick x = .done (.returned answer)) : x = z := by
  cases remaining boundary last p (Past.follow .first seen) with
  | nil => rfl
  | cons edge =>
    cases edge with
    | tick step => rw [step] at done; cases done
    | external call reply => rw [boundary _ _ _ call reply] at done; cases done

end Restrict
end Update.Machine.Caller
