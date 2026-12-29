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

-- Keep the replies from which the particular observed output is
-- reachable. No state equality test, choice function or termination
-- assumption on the other replies is needed.
def reaches (e : Engine σ) (h : Service σ) (out : Out) (x : σ) :=
  Run e h (.done (.returned out)) x

private theorem retain (p : Run e h (.done (.returned out)) x) :
    Run e (service h (reaches e h out)) (.done (.returned out)) x := by
  generalize last : (StepResult.done (TerminalOut.returned out) :
    StepResult σ TerminalOut) = r at p
  induction p with
  | stop tick =>
    cases last
    exact .stop tick
  | more tick _ ih => exact .more tick (ih last)
  | leaf call reply tail ih =>
    cases last
    exact .leaf call ⟨reply, tail⟩ (ih rfl)
  | direct => cases last

-- Every ordinary instruction has just one successor. A service
-- reply can be used only at an unsupported external call. Each
-- retained reply supplies a suffix with the same observed output.
private theorem future (boundary : External e h) (ran : reaches e h out start)
    (p : Past e (service h (reaches e h out)) start x) :
    reaches e h out x := by
  induction p with
  | first => exact ran
  | step _ edge ih =>
    cases edge with
    | external _ reply => exact reply.2
    | tick step =>
      cases ih with
      | stop last => rw [step] at last; cases last
      | more other tail =>
        rw [step] at other
        cases other
        exact tail
      | leaf call reply _ =>
        rw [boundary _ _ _ call reply] at step
        cases step

theorem returning (steps : Statements e) (bounds : Stack.Sound e)
    (boundary : External e h) (ran : Run e h (.done (.returned out)) start) :
    Execution e (service h (reaches e h out)) start out := by
  have suffix : ∀ {z}, Past e (service h (reaches e h out)) start z →
      Run e (service h (reaches e h out)) (.done (.returned out)) z :=
    fun p => retain (future boundary ran p)
  exact ⟨shapeOf steps bounds suffix, suffix⟩

theorem lastReturn {answer} (boundary : External e h)
    (ran : Run e h (.done (.returned out)) start)
    (path : Span e (service h (reaches e h out)) d start z)
    (done : e.tick z = .done (.returned answer)) : answer = out := by
  have p : Past e (service h (reaches e h out)) start z := Past.follow .first path
  cases future boundary ran p with
  | stop last => rw [done] at last; cases last; rfl
  | more tick _ => rw [done] at tick; cases tick
  | leaf call reply _ => rw [boundary _ _ _ call reply] at done; cases done

end Restrict
end Update.Machine.Caller
