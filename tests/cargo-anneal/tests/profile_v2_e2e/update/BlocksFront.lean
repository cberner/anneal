-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksSpec

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

variable {p : Frame.Code} {x y : Sample} {v : Data}

private theorem terminal {pc s inputs rest t}
    (h : Local p x) (atEnd : Front p x.visits rest pc s inputs)
    (done : step p.body pc s = some (t, .done v)) :
    rest = [pc] ∧ x.exit = some pc ∧ x.slot = some v := by
  obtain ⟨xs, rfl, last⟩ := h _ _ _ _ atEnd
  obtain ⟨rfl, exit, b, blk, ret, reg⟩ := last ⟨_, _, done⟩
  refine ⟨rfl, exit, ?_⟩
  rw [step, blk] at done
  dsimp only [bind, Option.bind] at done
  cases ss : statements s b.statements with
  | none => rw [ss] at done; cases done
  | some u =>
    rw [ss, ret] at done
    change (u 0).bind (fun w => some (u, Exit.done w)) = _ at done
    rw [reg _ ss]
    cases get : u 0 with
    | none => rw [get] at done; cases done
    | some _ => rw [get] at done; cases done; rfl

-- Follow the generated program through two possible observations.
-- The current PC must agree before each step. At the last block
-- the return statement itself reads the computed register zero.
private theorem follow (l : Local p x) (r : Local p y)
    {pc s left right acts}
    (run : Frame.Runs p.body v acts pc s)
    (seenLeft : Front p x.visits left pc s (acts.filterMap Frame.Action.reply))
    (seenRight : Front p y.visits right pc s (acts.filterMap Frame.Action.reply)) :
    left = right ∧ x.exit = y.exit ∧ x.slot = some v := by
  induction acts generalizing pc s left right with
  | nil =>
    obtain ⟨t, done⟩ := run
    obtain ⟨endLeft, a, result⟩ := terminal l seenLeft done
    obtain ⟨endRight, b, _⟩ := terminal r seenRight done
    exact ⟨endLeft.trans endRight.symm, a.trans b.symm, result⟩
  | cons a acts ih =>
    obtain ⟨q, step, yes, rest⟩ := run
    obtain ⟨xs, rfl, _⟩ := l _ _ _ _ seenLeft
    obtain ⟨ys, rfl, _⟩ := r _ _ _ _ seenRight
    have eq : (a :: acts).filterMap Frame.Action.reply =
        a.reply.toList ++ acts.filterMap Frame.Action.reply := by
      cases a <;> rfl
    rw [eq] at seenLeft seenRight
    obtain ⟨rfl, result⟩ := ih rest
      (.more seenLeft step yes) (.more seenRight step yes)
    exact ⟨rfl, result⟩

theorem Local.exactPath (l : Local p x) (r : Local p y)
    (run : Frame.Executes p v) :
    x.visits = y.visits ∧ x.exit = y.exit ∧ x.slot = some v := by
  obtain ⟨acts, inputs, ran⟩ := run
  refine follow l r ran ?_ ?_
  · rw [inputs]
    exact .first
  · rw [inputs]
    exact .first

end Update.Descent.Blocks
