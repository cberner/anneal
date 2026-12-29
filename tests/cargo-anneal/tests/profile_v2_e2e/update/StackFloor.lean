-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnMotion

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

section
-- A local outcome cannot finish a successful invocation. Its
-- successor retains at least the specified number of frames.
def interrupted : TerminalOut → Prop
  | .returned _ => False
  | _ => True

inductive Keeps {σ α : Type} (depth : σ → Nat) (output : α → TerminalOut)
    (n : Nat) : StepResult σ α → Prop where
  | fault {k} : Keeps depth output n (.fault k)
  | done {t} : interrupted (output t) → Keeps depth output n (.done t)
  | step {s} : n ≤ depth s → Keeps depth output n (.step s)

abbrev Plain := Keeps (fun s : State => s.frames.length) (fun t => t)
abbrev Tagged := Keeps (fun s : StateTb => s.frames.length) (fun t => t)
abbrev Saved := Keeps (fun s : StateTb => s.frames.length)
  (fun t : TerminalOut × StateTb => t.1)

-- Check each possible outcome of a branch, independently of the
-- operands which select it. Keep larger alternatives out of simp.
theorem branch {σ α : Type} {h : σ → Nat} {o : α → TerminalOut} {n : Nat}
    {c : Prop} [Decidable c] {x y : StepResult σ α}
    (yes : Keeps h o n x) (no : Keeps h o n y) :
    Keeps h o n (if c then x else y) := by
  split
  · exact yes
  · exact no

theorem attach {r} {rest : List FrameState} (h : Plain 1 r) :
    Plain (rest.length + 1) (attachCallers rest r) := by
  cases rest with
  | nil => exact h
  | cons f tail =>
    cases h with
    | fault => exact .fault
    | done stop => exact .done stop
    | @step s kept =>
      refine .step ?_
      change (f :: tail).length + 1 ≤ (s.frames ++ f :: tail).length
      rw [List.length_append, Nat.add_comm]
      exact Nat.add_le_add_right kept _

theorem carry {r n} (h : Tagged n r) : Saved n (tbContinueStep r) := by
  cases h with
  | fault => exact .fault
  | done => exact .fault
  | step kept => exact .step kept

end

section
-- Treat terminal aborts and faults separately from normal returns.
-- In particular a fault may later be handled by a service.
def Step {σ α : Type} (depth : σ → Nat) (output : α → TerminalOut)
    (n : Nat) : StepResult σ α → Prop
  | .fault _ => True
  | .step y => n ≤ depth y + 1
  | .done t => match output t with
    | .returned _ => n = 1
    | _ => True

variable {σ α : Type} {depth : σ → Nat} {output : α → TerminalOut}
    {n m : Nat} {r : StepResult σ α}

theorem bounded (enough : m ≤ n + 1) (h : Keeps depth output n r) :
    Step depth output m r := by
  cases h with
  | fault => exact True.intro
  | step more => exact Nat.le_trans enough (Nat.succ_le_succ more)
  | @done t stop =>
    rw [Step]
    cases o : output t with
    | returned => rw [o] at stop; exact False.elim stop
    | _ => exact True.intro

theorem pushed (h : Keeps depth output n r) :
    Step depth output n r :=
  bounded (Nat.le_succ _) h

theorem popped (h : Keeps depth output n r) :
    Step depth output (n + 1) r :=
  bounded (Nat.le_refl _) h

theorem single : Step depth output 1 r := by
  cases r with
  | fault => exact True.intro
  | step => exact Nat.zero_lt_succ _
  | done t =>
    rw [Step]
    cases output t with
    | returned => rfl
    | _ => exact True.intro

def Sound (e : Engine σ) :=
  ∀ x, Step e.depth (fun t => t) (e.depth x) (e.tick x)

end

end Update.Machine.Caller.Stack
