-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnSteps

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out}

-- A successful statement advances just the active frame. Record the
-- control fields independently of local values and memory changes.
structure Shift (f g : FrameState) : Prop where
  source : g.sysrootOp? = f.sysrootOp?
  id : g.defId = f.defId
  block : g.blockIdx = f.blockIdx
  index : g.stmtIdx = f.stmtIdx + 1

inductive Ordinary (f : FrameState) : StepResult State TerminalOut → Prop where
  | failed {k} : Ordinary f (.fault k)
  | advanced {s : State} {g} :
    s.frames = [g] → Shift f g → Ordinary f (.step s)

inductive Tagged (f : FrameTb) (rest : List FrameTb) :
    StepResult StateTb TerminalOut → Prop where
  | failed {k} : Tagged f rest (.fault k)
  | advanced {s : StateTb} {g} :
    s.frames = g :: rest → Shift f.frame g.frame → Tagged f rest (.step s)

-- In both interpreters, destructure the copy operands before splitting
-- on the memory checks. This keeps the proof of the fallback case small.
theorem sequentialMotion (b : Body) (f : FrameState) (mem : MemoryState)
    (cm : CallerMemory) (s : StatementKind) :
    Ordinary f (evalStatementV2 b f mem cm s) := by
  cases s <;> unfold evalStatementV2
  case intrinsicCopyNonoverlapping elem src dst count =>
    dsimp only
    rcases evalArgOperandsV2 b.locals f.locals mem
        [src, dst, count] with _ | ⟨⟨args, _, _⟩⟩ <;> try exact .failed
    rcases args with _ | ⟨⟨t, a⟩, args⟩ <;> try exact .failed
    cases t <;> try exact .failed
    rename_i mu _
    cases mu <;> try exact .failed
    cases a <;> try exact .failed
    rcases args with _ | ⟨⟨t, b⟩, args⟩ <;> try exact .failed
    cases t <;> try exact .failed
    rename_i mu _
    cases mu <;> try exact .failed
    cases b <;> try exact .failed
    rcases args with _ | ⟨⟨t, c⟩, args⟩ <;> try exact .failed
    cases t <;> try exact .failed
    rename_i width sign
    cases width <;> try exact .failed
    cases sign <;> try exact .failed
    cases c <;> try exact .failed
    cases args <;> try exact .failed
    repeat' first
      | exact .failed
      | exact .advanced rfl ⟨rfl, rfl, rfl, rfl⟩
      | dsimp only
      | split
  all_goals
    repeat' first
      | exact .failed
      | exact .advanced rfl ⟨rfl, rfl, rfl, rfl⟩
      | dsimp only
      | split

theorem taggedMotion (t : TbTypeMeta) (b : Body) (f : FrameTb)
    (rest : List FrameTb) (st : StateTb) (s : StatementKind) :
    Tagged f rest (evalStatementTb t b f rest st s) := by
  cases s <;> unfold evalStatementTb
  case intrinsicCopyNonoverlapping elem src dst count =>
    dsimp only
    rcases evalArgOperandsTb b.locals f.frame.locals f.localTags st
        [src, dst, count] with _ | ⟨⟨args, tags, _, _, _⟩⟩ <;> try exact .failed
    rcases args with _ | ⟨⟨t, a⟩, args⟩ <;> try exact .failed
    cases t <;> try exact .failed
    rename_i mu _
    cases mu <;> try exact .failed
    cases a <;> try exact .failed
    rcases args with _ | ⟨⟨t, b⟩, args⟩ <;> try exact .failed
    cases t <;> try exact .failed
    rename_i mu _
    cases mu <;> try exact .failed
    cases b <;> try exact .failed
    rcases args with _ | ⟨⟨t, c⟩, args⟩ <;> try exact .failed
    cases t <;> try exact .failed
    rename_i width sign
    cases width <;> try exact .failed
    cases sign <;> try exact .failed
    cases c <;> try exact .failed
    cases args <;> try exact .failed
    rcases tags with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact .failed
    repeat' first
      | exact .failed
      | exact .advanced rfl ⟨rfl, rfl, rfl, rfl⟩
      | dsimp only
      | split
  all_goals
    repeat' first
      | exact .failed
      | exact .advanced rfl ⟨rfl, rfl, rfl, rfl⟩
      | dsimp only
      | split

end Update.Machine.Caller
