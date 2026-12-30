-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteMir
import WriteSeq
import Trusted.Framework.Instances

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- Keep the state type fixed for a whole invocation. In particular a
-- service cannot switch to the other machine between two instructions.
structure Engine (σ : Type) where
  program : Program
  boot : Query → Except FaultKind σ
  active : σ → Option FrameState
  depth : σ → Nat
  tick : σ → StepResult σ TerminalOut
  -- Observe the same allocations that the running instructions use.
  memory : σ → MemoryState
  operands : σ → List Operand → Option (List (MirTy × Val))
  -- The caller suspended under a direct Rust call. A pending
  -- library callback would resume a different continuation.
  suspended : σ → Option FrameState

def suspendedTb (s : StateTb) : Option FrameState :=
  match s.frames with
  | _ :: caller :: _ =>
    match caller.pending with
    | none => some caller.frame
    | some _ => none
  | _ => none

-- Observe the arguments with the same evaluator as the call. Keep
-- its ordering and move checks, including access through the current
-- tags on Tree Borrows. Only the machine step commits effects.
noncomputable def argumentsV2 (p : Program) (s : State)
    (ops : List Operand) : Option (List (MirTy × Val)) := do
  let f ← s.frames.head?
  let b ← activeFrameBody p f
  let .ok (vs, _, _) := evalArgOperandsV2 b.locals f.locals s.mem ops | none
  some vs

noncomputable def argumentsTb (p : Program) (s : StateTb)
    (ops : List Operand) : Option (List (MirTy × Val)) := do
  let f ← s.frames.head?
  let b ← activeFrameBody p f.frame
  let .ok (vs, _, _, _, _) :=
    evalArgOperandsTb b.locals f.frame.locals f.localTags s ops | none
  some vs

noncomputable def sequential (entry : Nat) : Engine State :=
  let p := { WriteSeq.program with entryDefId := entry }
  ⟨p, initStateV2 p, fun s => s.frames.head?,
    fun s => s.frames.length, evalStepV2 p, State.mem, argumentsV2 p,
    fun s => s.frames[1]?⟩

noncomputable def borrows (entry : Nat) : Engine StateTb :=
  let p := { WriteMir.program with entryDefId := entry }
  let facts := WriteMir.tbProgramMeta
  ⟨p, initStateTbWith p facts,
    fun s => s.frames.head?.map FrameTb.frame, fun s => s.frames.length,
    evalStepTbWith p facts 0, StateTb.mem, argumentsTb p,
    suspendedTb⟩

variable {σ : Type}

def Engine.initial (e : Engine σ) (q : Query) (s : σ) :=
  e.boot q = .ok s

def Here (e : Engine σ) (id pc i : Nat) (x : σ) :=
  ∃ f, e.active x = some f ∧ f.sysrootOp? = none ∧ f.defId = id ∧
    f.blockIdx = pc ∧ f.stmtIdx = i

-- Only an explicit service at a call instruction may replace machine
-- steps. The service predicate receives the full states on both sides.
def Called (e : Engine σ) (x y : σ) (id : Nat) :=
  ∃ f b block ops dst pc, e.active x = some f ∧
    f.sysrootOp? = none ∧ activeFrameBody e.program f = some b ∧
    b.basicBlocks[f.blockIdx]? = some block ∧
    f.stmtIdx = block.statements.length ∧
    block.terminator = .call id ops dst (some pc) .unreachable ∧
    (e.program.bodies[id]?).map (fun callee => callee.isExternal) = some true ∧
    Here e f.defId pc 0 y ∧ e.depth y = e.depth x

abbrev Service (σ : Type) := Nat → σ → σ → Prop

inductive Run (e : Engine σ) (service : Service σ) :
    StepResult σ TerminalOut → σ → Prop where
  | stop {last x} : e.tick x = last → Run e service last x
  | more {last x y} : e.tick x = .step y → Run e service last y → Run e service last x
  | leaf {last x y id} : Called e x y id → service id x y →
    Run e service last y → Run e service last x
  | direct {x y id} : Called e x y id → service id x y →
    Run e service (.step y) x

end Update.Machine
