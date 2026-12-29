-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanSpec
import ReturnSequential
import StackSeq
import StackTagged

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- At a non-returning instruction the installed worker cannot pop
-- the caller. A panic in either captured program uses abort.
def Continuing {σ : Type} (e : Engine σ) :=
  ∀ {s f body bb}, e.active s = some f →
    activeFrameBody e.program f = some body →
    body.basicBlocks[f.blockIdx]? = some bb →
    f.stmtIdx = bb.statements.length → bb.terminator ≠ .return_ →
    Keeps e.depth (fun t => t) (e.depth s) (e.tick s)

private theorem plain {p : Program} (aborts : p.panicStrategy = .abort)
    {s : State} {f : FrameState} {body : Body} {bb : BasicBlock}
    (head : s.frames.head? = some f) (got : activeFrameBody p f = some body)
    (atPc : body.basicBlocks[f.blockIdx]? = some bb)
    (stop : f.stmtIdx = bb.statements.length) (other : bb.terminator ≠ .return_) :
    Plain s.frames.length (evalStepV2 p s) := by
  cases stack : s.frames with
  | nil => rw [stack] at head; cases head
  | cons g rest =>
    rw [stack] at head
    cases Option.some.inj head
    simp only [evalStepV2, stack, got, standardIndex, atPc, stop,
      List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true]
    split
    · exact keepEvalCallV2
    · exact keepEvalCallV2
    · exact keepEvalCallViaV2
    · exact keepEvalVtableCallV2
    · exact keepEvalCallIndirectV2
    · contradiction
    · cases rest with
      | nil => exact keepEvalTerminatorV2 other
      | cons caller tail =>
        dsimp only
        unfold evalUnwindResumeV2
        rw [aborts]
        split <;> exact .fault
    all_goals try rw [aborts]
    all_goals repeat' first
      | exact keepEvalTerminatorV2 other
      | exact attach (keepEvalTerminatorV2 other)
      | contradiction
      | split

private theorem taggedMotion {p : Program} (facts : TbProgramMeta)
    (aborts : p.panicStrategy = .abort)
    {s : StateTb} {f : FrameState} {body : Body} {bb : BasicBlock}
    (head : s.frames.head?.map FrameTb.frame = some f)
    (got : activeFrameBody p f = some body)
    (atPc : body.basicBlocks[f.blockIdx]? = some bb)
    (stop : f.stmtIdx = bb.statements.length) (other : bb.terminator ≠ .return_) :
    Tagged s.frames.length (evalStepTbWith p facts 0 s) := by
  have kept : Saved s.frames.length (evalStepTbWithState p facts 0 s) := by
    cases stack : s.frames with
    | nil => rw [stack] at head; cases head
    | cons g rest =>
      rw [stack] at head
      change some g.frame = some f at head
      cases Option.some.inj head
      simp only [evalStepTbWithState, stack, got, standardIndex, atPc, stop,
        List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true]
      split
      · exact keepEvalCallTb aborts
      · exact keepEvalCallTb aborts
      · exact keepEvalCallTb aborts
      · exact carry keepEvalVtableCallTb
      · exact carry keepEvalCallIndirectTb
      · contradiction
      · exact keepEvalTerminatorTb aborts other
  unfold evalStepTbWith
  generalize evalStepTbWithState p facts 0 s = step at kept ⊢
  cases kept with
  | fault => exact .fault
  | step raised => exact .step raised
  | @done t stop => cases t; exact .done stop

variable {σ : Type} {e : Engine σ} {id pc i : Nat} {x z : σ}

theorem continuing (actual : Plan.Installed id e) : Continuing e := by
  cases actual with
  | ordinary =>
    intro s f body bb
    exact plain (p := { WriteSeq.program with entryDefId := id }) rfl
  | tagged =>
    intro s f body bb
    exact taggedMotion (p := { WriteMir.program with entryDefId := id })
      WriteMir.tbProgramMeta rfl

theorem stays {h : Service σ} {raw : Body} {bb : BasicBlock}
    (law : Continuing e) (lead : Lead e id pc i x z)
    (found : e.program.bodies[id]? = some raw)
    (atPc : raw.basicBlocks[pc]? = some bb) (other : bb.terminator ≠ .return_) :
    Stays e h z := by
  induction lead with
  | more _ _ _ _ ih => exact ih
  | stop here active body pos len =>
    obtain ⟨_, started, source, name, which, index⟩ := here
    cases Option.some.inj (started.symm.trans active)
    have current := body
    simp only [activeFrameBody, source, name, standardIndex] at current
    cases Option.some.inj (found.symm.trans current)
    cases Option.some.inj (atPc.symm.trans pos)
    have kept := law started body (by rw [which]; exact pos)
      (index.trans len.symm) other
    constructor
    · intro out tick
      rw [tick] at kept
      cases kept with | done impossible => exact impossible
    intro y step
    cases step with
    | tick tick =>
      rw [tick] at kept
      cases kept with | step raised => exact raised
    | external call _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, depth⟩ := call
      exact Nat.le_of_eq depth.symm

end Update.Machine.Caller.Stack
