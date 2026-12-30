-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnSequential

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {h : Service σ} {start x y z : σ}
    {id pc i d : Nat} {a : Adapter σ τ} {out : Out}

private noncomputable def taggedProgram (p : Program) (facts : TbProgramMeta) :
    Engine StateTb :=
  ⟨p, initStateTbWith p facts, fun s => s.frames.head?.map FrameTb.frame,
    fun s => s.frames.length, evalStepTbWith p facts 0, StateTb.mem, argumentsTb p,
    suspendedTb⟩

private theorem carried {p : Program} {facts : TbProgramMeta}
    {s : StateTb} {f : FrameTb} {rest : List FrameTb} {n}
    (pos : Position (taggedProgram p facts) id pc i n s)
    (frames : s.frames = f :: rest) {v} (motion : Tagged f rest v) :
    AfterStatement (taggedProgram p facts) s id pc i n
      (match tbContinueStep v with
       | .step st => .step st
       | .done (out, _) => .done out
       | .fault k => .fault k) := by
  cases motion with
  | failed => exact .failed
  | @advanced y g data move =>
    refine .advanced ?_ (shifted pos ?_ ?_ move)
    · change y.frames.length = s.frames.length
      rw [frames, data]
      rfl
    · change s.frames.head?.map FrameTb.frame = _
      rw [frames]
      rfl
    · change y.frames.head?.map FrameTb.frame = _
      rw [data]
      rfl

private theorem taggedSteps (p : Program) (facts : TbProgramMeta) :
    Statements (taggedProgram p facts) := by
  constructor
  · intro id pc x here
    obtain ⟨f, active, _, _, label, _⟩ := show Here _ _ _ _ _ from here
    change x.frames.head?.map FrameTb.frame = some f at active
    cases frames : x.frames with
    | nil => rw [frames] at active; cases active
    | cons g rest =>
      rw [frames] at active
      change some g.frame = some f at active
      have eq := Option.some.inj active
      subst f
      cases body : activeFrameBody p g.frame with
      | none =>
        right
        change evalStepTbWith p facts 0 x = _
        simp only [evalStepTbWith, evalStepTbWithState, frames, body]
      | some b =>
        cases block : b.basicBlocks[g.frame.blockIdx]? with
        | none =>
          right
          change evalStepTbWith p facts 0 x = _
          simp only [evalStepTbWith, evalStepTbWithState, frames, body, standardIndex, block]
        | some bb =>
          rw [label] at block
          refine .inl ⟨_, here, g.frame, b, bb, ?_, body, block, rfl⟩
          change x.frames.head?.map FrameTb.frame = _
          rw [frames]
          rfl
  · intro id pc i n x pos lt
    obtain ⟨⟨other, active, _, _, loc, index⟩, f, b, bb, head, body, block, len⟩ :=
      show Position _ _ _ _ _ _ from pos
    have same := Option.some.inj (head.symm.trans active)
    subst other
    change x.frames.head?.map FrameTb.frame = some f at head
    change activeFrameBody p f = some b at body
    cases frames : x.frames with
    | nil => rw [frames] at head; cases head
    | cons g rest =>
      rw [frames] at head
      change some g.frame = some f at head
      have eq := Option.some.inj head
      subst f
      have room : g.frame.stmtIdx < bb.statements.length := by rw [index, len]; exact lt
      change AfterStatement _ _ _ _ _ _ (evalStepTbWith p facts 0 x)
      simp only [evalStepTbWith, evalStepTbWithState, frames, body, standardIndex,
        loc, block, List.getElem?_eq_getElem room]
      exact carried pos frames (taggedMotion _ b g rest x _)

theorem borrowSteps (id : Nat) : Statements (borrows id) :=
  taggedSteps { WriteMir.program with entryDefId := id } WriteMir.tbProgramMeta

end Update.Machine.Caller
