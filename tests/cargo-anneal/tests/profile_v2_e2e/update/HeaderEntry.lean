-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderTagged
import CallPush

namespace Update.Machine.Header
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Caller

-- A successful entry to the header constructor starts with no
-- suspended callback and one tag slot per local. The three argument
-- tags are arbitrary, including any field tags on the page number.
def Fresh (x : StateTb) :=
  ∃ f rest a b c, x.frames = f :: rest ∧ f.pending = none ∧
    f.localTags = tags a b c 0

private inductive Started {α : Type} : StepResult StateTb α → Prop where
  | fault {k} : Started (.fault k)
  | step {y} : Fresh y → Started (.step y)

variable {p : Program} {facts : TbProgramMeta} {b : Body}
    {j : Nat} {args : List Operand} {dst : Place}

private theorem freshTags {s : StateTb} {f : FrameTb} {rest}
    {typed : List (MirTy × Val)} {ts : List TbTagVal} :
    Started (tbContinueStep (enterCalleeTb facts p f rest s 51
      WriteMir.body_51 typed ts dst (some j))) := by
  unfold enterCalleeTb
  repeat' first
    | exact .fault
    | exact .step ⟨_, _, _, _, _, rfl, rfl, rfl⟩
    | dsimp only
    | split

private theorem call {s : StateTb} {f : FrameTb} {rest : List FrameTb}
    (body : Trusted.MirSemantics.getElem? p.bodies 51 = some WriteMir.body_51) :
    Started (evalCallTb facts p b f rest s 51 args dst (some j) .unreachable) := by
  unfold evalCallTb evalCallWithTb
  rw [body]
  dsimp only
  split
  · exact .fault
  split
  · rename_i dstTy src target eq
    cases Option.some.inj eq
    repeat' first
      | exact .fault
      | exact freshTags
      | dsimp only
      | split
  · exact .fault

theorem fresh {s x : StateTb} {id : Nat}
    (site : CallPush.Site (borrows id) s 51 args dst j)
    (tick : (borrows id).tick s = .step x) : Fresh x := by
  let p := (borrows id).program
  obtain ⟨f, body, bb, head, _, got, atPc, stop, op⟩ := site
  change s.frames.head?.map FrameTb.frame = some f at head
  change activeFrameBody p f = some body at got
  change evalStepTbWith p WriteMir.tbProgramMeta 0 s = .step x at tick
  have before : Started (evalStepTbWithState p WriteMir.tbProgramMeta 0 s) := by
    cases stack : s.frames with
    | nil => rw [stack] at head; cases head
    | cons g rest =>
      rw [stack] at head
      change some g.frame = some f at head
      cases Option.some.inj head
      simp only [evalStepTbWithState, stack, got, standardIndex, atPc, stop,
        List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true, op]
      exact call rfl
  unfold evalStepTbWith at tick
  generalize evalStepTbWithState p WriteMir.tbProgramMeta 0 s = raw at before tick
  cases before with
  | fault => cases tick
  | step ok => cases tick; exact ok

end Update.Machine.Header
