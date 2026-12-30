-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackEnterTb

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- Every loop iteration keeps the frame that owns the cursor,
-- including iterations that test the last item.
variable {progMeta : TbProgramMeta} {p : Program} {body cb : Body}
    {f : FrameTb} {rest : List FrameTb} {st : StateTb} {callee : DefId}
    {dst : Place} {dstTy ty : MirTy} {target exit : BasicBlockId}
    {pending : IteratorFoldTb} {keepGoing : Bool} {args : List Operand}
    {typedArgs typed : List (MirTy × Val)} {vec v cursor : Val}
    {tag : TbTagVal} {i mapper index total : Nat} {name : String}
    {slot : MemPlace}

theorem keepAdvanceWindowsTb :
    Tagged (rest.length + 1) (advanceWindowsTb progMeta p body f rest st
      callee cb dst dstTy target pending keepGoing) := by
  unfold advanceWindowsTb
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepEvalWindowsAllTb {tags : List TbTagVal} :
    Tagged (rest.length + 1) (evalWindowsAllTb progMeta p body f rest st
      callee cb args typedArgs tags dst dstTy target) := by
  unfold evalWindowsAllTb
  -- The receiver and tag list must both describe two operands.
  dsimp only
  generalize tbCoreRecvFacts (lookupBodyTbMeta f.frame.defId body.tbMeta
    progMeta.bodyMeta) args typedArgs = facts
  rcases typedArgs with _ | ⟨⟨recv, ptr⟩, tail⟩ <;> try exact .fault
  cases recv <;> try exact .fault
  rename_i mu _
  cases mu <;> try exact .fault
  cases ptr <;> try exact .fault
  rcases tail with _ | ⟨⟨_, env⟩, tail⟩ <;> try exact .fault
  cases env <;> try exact .fault
  rename_i fields
  cases fields <;> try exact .fault
  cases tail <;> try exact .fault
  rcases tags with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .fault
  cases facts <;> try exact .fault
  dsimp only
  repeat' first
    | exact .fault
    | exact keepAdvanceWindowsTb
    | apply branch
    | dsimp only
    | split

theorem keepAdvancePathTb :
    Tagged (rest.length + 1) (advancePathTb progMeta p body f rest st callee
      cb dst exit vec tag i) := by
  unfold advancePathTb
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepStartPathTb {tags : List TbTagVal} :
    Tagged (rest.length + 1) (startPathTb mapper name progMeta p body f rest
      st callee cb args typed tags dst dstTy exit) := by
  unfold startPathTb
  cases p.panicStrategy <;> try exact .fault
  rcases args with _ | ⟨op, tail⟩ <;> try exact .fault
  cases op <;> try exact .fault
  rename_i place
  rcases place with ⟨_, _ | _⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  rcases typed with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try exact .fault
  rcases tags with _ | ⟨tag, rest⟩ <;> try exact .fault
  cases tag <;> try exact .fault
  rename_i parts
  rcases parts with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .fault
  cases rest <;> try exact .fault
  dsimp only
  repeat' first
    | exact .fault
    | exact keepAdvancePathTb
    | apply branch
    | dsimp only
    | split

theorem keepAdvanceMappedSumTb {tags : TbTagVal} :
    Tagged (rest.length + 1) (advanceMappedSumTb progMeta p body f rest st
      callee cb dst dstTy target ty v tags index total) := by
  unfold advanceMappedSumTb
  -- Match the borrowed slice and callback inputs before splitting
  -- on the two iterator layouts. Neither malformed case can enter
  -- a callback.
  cases ty <;> try exact .fault
  rename_i l fields
  rcases fields with _ | ⟨first, tail⟩ <;> try exact .fault
  cases first <;> try exact .fault
  rename_i kind slice
  cases kind <;> try exact .fault
  cases slice <;> try exact .fault
  rcases tail with _ | ⟨_, tail⟩ <;> try exact .fault
  rcases tail with _ | ⟨_, _ | _⟩ <;> try exact .fault
  all_goals
    rcases cb.locals with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try exact .fault
    repeat' first
      | exact .fault
      | exact keepEnterCalleeTb
      | exact keepFinishCallbackTb
      | apply branch
      | dsimp only
      | split

theorem keepAdvanceBorrowedMapTb {tags : TbTagVal} :
    Tagged (rest.length + 1) (advanceBorrowedMapTb progMeta p body f rest st
      callee cb dst dstTy target ty v tags slot index total) := by
  -- Reduce malformed cursors and tag lists directly. Only the
  -- expected shapes can reach the callback or finish the fold.
  unfold advanceBorrowedMapTb
  cases ty <;> try exact .fault
  rename_i l fields
  rcases fields with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try exact .fault
  cases v <;> try exact .fault
  rename_i parts
  rcases parts with _ | ⟨first, tail⟩ <;> try exact .fault
  cases first <;> try exact .fault
  rcases tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  cases tags <;> try exact .fault
  rename_i members
  rcases members with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try exact .fault
  rcases cb.locals with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

theorem keepStartMappedSumTb {tags : TbTagVal} :
    Tagged (rest.length + 1) (startMappedSumTb progMeta p body f rest st
      callee cb dst dstTy target ty v tags) := by
  unfold startMappedSumTb
  apply branch
  case no => exact keepAdvanceMappedSumTb
  cases ty <;> try exact .fault
  rename_i _ fields
  rcases fields with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .fault
  cases v <;> try exact .fault
  rename_i vals
  rcases vals with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .fault
  cases tags <;> try exact .fault
  rename_i slots
  rcases slots with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try exact .fault
  dsimp only
  split
  · exact .fault
  · exact keepAdvanceBorrowedMapTb

theorem keepAdvancePrefixCountTb :
    Tagged (rest.length + 1) (advancePrefixCountTb progMeta p body f rest st
      callee cb dst dstTy target ty cursor tag i keepGoing) := by
  unfold advancePrefixCountTb
  -- Discard malformed cursors before entering the callback.
  cases ty <;> try exact .fault
  rename_i _ fs
  rcases fs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact .fault
  cases cursor <;> try exact .fault
  rename_i vs
  rcases vs with _ | ⟨a, vs⟩ <;> try exact .fault
  cases a <;> try exact .fault
  rcases vs with _ | ⟨b, vs⟩ <;> try exact .fault
  cases b <;> try exact .fault
  rcases vs with _ | ⟨c, vs⟩ <;> try exact .fault
  cases c <;> try exact .fault
  rename_i ys
  cases ys <;> try exact .fault
  cases vs <;> try exact .fault
  cases tag <;> try exact .fault
  rename_i tags
  rcases tags with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact .fault
  rcases cb.locals with _ | ⟨ret, ts⟩ <;> try exact .fault
  cases ret <;> try exact .fault
  rcases ts with _ | ⟨_, _ | ⟨ref, _⟩⟩ <;> try exact .fault
  cases ref <;> try exact .fault
  rename_i loan _
  cases loan <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepEnterCalleeTb
    | exact keepFinishCallbackTb
    | apply branch
    | dsimp only
    | split

end Update.Machine.Caller.Stack
