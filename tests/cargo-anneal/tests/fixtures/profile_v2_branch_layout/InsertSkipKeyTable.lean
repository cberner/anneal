-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertAdvanceKeyTable
import WriterSwitch

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

-- With debug assertions disabled the switch skips the diagnostic block.
private abbrev test (a : Plan) (d : Data) (flag : LocalSlot) :=
  afterKeyCell a a.keyTarget (slot .unit :: flag ::
    idle 36 (blank :: temp421 (heldViews d 0)))

private theorem prepare
    (next : run post s x 160 5 (test a d (slot (.bool false))) (heldTags d 0)) :
    run post s x 160 2 (stepKeyTable a d) (heldTags d 0) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem branch
    (next : run post s x 167 0 (test a d blank) (heldTags d 0)) :
    run post s x 160 5 (test a d (slot (.bool false))) (heldTags d 0) := by
  refine TbTrace.testFlag rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem resumeCopy
    (next : run post s x 168 0 (test a d blank) (heldTags d 0)) :
    run post s x 167 0 (test a d blank) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem skipKeyTable
    (next : run post s x 168 2 (beforeKeyTable a d) (heldTags d 0)) :
    run post s x 160 2 (stepKeyTable a d) (heldTags d 0) := by
  refine prepare (branch (resumeCopy ?_))
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

end InsertTail
