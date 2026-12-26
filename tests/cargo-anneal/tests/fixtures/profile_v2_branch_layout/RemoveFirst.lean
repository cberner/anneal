-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveMoveKeyTable

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev args (a : Plan) (d : Data) (pos : Nat) (xs : Slots) :=
  keyTable a pos (idle 6 (xs ++
    idle 32 (at223 (views d 2))))

abbrev cursorOne (a : Plan) (d : Data) :=
  args a d a.first
    [.dead, .dead, .dead, blank, blank]

private abbrev at82s8 (a : Plan) (d : Data) :=
  args a d a.key
    [blank, slot (word a.value), blank, blank, blank]

private theorem step82s8 (h : Bounds a)
    (next : run post s x 82 8 (at82s8 a d) (savedTags 2)) :
    run post s x 82 4 (shiftedKeyTable a d) (savedTags 2) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.value)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at82s9 (a : Plan) (d : Data) :=
  args a d a.key
    [blank, slot (word a.value), slot (word a.afterKey), blank, blank]

private theorem step82s9 (h : Bounds a)
    (next : run post s x 82 9 (at82s9 a d) (savedTags 2)) :
    run post s x 82 8 (at82s8 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.afterKey)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at83s1 (a : Plan) (d : Data) :=
  args a d a.key
    [slot (word (a.value - a.afterKey)), slot (word a.value),
      slot (word a.afterKey), blank, blank]

private theorem step83s1 (h : Bounds a)
    (next : run post s x 83 1 (at83s1 a d) (savedTags 2)) :
    run post s x 82 9 (at82s9 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.value h.afterKey h.keyGap))
    (pair_ok (less h.value _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less h.value _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at83s3 (a : Plan) (d : Data) :=
  args a d a.key
    [slot (word (a.value - a.afterKey)), .dead, .dead, blank, blank]

private theorem step83s3
    (next : run post s x 83 3 (at83s3 a d) (savedTags 2)) :
    run post s x 83 1 (at83s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at84s1 (a : Plan) (d : Data) :=
  args a d a.first
    [slot (word (a.value - a.afterKey)), .dead, .dead, blank, blank]

private theorem step84s1 (h : Bounds a)
    (next : run post s x 84 1 (at84s1 a d) (savedTags 2)) :
    run post s x 83 3 (at83s3 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.key (less h.value _) h.first))
    (pair_ok h.first) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.first)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem step84s2
    (next : run post s x 84 2 (cursorOne a d) (savedTags 2)) :
    run post s x 84 1 (at84s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem computeFirst (h : Bounds a)
    (next : run post s x 84 2 (cursorOne a d) (savedTags 2)) :
    run post s x 82 4 (shiftedKeyTable a d) (savedTags 2) := by
  refine step82s8 h (step82s9 h (step83s1 h ?_))
  exact step83s3 (step84s1 h (step84s2 next))

end RemoveTail
