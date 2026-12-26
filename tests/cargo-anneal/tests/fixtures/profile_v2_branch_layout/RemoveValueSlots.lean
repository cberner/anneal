-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveMoveValueTable
import RemoveFirst

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev args (a : Plan) (d : Data) (xs : Slots) :=
  valueBase a a.first (xs ++
    idle 9 (blank :: blank :: at249 (views d 2)))

private abbrev at93s6 (a : Plan) (d : Data) :=
  args a d
    [blank, blank, blank, blank, .dead, blank, blank, .dead, .dead,
      .dead, .dead, blank, blank, blank, .dead]

private theorem step93s6
    (next : run post s x 93 6 (at93s6 a d) (savedTags 2)) :
    run post s x 93 2 (cursorOne a d) (savedTags 2) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev at93s9 (a : Plan) (d : Data) :=
  args a d
    [blank, blank, blank, slot (word a.kw), slot (word a.n), blank,
      blank, .dead, .dead, .dead, .dead, blank, blank, blank, .dead]

private theorem step93s9 (h : Bounds a)
    (next : run post s x 93 9 (at93s9 a d) (savedTags 2)) :
    run post s x 93 6 (at93s6 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.kw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.n)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at94s1 (a : Plan) (d : Data) :=
  args a d
    [blank, blank, slot (word (a.kw * a.n)), slot (word a.kw),
      slot (word a.n), blank, blank, .dead, .dead, .dead, .dead,
      blank, blank, blank, .dead]

private theorem step94s1 (h : Bounds a)
    (next : run post s x 94 1 (at94s1 a d) (savedTags 2)) :
    run post s x 93 9 (at93s9 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (Bounds.kw a) h.n (factor h.table)))
    (pair_ok (factor h.table)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (factor h.table))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at94s3 (a : Plan) (d : Data) :=
  args a d
    [blank, blank, slot (word (a.kw * a.n)), .dead, .dead, blank, blank,
      .dead, .dead, .dead, .dead, blank, blank, blank, .dead]

private theorem step94s3
    (next : run post s x 94 3 (at94s3 a d) (savedTags 2)) :
    run post s x 94 1 (at94s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at95s1 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), slot (word (a.kw * a.n)), .dead, .dead,
      blank, blank, .dead, .dead, .dead, .dead, blank, blank, blank,
      .dead]

private theorem step95s1 (h : Bounds a)
    (next : run post s x 95 1 (at95s1 a d) (savedTags 2)) :
    run post s x 94 3 (at94s3 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide : 4 < 2 ^ 64) (factor h.table) h.table))
    (pair_ok h.table) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.table)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at95s4 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), .dead, .dead, .dead, blank, blank,
      blank, blank, .dead, .dead, blank, blank, blank, .dead]

private theorem step95s4
    (next : run post s x 95 4 (at95s4 a d) (savedTags 2)) :
    run post s x 95 1 (at95s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at95s8 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), .dead, .dead, .dead, blank, blank,
      blank, slot (word a.vw), blank, slot (word a.i), blank, blank,
      blank, .dead]

private theorem step95s8 (h : Bounds a)
    (next : run post s x 95 8 (at95s8 a d) (savedTags 2)) :
    run post s x 95 4 (at95s4 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.vw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.i)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at96s1 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), .dead, .dead, .dead, blank, blank,
      blank, slot (word a.vw), slot (word a.next), slot (word a.i),
      blank, blank, blank, .dead]

private theorem step96s1 (h : Bounds a)
    (next : run post s x 96 1 (at96s1 a d) (savedTags 2)) :
    run post s x 95 8 (at95s8 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.i (by decide : 1 < 2 ^ 64) h.next))
    (pair_ok h.next) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.next)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at96s2 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), .dead, .dead, .dead, blank, blank,
      blank, slot (word a.vw), slot (word a.next), .dead, blank,
      blank, blank, .dead]

private theorem step96s2
    (next : run post s x 96 2 (at96s2 a d) (savedTags 2)) :
    run post s x 96 1 (at96s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at97s1 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), .dead, .dead, .dead, blank, blank,
      slot (word (a.vw * a.next)), slot (word a.vw),
      slot (word a.next), .dead, blank, blank, blank, .dead]

private theorem step97s1 (h : Bounds a)
    (next : run post s x 97 1 (at97s1 a d) (savedTags 2)) :
    run post s x 96 2 (at96s2 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (Bounds.vw a) h.next (factor h.afterValue)))
    (pair_ok (factor h.afterValue)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (factor h.afterValue))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at97s3 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word a.table), .dead, .dead, .dead, blank, blank,
      slot (word (a.vw * a.next)), .dead, .dead, .dead, blank, blank,
      blank, .dead]

private theorem step97s3
    (next : run post s x 97 3 (at97s3 a d) (savedTags 2)) :
    run post s x 97 1 (at97s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at98s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.afterValue), slot (word a.table), .dead, .dead, .dead,
      blank, blank, slot (word (a.vw * a.next)), .dead, .dead, .dead,
      blank, blank, blank, .dead]

private theorem step98s1 (h : Bounds a)
    (next : run post s x 98 1 (at98s1 a d) (savedTags 2)) :
    run post s x 97 3 (at97s3 a d) (savedTags 2) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.table (factor h.afterValue) h.afterValue))
    (pair_ok h.afterValue) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.afterValue)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at98s3 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.afterValue), .dead, .dead, .dead, .dead, blank, blank,
      .dead, .dead, .dead, .dead, blank, blank, blank, .dead]

private theorem step98s3
    (next : run post s x 98 3 (at98s3 a d) (savedTags 2)) :
    run post s x 98 1 (at98s1 a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem step98s5 (h : Bounds a)
    (next : run post s x 98 5 (beforeValueTable a d) (savedTags 2)) :
    run post s x 98 3 (at98s3 a d) (savedTags 2) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem computeValueSlots (h : Bounds a)
    (next : run post s x 98 5 (beforeValueTable a d) (savedTags 2)) :
    run post s x 93 2 (cursorOne a d) (savedTags 2) := by
  refine step93s6 (step93s9 h (step94s1 h ?_))
  refine step94s3 (step95s1 h (step95s4 ?_))
  refine step95s8 h (step96s1 h (step96s2 ?_))
  refine step97s1 h (step97s3 (step98s1 h ?_))
  exact step98s3 (step98s5 h next)

end RemoveTail
