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

private abbrev args (a : Plan) (d : Data) (xs : Slots) :=
  head a (idle 12 (xs ++
    temp180 (at223 (views d 1))))

private abbrev at72s10 (a : Plan) (d : Data) :=
  args a d
    [blank, blank, slot (word a.kw), .dead, blank, blank, .dead, .dead,
      .dead, .dead, .dead, blank, blank, blank, .dead, .dead, .dead,
      .dead, .dead, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step72s10
    (next : run post s x 72 10 (at72s10 a d) (savedTags 1)) :
    run post s x 72 6 (counted a d) savedRef := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.kw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev at72s12 (a : Plan) (d : Data) :=
  args a d
    [blank, blank, slot (word a.kw), slot (word a.i), blank, blank,
      .dead, .dead, .dead, .dead, .dead, blank, blank, blank, .dead,
      .dead, .dead, .dead, .dead, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step72s12 (h : Bounds a)
    (next : run post s x 72 12 (at72s12 a d) (savedTags 1)) :
    run post s x 72 10 (at72s10 a d) (savedTags 1) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.i)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at73s1 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word (a.kw * a.i)), slot (word a.kw), slot (word a.i),
      blank, blank, .dead, .dead, .dead, .dead, .dead, blank, blank,
      blank, .dead, .dead, .dead, .dead, .dead, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step73s1 (h : Bounds a)
    (next : run post s x 73 1 (at73s1 a d) (savedTags 1)) :
    run post s x 72 12 (at72s12 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (Bounds.kw a) h.i (factor h.key)))
    (pair_ok (factor h.key)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (factor h.key))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at73s3 (a : Plan) (d : Data) :=
  args a d
    [blank, slot (word (a.kw * a.i)), .dead, .dead, blank, blank, .dead,
      .dead, .dead, .dead, .dead, blank, blank, blank, .dead, .dead,
      .dead, .dead, .dead, blank, blank, .dead, .dead, .dead, blank,
      blank]

private theorem step73s3
    (next : run post s x 73 3 (at73s3 a d) (savedTags 1)) :
    run post s x 73 1 (at73s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at74s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), slot (word (a.kw * a.i)), .dead, .dead, blank,
      blank, .dead, .dead, .dead, .dead, .dead, blank, blank, blank,
      .dead, .dead, .dead, .dead, .dead, blank, blank, .dead, .dead,
      .dead, blank, blank]

private theorem step74s1 (h : Bounds a)
    (next : run post s x 74 1 (at74s1 a d) (savedTags 1)) :
    run post s x 73 3 (at73s3 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide : 4 < 2 ^ 64) (factor h.key) h.key))
    (pair_ok h.key) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.key)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at74s4 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank, blank,
      .dead, .dead, .dead, blank, blank, blank, .dead, .dead, .dead,
      .dead, .dead, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step74s4
    (next : run post s x 74 4 (at74s4 a d) (savedTags 1)) :
    run post s x 74 1 (at74s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at74s8 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.kw), blank, blank, blank, blank, blank, .dead,
      .dead, .dead, .dead, .dead, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step74s8
    (next : run post s x 74 8 (at74s8 a d) (savedTags 1)) :
    run post s x 74 4 (at74s4 a d) (savedTags 1) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.kw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at74s9 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.kw), blank, slot (word a.i), blank, blank, blank,
      .dead, .dead, .dead, .dead, .dead, blank, blank, .dead, .dead,
      .dead, blank, blank]

private theorem step74s9 (h : Bounds a)
    (next : run post s x 74 9 (at74s9 a d) (savedTags 1)) :
    run post s x 74 8 (at74s8 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.i)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at75s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.kw), slot (word a.next), slot (word a.i), blank,
      blank, blank, .dead, .dead, .dead, .dead, .dead, blank, blank,
      .dead, .dead, .dead, blank, blank]

private theorem step75s1 (h : Bounds a)
    (next : run post s x 75 1 (at75s1 a d) (savedTags 1)) :
    run post s x 74 9 (at74s9 a d) (savedTags 1) := by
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

private abbrev at75s2 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.kw), slot (word a.next), .dead, blank, blank,
      blank, .dead, .dead, .dead, .dead, .dead, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step75s2
    (next : run post s x 75 2 (at75s2 a d) (savedTags 1)) :
    run post s x 75 1 (at75s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at76s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank,
      slot (word (a.kw * a.next)), slot (word a.kw),
      slot (word a.next), .dead, blank, blank, blank, .dead, .dead,
      .dead, .dead, .dead, blank, blank, .dead, .dead, .dead, blank,
      blank]

private theorem step76s1 (h : Bounds a)
    (next : run post s x 76 1 (at76s1 a d) (savedTags 1)) :
    run post s x 75 2 (at75s2 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (Bounds.kw a) h.next (factor h.afterKey)))
    (pair_ok (factor h.afterKey)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (factor h.afterKey))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at76s3 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank, blank,
      slot (word (a.kw * a.next)), .dead, .dead, .dead, blank, blank,
      blank, .dead, .dead, .dead, .dead, .dead, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step76s3
    (next : run post s x 76 3 (at76s3 a d) (savedTags 1)) :
    run post s x 76 1 (at76s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at77s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), slot (word (a.kw * a.next)), .dead,
      .dead, .dead, blank, blank, blank, .dead, .dead, .dead, .dead,
      .dead, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step77s1 (h : Bounds a)
    (next : run post s x 77 1 (at77s1 a d) (savedTags 1)) :
    run post s x 76 3 (at76s3 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide : 4 < 2 ^ 64) (factor h.afterKey) h.afterKey))
    (pair_ok h.afterKey) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.afterKey)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at77s4 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, blank, .dead, .dead, .dead, blank, blank,
      .dead, .dead, .dead, blank, blank]

private theorem step77s4
    (next : run post s x 77 4 (at77s4 a d) (savedTags 1)) :
    run post s x 77 1 (at77s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at77s8 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, blank, blank, slot (word a.kw), blank,
      blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step77s8
    (next : run post s x 77 8 (at77s8 a d) (savedTags 1)) :
    run post s x 77 4 (at77s4 a d) (savedTags 1) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.kw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at77s9 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, blank, blank, slot (word a.kw),
      slot (word a.n), blank, blank, .dead, .dead, .dead, blank,
      blank]

private theorem step77s9 (h : Bounds a)
    (next : run post s x 77 9 (at77s9 a d) (savedTags 1)) :
    run post s x 77 8 (at77s8 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.n)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at78s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, blank, slot (word (a.kw * a.n)),
      slot (word a.kw), slot (word a.n), blank, blank, .dead, .dead,
      .dead, blank, blank]

private theorem step78s1 (h : Bounds a)
    (next : run post s x 78 1 (at78s1 a d) (savedTags 1)) :
    run post s x 77 9 (at77s9 a d) (savedTags 1) := by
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

private abbrev at78s3 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, blank, slot (word (a.kw * a.n)), .dead,
      .dead, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step78s3
    (next : run post s x 78 3 (at78s3 a d) (savedTags 1)) :
    run post s x 78 1 (at78s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at79s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, slot (word a.table),
      slot (word (a.kw * a.n)), .dead, .dead, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step79s1 (h : Bounds a)
    (next : run post s x 79 1 (at79s1 a d) (savedTags 1)) :
    run post s x 78 3 (at78s3 a d) (savedTags 1) := by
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

private abbrev at79s4 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, slot (word a.table), .dead, .dead, .dead,
      blank, blank, blank, blank, .dead, blank, blank]

private theorem step79s4
    (next : run post s x 79 4 (at79s4 a d) (savedTags 1)) :
    run post s x 79 1 (at79s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at79s7 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, slot (word a.table), .dead, .dead, .dead,
      blank, blank, blank, slot (word a.vw), slot (word a.i), blank,
      blank]

private theorem step79s7 (h : Bounds a)
    (next : run post s x 79 7 (at79s7 a d) (savedTags 1)) :
    run post s x 79 4 (at79s4 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.vw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.i)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at80s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, slot (word a.table), .dead, .dead, .dead,
      blank, blank, slot (word (a.vw * a.i)), slot (word a.vw),
      slot (word a.i), blank, blank]

private theorem step80s1 (h : Bounds a)
    (next : run post s x 80 1 (at80s1 a d) (savedTags 1)) :
    run post s x 79 7 (at79s7 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (Bounds.vw a) h.i (factor h.value)))
    (pair_ok (factor h.value)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (factor h.value))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at80s3 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, blank, slot (word a.table), .dead, .dead, .dead,
      blank, blank, slot (word (a.vw * a.i)), .dead, .dead, blank,
      blank]

private theorem step80s3
    (next : run post s x 80 3 (at80s3 a d) (savedTags 1)) :
    run post s x 80 1 (at80s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at81s1 (a : Plan) (d : Data) :=
  args a d
    [slot (word a.key), .dead, .dead, .dead, blank, blank,
      slot (word a.afterKey), .dead, .dead, .dead, .dead, blank,
      blank, blank, slot (word a.value), slot (word a.table), .dead,
      .dead, .dead, blank, blank, slot (word (a.vw * a.i)), .dead,
      .dead, blank, blank]

private theorem step81s1 (h : Bounds a)
    (next : run post s x 81 1 (at81s1 a d) (savedTags 1)) :
    run post s x 80 3 (at80s3 a d) (savedTags 1) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.table (factor h.value) h.value))
    (pair_ok h.value) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.value)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem step81s3
    (next : run post s x 81 3 (beforeKeyTable a d) (savedTags 1)) :
    run post s x 81 1 (at81s1 a d) (savedTags 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem computeKeySlots (h : Bounds a)
    (next : run post s x 81 3 (beforeKeyTable a d) (savedTags 1)) :
    run post s x 72 6 (counted a d) savedRef := by
  refine step72s10 (step72s12 h (step73s1 h ?_))
  refine step73s3 (step74s1 h (step74s4 ?_))
  refine step74s8 (step74s9 h (step75s1 h ?_))
  refine step75s2 (step76s1 h (step76s3 ?_))
  refine step77s1 h (step77s4 (step77s8 ?_))
  refine step77s9 h (step78s1 h (step78s3 ?_))
  refine step79s1 h (step79s4 (step79s7 h ?_))
  refine step80s1 h (step80s3 (step81s1 h ?_))
  exact step81s3 next

end RemoveTail
