-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveMoveKeys

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev args (a : Plan) (d : Data) (pos : Nat) (xs : Slots) :=
  keyData a pos (idle 6 (xs ++
    idle 32 (idle 8 (views d 4))))

abbrev cursorThree (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, slot (word a.precedingData),
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, blank, .dead,
      blank, blank, blank, .dead, .dead, .dead, blank, blank]

private abbrev at115s8 (a : Plan) (d : Data) :=
  args a d a.second
    [blank, slot (word a.row.value.start), blank, blank, blank, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, .dead, blank, .dead,
      blank, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step115s8 (h : Bounds a)
    (next : run post s x 115 8 (at115s8 a d) (savedTags 4)) :
    run post s x 115 4 (shiftedKeys a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.vStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at115s9 (a : Plan) (d : Data) :=
  args a d a.second
    [blank, slot (word a.row.value.start), slot (word a.row.key.stop),
      blank, blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .dead, blank, .dead, blank, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step115s9 (h : Bounds a)
    (next : run post s x 115 9 (at115s9 a d) (savedTags 4)) :
    run post s x 115 8 (at115s8 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStop)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at116s1 (a : Plan) (d : Data) :=
  args a d a.second
    [slot (word (a.row.value.start - a.row.key.stop)),
      slot (word a.row.value.start), slot (word a.row.key.stop),
      blank, blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .dead, blank, .dead, blank, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step116s1 (h : Bounds a)
    (next : run post s x 116 1 (at116s1 a d) (savedTags 4)) :
    run post s x 115 9 (at115s9 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.vStart h.kStop h.nextField))
    (pair_ok (less h.vStart _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less h.vStart _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at116s3 (a : Plan) (d : Data) :=
  args a d a.second
    [slot (word (a.row.value.start - a.row.key.stop)), .dead, .dead,
      blank, blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .dead, blank, .dead, blank, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step116s3
    (next : run post s x 116 3 (at116s3 a d) (savedTags 4)) :
    run post s x 116 1 (at116s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at117s1 (a : Plan) (d : Data) :=
  args a d a.third
    [slot (word (a.row.value.start - a.row.key.stop)), .dead, .dead,
      blank, blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
      .dead, blank, .dead, blank, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step117s1 (h : Bounds a)
    (next : run post s x 117 1 (at117s1 a d) (savedTags 4)) :
    run post s x 116 3 (at116s3 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.second (less h.vStart _) h.third))
    (pair_ok h.third) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.third)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at117s4 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank, .dead, .dead,
      .dead, .dead, .dead, .dead, blank, .dead, blank, blank, blank,
      .dead, .dead, .dead, blank, blank]

private theorem step117s4
    (next : run post s x 117 4 (at117s4 a d) (savedTags 4)) :
    run post s x 117 1 (at117s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at117s8 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank, blank, .dead, .dead,
      .dead, blank, .dead, blank, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step117s8 (h : Bounds a)
    (next : run post s x 117 8 (at117s8 a d) (savedTags 4)) :
    run post s x 117 4 (at117s4 a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.vStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at117s12 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank, blank, blank,
      slot (word a.kw), blank, blank, .dead, blank, blank, blank,
      .dead, .dead, .dead, blank, blank]

private theorem step117s12
    (next : run post s x 117 12 (at117s12 a d) (savedTags 4)) :
    run post s x 117 8 (at117s8 a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.kw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at117s13 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank, blank, blank,
      slot (word a.kw), slot (word a.vw), blank, .dead, blank, blank,
      blank, .dead, .dead, .dead, blank, blank]

private theorem step117s13
    (next : run post s x 117 13 (at117s13 a d) (savedTags 4)) :
    run post s x 117 12 (at117s12 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.vw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at118s1 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank, blank,
      slot (word (a.kw + a.vw)), slot (word a.kw), slot (word a.vw),
      blank, .dead, blank, blank, blank, .dead, .dead, .dead, blank,
      blank]

private theorem step118s1
    (next : run post s x 118 1 (at118s1 a d) (savedTags 4)) :
    run post s x 117 13 (at117s13 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (Bounds.kw a) (Bounds.vw a) (Bounds.sum a)))
    (pair_ok (Bounds.sum a)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (Bounds.sum a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at118s3 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank, blank,
      slot (word (a.kw + a.vw)), .dead, .dead, blank, .dead, blank,
      blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step118s3
    (next : run post s x 118 3 (at118s3 a d) (savedTags 4)) :
    run post s x 118 1 (at118s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at118s5 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank, blank,
      slot (word (a.kw + a.vw)), .dead, .dead, blank,
      slot (word a.n), blank, blank, blank, .dead, .dead, .dead,
      blank, blank]

private theorem step118s5 (h : Bounds a)
    (next : run post s x 118 5 (at118s5 a d) (savedTags 4)) :
    run post s x 118 3 (at118s3 a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.n)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at119s1 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank,
      slot (word ((a.kw + a.vw) * a.n)), slot (word (a.kw + a.vw)),
      .dead, .dead, blank, slot (word a.n), blank, blank, blank,
      .dead, .dead, .dead, blank, blank]

private theorem step119s1 (h : Bounds a)
    (next : run post s x 119 1 (at119s1 a d) (savedTags 4)) :
    run post s x 118 5 (at118s5 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (Bounds.sum a) h.n (factor h.base)))
    (pair_ok (factor h.base)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (factor h.base))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at119s3 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), blank,
      slot (word ((a.kw + a.vw) * a.n)), .dead, .dead, .dead, blank,
      .dead, blank, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step119s3
    (next : run post s x 119 3 (at119s3 a d) (savedTags 4)) :
    run post s x 119 1 (at119s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at120s1 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), slot (word a.base),
      slot (word ((a.kw + a.vw) * a.n)), .dead, .dead, .dead, blank,
      .dead, blank, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem step120s1 (h : Bounds a)
    (next : run post s x 120 1 (at120s1 a d) (savedTags 4)) :
    run post s x 119 3 (at119s3 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide : 4 < 2 ^ 64) (factor h.base) h.base))
    (pair_ok h.base) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.base)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at120s2 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank, blank,
      slot (word a.row.value.start), slot (word a.base), .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step120s2
    (next : run post s x 120 2 (at120s2 a d) (savedTags 4)) :
    run post s x 120 1 (at120s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at121s1 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word (a.row.value.start - a.base)),
      slot (word a.row.value.start), slot (word a.base), .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step121s1 (h : Bounds a)
    (next : run post s x 121 1 (at121s1 a d) (savedTags 4)) :
    run post s x 120 2 (at120s2 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.vStart h.base h.beforeValue))
    (pair_ok (less h.vStart _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less h.vStart _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at121s3 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word (a.row.value.start - a.base)), .dead, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank, .dead,
      .dead, .dead, blank, blank]

private theorem step121s3
    (next : run post s x 121 3 (at121s3 a d) (savedTags 4)) :
    run post s x 121 1 (at121s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at121s7 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word (a.row.value.start - a.base)), .dead, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank, blank,
      slot (word a.row.key.stop), blank, blank, blank]

private theorem step121s7 (h : Bounds a)
    (next : run post s x 121 7 (at121s7 a d) (savedTags 4)) :
    run post s x 121 3 (at121s3 a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStop)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at121s8 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word (a.row.value.start - a.base)), .dead, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank, blank,
      slot (word a.row.key.stop), slot (word a.row.key.start), blank,
      blank]

private theorem step121s8 (h : Bounds a)
    (next : run post s x 121 8 (at121s8 a d) (savedTags 4)) :
    run post s x 121 7 (at121s7 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at122s1 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word (a.row.value.start - a.base)), .dead, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank,
      slot (word a.row.key.len), slot (word a.row.key.stop),
      slot (word a.row.key.start), blank, blank]

private theorem step122s1 (h : Bounds a)
    (next : run post s x 122 1 (at122s1 a d) (savedTags 4)) :
    run post s x 121 8 (at121s8 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.kStop h.kStart h.keyOrder))
    (pair_ok (less h.kStop _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less h.kStop _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at122s3 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word (a.row.value.start - a.base)), .dead, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank,
      slot (word a.row.key.len), .dead, .dead, blank, blank]

private theorem step122s3
    (next : run post s x 122 3 (at122s3 a d) (savedTags 4)) :
    run post s x 122 1 (at122s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at123s1 (a : Plan) (d : Data) :=
  args a d a.third
    [.dead, .dead, .dead, blank, blank, slot (word a.precedingData),
      slot (word (a.row.value.start - a.base)), .dead, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank,
      slot (word a.row.key.len), .dead, .dead, blank, blank]

private theorem step123s1 (h : Bounds a)
    (next : run post s x 123 1 (at123s1 a d) (savedTags 4)) :
    run post s x 122 3 (at122s3 a d) (savedTags 4) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub (less h.vStart _) (less h.kStop _) h.keys))
    (pair_ok (less (less h.vStart _) _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less (less h.vStart _) _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem step123s3
    (next : run post s x 123 3 (cursorThree a d) (savedTags 4)) :
    run post s x 123 1 (at123s1 a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem computeThird (h : Bounds a)
    (next : run post s x 123 3 (cursorThree a d) (savedTags 4)) :
    run post s x 115 4 (shiftedKeys a d) (savedTags 4) := by
  refine step115s8 h (step115s9 h (step116s1 h ?_))
  refine step116s3 (step117s1 h (step117s4 ?_))
  refine step117s8 h (step117s12 (step117s13 ?_))
  refine step118s1 (step118s3 (step118s5 h ?_))
  refine step119s1 h (step119s3 (step120s1 h ?_))
  refine step120s2 (step121s1 h (step121s3 ?_))
  refine step121s7 h (step121s8 h (step122s1 h ?_))
  exact step122s3 (step123s1 h (step123s3 next))

end RemoveTail
