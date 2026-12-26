-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveMoveValueTable

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev args (a : Plan) (d : Data) (pos : Nat) (xs : Slots) :=
  valueTable a pos (idle 6 (xs ++
    idle 32 (at293 (views d 3))))

abbrev cursorTwo (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, slot (word a.preceding), .dead,
      .dead, .dead, .dead, .dead, .dead, blank, .dead, blank, blank,
      blank]

private abbrev at99s8 (a : Plan) (d : Data) :=
  args a d a.first
    [blank, slot (word a.row.key.start), blank, blank, blank, .dead,
      .dead, .dead, .dead, .dead, .dead, .dead, blank, .dead, blank,
      blank, blank]

private theorem step99s8 (h : Bounds a)
    (next : run post s x 99 8 (at99s8 a d) (savedTags 3)) :
    run post s x 99 4 (shiftedValueTable a d) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at99s9 (a : Plan) (d : Data) :=
  args a d a.first
    [blank, slot (word a.row.key.start), slot (word a.afterValue), blank,
      blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead, blank,
      .dead, blank, blank, blank]

private theorem step99s9 (h : Bounds a)
    (next : run post s x 99 9 (at99s9 a d) (savedTags 3)) :
    run post s x 99 8 (at99s8 a d) (savedTags 3) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.afterValue)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at100s1 (a : Plan) (d : Data) :=
  args a d a.first
    [slot (word (a.row.key.start - a.afterValue)),
      slot (word a.row.key.start), slot (word a.afterValue), blank,
      blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead, blank,
      .dead, blank, blank, blank]

private theorem step100s1 (h : Bounds a)
    (next : run post s x 100 1 (at100s1 a d) (savedTags 3)) :
    run post s x 99 9 (at99s9 a d) (savedTags 3) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.kStart h.afterValue h.valueGap))
    (pair_ok (less h.kStart _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less h.kStart _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at100s3 (a : Plan) (d : Data) :=
  args a d a.first
    [slot (word (a.row.key.start - a.afterValue)), .dead, .dead, blank,
      blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead, blank,
      .dead, blank, blank, blank]

private theorem step100s3
    (next : run post s x 100 3 (at100s3 a d) (savedTags 3)) :
    run post s x 100 1 (at100s1 a d) (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at101s1 (a : Plan) (d : Data) :=
  args a d a.second
    [slot (word (a.row.key.start - a.afterValue)), .dead, .dead, blank,
      blank, .dead, .dead, .dead, .dead, .dead, .dead, .dead, blank,
      .dead, blank, blank, blank]

private theorem step101s1 (h : Bounds a)
    (next : run post s x 101 1 (at101s1 a d) (savedTags 3)) :
    run post s x 100 3 (at100s3 a d) (savedTags 3) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.first (less h.kStart _) h.second))
    (pair_ok h.second) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.second)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at101s4 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank, blank, .dead, .dead,
      .dead, .dead, .dead, blank, .dead, blank, blank, blank]

private theorem step101s4
    (next : run post s x 101 4 (at101s4 a d) (savedTags 3)) :
    run post s x 101 1 (at101s1 a d) (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at101s8 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank, blank, blank, .dead, .dead,
      blank, .dead, blank, blank, blank]

private theorem step101s8 (h : Bounds a)
    (next : run post s x 101 8 (at101s8 a d) (savedTags 3)) :
    run post s x 101 4 (at101s4 a d) (savedTags 3) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at101s12 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank, blank, blank,
      slot (word a.kw), slot (word a.vw), blank, .dead, blank, blank,
      blank]

private theorem step101s12
    (next : run post s x 101 12 (at101s12 a d) (savedTags 3)) :
    run post s x 101 8 (at101s8 a d) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.kw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok (Bounds.vw a))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at102s1 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank, blank,
      slot (word (a.kw + a.vw)), slot (word a.kw), slot (word a.vw),
      blank, .dead, blank, blank, blank]

private theorem step102s1
    (next : run post s x 102 1 (at102s1 a d) (savedTags 3)) :
    run post s x 101 12 (at101s12 a d) (savedTags 3) := by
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

private abbrev at102s3 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank, blank,
      slot (word (a.kw + a.vw)), .dead, .dead, blank, .dead, blank,
      blank, blank]

private theorem step102s3
    (next : run post s x 102 3 (at102s3 a d) (savedTags 3)) :
    run post s x 102 1 (at102s1 a d) (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at102s5 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank, blank,
      slot (word (a.kw + a.vw)), .dead, .dead, blank,
      slot (word a.n), blank, blank, blank]

private theorem step102s5 (h : Bounds a)
    (next : run post s x 102 5 (at102s5 a d) (savedTags 3)) :
    run post s x 102 3 (at102s3 a d) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.n)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at103s1 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank,
      slot (word ((a.kw + a.vw) * a.n)), slot (word (a.kw + a.vw)),
      .dead, .dead, blank, slot (word a.n), blank, blank, blank]

private theorem step103s1 (h : Bounds a)
    (next : run post s x 103 1 (at103s1 a d) (savedTags 3)) :
    run post s x 102 5 (at102s5 a d) (savedTags 3) := by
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

private abbrev at103s3 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), blank,
      slot (word ((a.kw + a.vw) * a.n)), .dead, .dead, .dead, blank,
      .dead, blank, blank, blank]

private theorem step103s3
    (next : run post s x 103 3 (at103s3 a d) (savedTags 3)) :
    run post s x 103 1 (at103s1 a d) (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at104s1 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), slot (word a.base),
      slot (word ((a.kw + a.vw) * a.n)), .dead, .dead, .dead, blank,
      .dead, blank, blank, blank]

private theorem step104s1 (h : Bounds a)
    (next : run post s x 104 1 (at104s1 a d) (savedTags 3)) :
    run post s x 103 3 (at103s3 a d) (savedTags 3) := by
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

private abbrev at104s2 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, blank,
      slot (word a.row.key.start), slot (word a.base), .dead, .dead,
      .dead, .dead, blank, .dead, blank, blank, blank]

private theorem step104s2
    (next : run post s x 104 2 (at104s2 a d) (savedTags 3)) :
    run post s x 104 1 (at104s1 a d) (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at105s1 (a : Plan) (d : Data) :=
  args a d a.second
    [.dead, .dead, .dead, blank, blank, slot (word a.preceding),
      slot (word a.row.key.start), slot (word a.base), .dead, .dead,
      .dead, .dead, blank, .dead, blank, blank, blank]

private theorem step105s1 (h : Bounds a)
    (next : run post s x 105 1 (at105s1 a d) (savedTags 3)) :
    run post s x 104 2 (at104s2 a d) (savedTags 3) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.kStart h.base h.before))
    (pair_ok (less h.kStart _)) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok (less h.kStart _))
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem step105s3
    (next : run post s x 105 3 (cursorTwo a d) (savedTags 3)) :
    run post s x 105 1 (at105s1 a d) (savedTags 3) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem computeSecond (h : Bounds a)
    (next : run post s x 105 3 (cursorTwo a d) (savedTags 3)) :
    run post s x 99 4 (shiftedValueTable a d) (savedTags 3) := by
  refine step99s8 h (step99s9 h (step100s1 h ?_))
  refine step100s3 (step101s1 h (step101s4 ?_))
  refine step101s8 h (step101s12 (step102s1 ?_))
  refine step102s3 (step102s5 h (step103s1 h ?_))
  refine step103s3 (step104s1 h (step104s2 ?_))
  exact step105s1 h (step105s3 next)

end RemoveTail
