-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertAdvanceKeyTable
import InsertOffsets

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev args (a : Plan) (d : Data) (xs : Slots) :=
  afterValTable a (a.valTarget - a.valSlot) (xs ++
    idle 3 (blank :: blank :: temp382 (temp421 (heldViews d 0))))

private abbrev at152s5 (a : Plan) (d : Data) :=
  args a d [blank, blank, blank, .dead, blank, blank, .dead, .dead, .dead,
    .dead, .dead, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem prepareIndex
    (next : run post s x 152 5 (at152s5 a d) (heldTags d 0)) :
    run post s x 152 2 (startTables a d) (heldTags d 0) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev at152s8 (a : Plan) (d : Data) :=
  args a d [blank, blank, slot (word a.keySlot), slot (word a.i), blank,
    blank, .dead, .dead, .dead, .dead, .dead, blank, blank, .dead, .dead,
    .dead, blank, blank]

private theorem indexTerms (h : Offsets a)
    (next : run post s x 152 8 (at152s8 a d) (heldTags d 0)) :
    run post s x 152 5 (at152s5 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.key)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.index)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at153s1 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (a.keySlot * a.i)), slot (word a.keySlot),
    slot (word a.i), blank, blank, .dead, .dead, .dead, .dead, .dead, blank,
    blank, .dead, .dead, .dead, blank, blank]

private theorem keyIndex (h : Offsets a)
    (next : run post s x 153 1 (at153s1 a d) (heldTags d 0)) :
    run post s x 152 8 (at152s8 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul h.key h.index h.keyBase))
    (pair_ok h.keyBase) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.keyBase)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at153s3 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (a.keySlot * a.i)), .dead, .dead, blank, blank,
    .dead, .dead, .dead, .dead, .dead, blank, blank, .dead, .dead, .dead,
    blank, blank]

private theorem releaseIndex
    (next : run post s x 153 3 (at153s3 a d) (heldTags d 0)) :
    run post s x 153 1 (at153s1 a d) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at154s1 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), slot (word (a.keySlot * a.i)), .dead,
    .dead, blank, blank, .dead, .dead, .dead, .dead, .dead, blank, blank,
    .dead, .dead, .dead, blank, blank]

private theorem offsetIndex (h : Offsets a)
    (next : run post s x 154 1 (at154s1 a d) (heldTags d 0)) :
    run post s x 153 3 (at153s3 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide : 4 < 2 ^ 64) h.keyBase h.first))
    (pair_ok h.first) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.first)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at154s5 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    blank, blank, .dead, .dead, blank, blank, .dead, .dead, .dead, blank,
    blank]

private theorem prepareCount
    (next : run post s x 154 5 (at154s5 a d) (heldTags d 0)) :
    run post s x 154 1 (at154s1 a d) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at154s6 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    blank, blank, blank, .dead, blank, blank, .dead, .dead, .dead, blank,
    blank]

private theorem prepareHeader
    (next : run post s x 154 6 (at154s6 a d) (heldTags d 0)) :
    run post s x 154 5 (at154s5 a d) (heldTags d 0) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev at154s9 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    blank, blank, slot (word a.keySlot), slot (word a.n), blank, blank,
    .dead, .dead, .dead, blank, blank]

private theorem countTerms (h : Offsets a)
    (next : run post s x 154 9 (at154s9 a d) (heldTags d 0)) :
    run post s x 154 6 (at154s6 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.key)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.count)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at155s1 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    blank, slot (word (a.keySlot * a.n)), slot (word a.keySlot),
    slot (word a.n), blank, blank, .dead, .dead, .dead, blank, blank]

private theorem columnSize (h : Offsets a)
    (next : run post s x 155 1 (at155s1 a d) (heldTags d 0)) :
    run post s x 154 9 (at154s9 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul h.key h.count h.keySize))
    (pair_ok h.keySize) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.keySize)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at155s3 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    blank, slot (word (a.keySlot * a.n)), .dead, .dead, blank, blank, .dead,
    .dead, .dead, blank, blank]

private theorem releaseCount
    (next : run post s x 155 3 (at155s3 a d) (heldTags d 0)) :
    run post s x 155 1 (at155s1 a d) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at156s1 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    slot (word (4 + a.keySlot * a.n)), slot (word (a.keySlot * a.n)), .dead,
    .dead, blank, blank, .dead, .dead, .dead, blank, blank]

private theorem columnStart (h : Offsets a)
    (next : run post s x 156 1 (at156s1 a d) (heldTags d 0)) :
    run post s x 155 3 (at155s3 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide : 4 < 2 ^ 64) h.keySize h.header))
    (pair_ok h.header) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.header)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at156s4 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead, blank, blank,
    blank, blank, .dead, blank, blank]

private theorem prepareOffset
    (next : run post s x 156 4 (at156s4 a d) (heldTags d 0)) :
    run post s x 156 1 (at156s1 a d) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at156s7 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead, blank, blank,
    blank, slot (word a.valSlot), slot (word a.i), blank, blank]

private theorem offsetTerms (h : Offsets a)
    (next : run post s x 156 7 (at156s7 a d) (heldTags d 0)) :
    run post s x 156 4 (at156s4 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.val)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.index)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at157s1 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead, blank, blank,
    slot (word (a.valSlot * a.i)), slot (word a.valSlot), slot (word a.i),
    blank, blank]

private theorem columnOffset (h : Offsets a)
    (next : run post s x 157 1 (at157s1 a d) (heldTags d 0)) :
    run post s x 156 7 (at156s7 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul h.val h.index h.valBase))
    (pair_ok h.valBase) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.valBase)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at157s3 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank, blank,
    slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead, blank, blank,
    slot (word (a.valSlot * a.i)), .dead, .dead, blank, blank]

private theorem releaseOffset
    (next : run post s x 157 3 (at157s3 a d) (heldTags d 0)) :
    run post s x 157 1 (at157s1 a d) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at158s1 (a : Plan) (d : Data) :=
  args a d [slot (word a.keyCell), .dead, .dead, .dead, blank, blank,
    slot (word a.valCell), slot (word (4 + a.keySlot * a.n)), .dead, .dead,
    .dead, blank, blank, slot (word (a.valSlot * a.i)), .dead, .dead, blank,
    blank]

private theorem cell (h : Offsets a)
    (next : run post s x 158 1 (at158s1 a d) (heldTags d 0)) :
    run post s x 157 3 (at157s3 a d) (heldTags d 0) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.header h.valBase h.second))
    (pair_ok h.second) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok h.second)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem releaseBase
    (next : run post s x 158 3 (readKeyCell a d) (heldTags d 0)) :
    run post s x 158 1 (at158s1 a d) (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem addressKeyTable (h : Offsets a)
    (next : run post s x 158 3 (readKeyCell a d) (heldTags d 0)) :
    run post s x 152 2 (startTables a d) (heldTags d 0) := by
  refine prepareIndex (indexTerms h (keyIndex h ?_))
  refine releaseIndex (offsetIndex h (prepareCount ?_))
  refine prepareHeader (countTerms h (columnSize h ?_))
  refine releaseCount (columnStart h (prepareOffset ?_))
  refine offsetTerms h (columnOffset h (releaseOffset ?_))
  exact cell h (releaseBase next)

end InsertTail
