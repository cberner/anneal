-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertAdvanceValueTable
import InsertOffsets
import InsertCopyKey

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev args (a : Plan) (d : Data) (xs : Slots) :=
  afterKey a a.keyPos (xs ++
    idle 3 (blank :: blank :: at299 (views d 5)))

private abbrev at124s8 (a : Plan) (d : Data) :=
  args a d [blank, blank, blank, blank, .dead, blank, blank, .dead, .dead,
    .dead, blank, blank, .dead]

private theorem prepareHeader
    (next : run post s x 124 8 (at124s8 a d) (savedTags 5)) :
    run post s x 124 4 (wroteKey a d) (savedTags 5) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private abbrev at124s11 (a : Plan) (d : Data) :=
  args a d [blank, blank, blank, slot (word a.keySlot), slot (word a.n),
    blank, blank, .dead, .dead, .dead, blank, blank, .dead]

private theorem countTerms (h : Offsets a)
    (next : run post s x 124 11 (at124s11 a d) (savedTags 5)) :
    run post s x 124 8 (at124s8 a d) (savedTags 5) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.key)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.count)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at125s1 (a : Plan) (d : Data) :=
  args a d [blank, blank, slot (word (a.keySlot * a.n)),
    slot (word a.keySlot), slot (word a.n), blank, blank, .dead, .dead,
    .dead, blank, blank, .dead]

private theorem columnSize (h : Offsets a)
    (next : run post s x 125 1 (at125s1 a d) (savedTags 5)) :
    run post s x 124 11 (at124s11 a d) (savedTags 5) := by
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

private abbrev at125s3 (a : Plan) (d : Data) :=
  args a d [blank, blank, slot (word (a.keySlot * a.n)), .dead, .dead, blank,
    blank, .dead, .dead, .dead, blank, blank, .dead]

private theorem releaseCount
    (next : run post s x 125 3 (at125s3 a d) (savedTags 5)) :
    run post s x 125 1 (at125s1 a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at126s1 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (4 + a.keySlot * a.n)),
    slot (word (a.keySlot * a.n)), .dead, .dead, blank, blank, .dead, .dead,
    .dead, blank, blank, .dead]

private theorem columnStart (h : Offsets a)
    (next : run post s x 126 1 (at126s1 a d) (savedTags 5)) :
    run post s x 125 3 (at125s3 a d) (savedTags 5) := by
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

private abbrev at126s4 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead,
    blank, blank, blank, blank, .dead, blank, blank, .dead]

private theorem prepareOffset
    (next : run post s x 126 4 (at126s4 a d) (savedTags 5)) :
    run post s x 126 1 (at126s1 a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private abbrev at126s7 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead,
    blank, blank, blank, slot (word a.valSlot), slot (word a.i), blank,
    blank, .dead]

private theorem offsetTerms (h : Offsets a)
    (next : run post s x 126 7 (at126s7 a d) (savedTags 5)) :
    run post s x 126 4 (at126s4 a d) (savedTags 5) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.val)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.index)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at127s1 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead,
    blank, blank, slot (word (a.valSlot * a.i)), slot (word a.valSlot),
    slot (word a.i), blank, blank, .dead]

private theorem columnOffset (h : Offsets a)
    (next : run post s x 127 1 (at127s1 a d) (savedTags 5)) :
    run post s x 126 7 (at126s7 a d) (savedTags 5) := by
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

private abbrev at127s3 (a : Plan) (d : Data) :=
  args a d [blank, slot (word (4 + a.keySlot * a.n)), .dead, .dead, .dead,
    blank, blank, slot (word (a.valSlot * a.i)), .dead, .dead, blank, blank,
    .dead]

private theorem releaseOffset
    (next : run post s x 127 3 (at127s3 a d) (savedTags 5)) :
    run post s x 127 1 (at127s1 a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev at128s1 (a : Plan) (d : Data) :=
  args a d [slot (word a.valCell), slot (word (4 + a.keySlot * a.n)), .dead,
    .dead, .dead, blank, blank, slot (word (a.valSlot * a.i)), .dead, .dead,
    blank, blank, .dead]

private theorem cell (h : Offsets a)
    (next : run post s x 128 1 (at128s1 a d) (savedTags 5)) :
    run post s x 127 3 (at127s3 a d) (savedTags 5) := by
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

private abbrev at128s3 (a : Plan) (d : Data) :=
  args a d [slot (word a.valCell), .dead, .dead, .dead, .dead, blank, blank,
    .dead, .dead, .dead, blank, blank, .dead]

private theorem releaseBase
    (next : run post s x 128 3 (at128s3 a d) (savedTags 5)) :
    run post s x 128 1 (at128s1 a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem loadKey (endFit : a.keyStart < 2 ^ 64)
    (next : run post s x 128 5 (readValueCell a d) (savedTags 5)) :
    run post s x 128 3 (at128s3 a d) (savedTags 5) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok endFit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem addressValueTable (h : Offsets a)
    (endFit : a.keyStart < 2 ^ 64)
    (next : run post s x 128 5 (readValueCell a d) (savedTags 5)) :
    run post s x 124 4 (wroteKey a d) (savedTags 5) := by
  refine prepareHeader (countTerms h (columnSize h ?_))
  refine releaseCount (columnStart h (prepareOffset ?_))
  refine offsetTerms h (columnOffset h (releaseOffset ?_))
  exact cell h (releaseBase (loadKey endFit next))

end InsertTail
