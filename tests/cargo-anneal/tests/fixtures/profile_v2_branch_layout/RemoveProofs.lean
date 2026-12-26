-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveMoveValues
import EditReturn
import RemoveFirst
import RemoveSecond
import RemoveThird
import WriterSwitch
import RemoveMoveKeys
import RemoveKeySlots
import RemoveValueSlots
import RemoveEntry
import LeafEraseProofs

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private abbrev outputs (a : Plan) (d : Data) :=
  precedingValue a a.third (at306 (views d 5))

private abbrev payload (a : Plan) (d : Data) :=
  precedingKey a a.third (at249 (views d 5))

private abbrev tables (a : Plan) (d : Data) :=
  valueBase a a.third (at223 (views d 5))

private abbrev ends (a : Plan) (d : Data) :=
  head a (idle 12 (tail (views d 5)))

private abbrev locals (a : Plan) (rest : Slots) :=
  slot .unit :: slot (.ptr LeafInput.builder) :: slot (word a.i) :: rest

private abbrev temps (d : Data) :=
  blank :: idle 12 (tail (views d 5))

private abbrev widths (a : Plan) (d : Data) :=
  locals a (blank :: idle 3 (slot (word a.n) :: idle 10 (
    slot (word a.row.key.start) :: idle 3 (slot (word a.row.key.stop) ::
    idle 3 (slot (word a.row.value.start) :: idle 3 (
      slot (word a.row.value.stop) :: idle 110 (temps d)))))))

private abbrev ranges (a : Plan) (d : Data) :=
  locals a (blank :: idle 3 (slot (word a.n) :: idle 133 (temps d)))

private abbrev done (a : Plan) (d : Data) :=
  locals a (idle 138 (temps d))

private theorem clearOutputs
    (next : run post s x 133 8 (outputs a d) (savedTags 5)) :
    run post s x 133 4 (shiftedValues a d) (savedTags 5) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem clearPayload
    (next : run post s x 133 11 (payload a d) (savedTags 5)) :
    run post s x 133 8 (outputs a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem clearTables
    (next : run post s x 133 13 (tables a d) (savedTags 5)) :
    run post s x 133 11 (payload a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem clearEnds
    (next : run post s x 133 16 (ends a d) (savedTags 5)) :
    run post s x 133 13 (tables a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem clearWidths
    (next : run post s x 133 20 (widths a d) (savedTags 5)) :
    run post s x 133 16 (ends a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem clearRanges
    (next : run post s x 133 24 (ranges a d) (savedTags 5)) :
    run post s x 133 20 (widths a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl)
    (skipNone (by rfl) (skipNone (by rfl) rfl)))

private theorem clearDone
    (next : run post s x 133 26 (done a d) (savedTags 5)) :
    run post s x 133 24 (ranges a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem clean (a : Plan) (d : Data) (z : StateTb) :
    tbRetireSlots z (done a d) = .ok z :=
  partClean 130 rfl (partClean 130 rfl rfl)

theorem finish (h : Running d .none page s x) (a : Plan) :
    run (EditReturn.post (EditInput.caller page d.bs .none))
      s x 133 4 (shiftedValues a d) (savedTags 5) := by
  refine clearOutputs (clearPayload (clearTables ?_))
  refine clearEnds (clearWidths (clearRanges (clearDone ?_)))
  exact EditReturn.finish h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (clean a d)

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev testFirst (a : Plan) (d : Data) (f : LocalSlot) :=
  keyTable a a.first (idle 9 (blank :: blank ::
    slot .unit :: f :: idle 30 (at223 (views d 2))))

private theorem prepareFirst
    (next : run post s x 84 5 (testFirst a d (slot (.bool false))) (savedTags 2)) :
    run post s x 84 2 (cursorOne a d) (savedTags 2) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem jumpFirst
    (next : run post s x 93 0 (testFirst a d blank) (savedTags 2)) :
    run post s x 84 5 (testFirst a d (slot (.bool false))) (savedTags 2) := by
  refine TbTrace.testFlag rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem skipFirst
    (next : run post s x 93 2 (cursorOne a d) (savedTags 2)) :
    run post s x 84 2 (cursorOne a d) (savedTags 2) := by
  refine prepareFirst (jumpFirst ?_)
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev testSecond (a : Plan) (d : Data) (f : LocalSlot) :=
  precedingKey a a.second (slot (word a.preceding) :: idle 6 (blank :: .dead ::
    blank :: blank :: blank :: slot .unit :: f :: idle 30 (at293 (views d 3))))

private theorem prepareSecond
    (next : run post s x 105 6 (testSecond a d (slot (.bool false))) (savedTags 3)) :
    run post s x 105 3 (cursorTwo a d) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem jumpSecond
    (next : run post s x 114 0 (testSecond a d blank) (savedTags 3)) :
    run post s x 105 6 (testSecond a d (slot (.bool false))) (savedTags 3) := by
  refine TbTrace.testFlag rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem skipSecond
    (next : run post s x 114 2 (cursorTwo a d) (savedTags 3)) :
    run post s x 105 3 (cursorTwo a d) (savedTags 3) := by
  refine prepareSecond (jumpSecond ?_)
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev testThird (a : Plan) (d : Data) (f : LocalSlot) :=
  precedingValue a a.third (slot (word a.precedingData) :: idle 7 (blank ::
    .dead :: blank :: blank :: blank :: idle 3 (blank :: blank ::
      slot .unit :: f :: idle 30 (idle 8 (views d 4)))))

private theorem prepareThird
    (next : run post s x 123 6 (testThird a d (slot (.bool false))) (savedTags 4)) :
    run post s x 123 3 (cursorThree a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem jumpThird
    (next : run post s x 132 0 (testThird a d blank) (savedTags 4)) :
    run post s x 123 6 (testThird a d (slot (.bool false))) (savedTags 4) := by
  refine TbTrace.testFlag rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

theorem skipThird
    (next : run post s x 132 2 (cursorThree a d) (savedTags 4)) :
    run post s x 123 3 (cursorThree a d) (savedTags 4) := by
  refine prepareThird (jumpThird ?_)
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private theorem step132s6 (h : Bounds a)
    (next : run post s x 132 6 (beforeValues a d) (savedTags 4)) :
    run post s x 132 2 (cursorThree a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.vStop)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.limit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem computeValueBounds (h : Bounds a)
    (next : run post s x 132 6 (beforeValues a d) (savedTags 4)) :
    run post s x 132 2 (cursorThree a d) (savedTags 4) := by
  exact step132s6 h next

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private theorem step114s6 (h : Bounds a)
    (next : run post s x 114 6 (beforeKeys a d) (savedTags 3)) :
    run post s x 114 2 (cursorTwo a d) (savedTags 3) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.kStop)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok h.vStart)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem computeKeyBounds (h : Bounds a)
    (next : run post s x 114 6 (beforeKeys a d) (savedTags 3)) :
    run post s x 114 2 (cursorTwo a d) (savedTags 3) := by
  exact step114s6 h next

end RemoveTail

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {d : Data} {a : Plan} {page : Bytes}
  {u v : Nat}

-- The count write is performed on the page left by the offset-update
-- loops. Carry one heap and one receiver through all four copies.
theorem prove {input : Bytes}
    (h : Bounds a) (stored : EditShape.Stored d.kw d.vw d.page d.bs)
    (start : d.page = LeafErase.patch input
      (LeafErase.updates a.c a.n [a.row]))
    (header : 4 ≤ d.page.length)
    (moves : LeafErase.FourMoves a.c a.n a.limit input a.row) :
    Removed a d.bs d.page
      (LeafErase.removeRanges true a.c a.n a.limit [a.row] input) := by
  let ⟨one, two, three, four, result⟩ := moves
  have eq : LeafErase.prepared true a.c a.n [a.row] input =
      pageWithCount a d := by
    unfold pageWithCount
    rw [start]
    rfl
  rw [eq] at one two three four result
  rw [result]
  refine enter (d := d) stored h.i ?_
  intro s x ready tip
  have pos := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h.index
  refine writeCount (a := a) ready tip pos h.count header ?_
  intro st y live
  refine computeKeySlots h (moveKeyTable live one.1 ?_)
  intro z p1 hz
  refine computeFirst h (skipFirst (computeValueSlots h ?_))
  refine moveValueTable hz two.1 ?_
  intro w p2 hw
  refine computeSecond h (skipSecond (computeKeyBounds h ?_))
  refine moveKeys hw three.1 ?_
  intro u p3 hu
  refine computeThird h (skipThird (computeValueBounds h ?_))
  refine moveValues hu four.1 ?_
  intro v p4 hv
  exact finish hv a

end RemoveTail
