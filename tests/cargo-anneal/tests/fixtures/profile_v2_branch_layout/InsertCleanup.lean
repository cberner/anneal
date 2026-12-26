-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertFreeKeyTable

namespace InsertTail.KeyTable
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

abbrev copies (b : Bool) := if b then 2 else 1

abbrev joined (a : Plan) (d : Data) (b : Bool) :=
  keyTableArm a (a.keyTarget - a.keySlot)
    (slot .unit :: blank :: .dead :: .dead ::
      blank :: temp421 (heldViews d (copies b)))

private theorem skip (size : a.keySlot = 0)
    (next : run post s x 180 0 (joined a d false) (heldTags d 1)) :
    run post s x 179 1 (keyTableBranch a d) (heldTags d 1) := by
  unfold joined at next
  rw [size] at next
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem store (size : a.keySlot = 4)
    (next : run post s x 180 0 (joined a d true) (heldTags d 2)) :
    run post s x 178 6 (settled a d) (heldTags d 2) := by
  unfold joined at next
  rw [size] at next
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev placed (a : Plan) (d : Data) (page : Bytes) :=
  LeafEdit.write page (a.keyTarget - a.keySlot)
    (LeafEdit.pointer d.kw a.endKey)

theorem fill (h : Running d (src a) page s x)
    (slotSize : a.keySlot = LeafEdit.slot d.kw)
    (small : a.endKey < 4294967296)
    (size : a.keySlot ≤ a.keyTarget) (cap : a.keyTarget ≤ page.length)
    (next : ∀ st y b, Running d (src a) (placed a d page) st y →
      run post st y 180 0 (joined a d b) (heldTags d (copies b))) :
    run post s x 169 4 (shiftedKeyTable a d) (heldTags d 1) := by
  refine testKeyTable h ?_ ?_
  · intro y hy yes
    have fixed : d.kw.isSome = false := by
      cases eq : d.kw
      · rfl
      · rw [eq] at yes
        cases yes
    have width : a.keySlot = 4 := by
      unfold LeafEdit.slot offsetBytes at slotSize
      rw [fixed] at slotSize
      exact slotSize
    have eq : placed a d page = marked a page := by
      unfold placed LeafEdit.pointer
      rw [fixed, width]
      rfl
    rw [width] at size
    refine mark hy small size cap ?_
    intro st z hz
    rw [← eq] at hz
    exact store width (next st z true hz)
  · intro y hy no
    have fixed : d.kw.isSome = true := by
      cases eq : d.kw
      · rw [eq] at no
        cases no
      · rfl
    have width : a.keySlot = 0 := by
      unfold LeafEdit.slot offsetBytes at slotSize
      rw [fixed] at slotSize
      exact slotSize
    have eq : placed a d page = page := by
      simp only [placed, LeafEdit.pointer, fixed, ite_true, LeafEdit.write,
        List.length_nil, Nat.add_zero, List.append_nil, List.take_append_drop]
    rw [← eq] at hy
    exact skip width (next s y false hy)

end InsertTail.KeyTable

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

open KeyTable (joined copies)
variable {b : Bool}

abbrev lastViews (d : Data) (b : Bool) :=
  List.replicate 6 (slot (view d.page)) ++
    [valCache d, slot (view d.page), if b then slot (view d.page) else blank] ++
    List.replicate 10 blank

abbrev lastTags (d : Data) (b : Bool) : TbTrace.Tags :=
  .none :: tag 5 :: .none :: tag 6 :: tag 7 :: List.replicate 459 .none ++
    List.replicate 6 (tag 2) ++
    [valCacheTag d, tag 2, if b then tag 2 else .none] ++
    List.replicate 10 .none

private abbrev initial (a : Plan) (d : Data) (b : Bool) :=
  keyTableArm a (a.keyTarget - a.keySlot)
    (slot .unit :: blank :: .dead :: .dead ::
      blank :: temp421 (lastViews d b))

private abbrev test (a : Plan) (d : Data) (b : Bool) (f : LocalSlot) :=
  keyTableArm a (a.keyTarget - a.keySlot)
    (idle 4 (blank :: idle 9 (blank :: idle 5 (slot .unit :: f ::
      idle 26 (lastViews d b)))))

private theorem retire
    (next : run post s x 180 5 (test a d b (slot (.bool false)))
      (lastTags d b)) :
    run post s x 180 0 (initial a d b) (lastTags d b) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem branch
    (next : run post s x 186 0 (test a d b blank) (lastTags d b)) :
    run post s x 180 5 (test a d b (slot (.bool false)))
      (lastTags d b) := by
  refine TbTrace.testFlag rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem enter
    (next : run post s x 187 0 (test a d b blank) (lastTags d b)) :
    run post s x 186 0 (test a d b blank) (lastTags d b) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine steps 1 rfl ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

abbrev finalSlots (a : Plan) (d : Data) (b : Bool) :=
  afterKeyCell a (a.keyTarget - a.keySlot)
    (temp382 (temp421 (lastViews d b)))

private theorem clear
    (next : run post s x 187 3 (finalSlots a d b) (lastTags d b)) :
    run post s x 180 0 (initial a d b) (lastTags d b) := by
  refine retire (branch (enter ?_))
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (by rfl)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

theorem cleanup
    (next : run post s x 187 3 (finalSlots a d b) (lastTags d b)) :
    run post s x 180 0 (joined a d b) (heldTags d (copies b)) := by
  have go := clear next
  refine runEq (s := s) (x := x) go ?_ ?_
  · cases b <;> apply grid <;> rfl
  · cases b <;> apply grid <;> rfl

end InsertTail
