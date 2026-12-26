-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveLayout

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev valuesMove (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  finalData a (xs ++
    (views d n))

abbrev beforeValues (a : Plan) (d : Data) :=
  valuesMove a d 4 (idle 6 [])

abbrev shiftedValues (a : Plan) (d : Data) :=
  valuesMove a d 5 (idle 6 [])

private abbrev borrowed (a : Plan) (d : Data) :=
  valuesMove a d 5
    [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private abbrev fullTags (t : Nat) := (savedTags 5).set 359 (tag t)

private theorem borrow (live : Running d .none page s x)
    (next : ∀ y t, Running d .none page s y → Owner y t →
      run post s y 132 10 (borrowed a d) (fullTags t)) :
    run post s x 132 6 (beforeValues a d) (savedTags 4) := by
  let ⟨h, tip⟩ := live.resetPage
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  have pageRef := EditSlice.pageRef h.ready h.backing h.length
  refine EditSlice.copy (mode := .mut) h.ready (h.live tip) pageRef
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro y valid grows
  have hy := h.extend valid grows
  refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
    (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (putLive rfl rfl) ?_
  intro z hz full unchanged
  refine runEq (s := s) (x := z) (next z y.next hz full) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev ends (a : Plan) (d : Data) :=
  valuesMove a d 5 [slot .unit, slot (view d.page), blank,
    slot (word a.row.value.stop), slot (word a.limit), .dead]

private theorem bounds (lo : a.row.value.stop < 2 ^ 64) (hi : a.limit < 2 ^ 64)
    (next : run post s x 132 15 (ends a d) (fullTags t)) :
    run post s x 132 10 (borrowed a d) (fullTags t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok lo)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok hi)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev range (a : Plan) (d : Data) :=
  valuesMove a d 5 [slot .unit, slot (view d.page),
    rangeSlot a.row.value.stop a.limit, .dead, .dead, slot (word a.third)]

private abbrev paired (a : Plan) (d : Data) :=
  valuesMove a d 5 [slot .unit, slot (view d.page),
    rangeSlot a.row.value.stop a.limit, blank, blank, .dead]

private theorem pair (lo : a.row.value.stop < 2 ^ 64) (hi : a.limit < 2 ^ 64)
    (next : run post s x 132 16 (paired a d) (fullTags t)) :
    run post s x 132 15 (ends a d) (fullTags t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem destination (fit : a.third < 2 ^ 64)
    (next : run post s x 132 20 (range a d) (fullTags t)) :
    run post s x 132 16 (paired a d) (fullTags t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private abbrev consumed (a : Plan) (d : Data) :=
  valuesMove a d 5 [slot .unit, blank, blank, .dead, .dead, blank]

private theorem shift (h : Running d .none page s x) (own : Owner x t)
    (r : LeafErase.CopySafe page a.row.value.stop a.third a.limit)
    (next : ∀ y, let p := LeafErase.move page a.row.value.stop a.third a.limit
      Running d .none p (update s p) y →
      run post (update s p) y 133 0 (consumed a d) (savedTags 5)) :
    run post s x 132 20 (range a d) (fullTags t) := by
  refine h.within own r.2.1 r.2.2.1
    (Nat.le_trans r.2.2.2 r.2.2.1) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl
      (argument rfl rfl rfl rfl rfl)))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y p live _
  refine runEq (s := (update s p)) (x := y) (next y live) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem release
    (next : run post s x 133 4 (shiftedValues a d) (savedTags 5)) :
    run post s x 133 0 (consumed a d) (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem moveValues (h : Running d .none page s x)
    (r : LeafErase.CopySafe page a.row.value.stop a.third a.limit)
    (next : ∀ y, let p := LeafErase.move page a.row.value.stop a.third a.limit
      Running d .none p (update s p) y →
      run post (update s p) y 133 4 (shiftedValues a d) (savedTags 5)) :
    run post s x 132 6 (beforeValues a d) (savedTags 4) := by
  have wide : page.length < 2 ^ 64 := Nat.lt_trans h.small (by decide)
  have hi := Nat.lt_of_le_of_lt r.2.2.1 wide
  have lo := Nat.lt_of_le_of_lt r.2.1 hi
  have fit := Nat.lt_of_le_of_lt r.1 lo
  refine borrow h ?_
  intro y t hy own
  exact bounds lo hi (pair lo hi (destination fit
    (shift hy own r fun z hz => release (next z hz))))

end RemoveTail
