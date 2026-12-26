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

abbrev keysMove (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  keyData a a.second (xs ++
    idle 3 (blank :: blank :: at306 (views d n)))

abbrev beforeKeys (a : Plan) (d : Data) :=
  keysMove a d 3 (idle 6 [])

abbrev shiftedKeys (a : Plan) (d : Data) :=
  keysMove a d 4 (idle 6 [])

private abbrev borrowed (a : Plan) (d : Data) :=
  keysMove a d 4
    [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private abbrev fullTags (t : Nat) := (savedTags 4).set 296 (tag t)

private theorem borrow (live : Running d .none page s x)
    (next : ∀ y t, Running d .none page s y → Owner y t →
      run post s y 114 10 (borrowed a d) (fullTags t)) :
    run post s x 114 6 (beforeKeys a d) (savedTags 3) := by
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
  keysMove a d 4 [slot .unit, slot (view d.page), blank,
    slot (word a.row.key.stop), slot (word a.row.value.start), .dead]

private theorem bounds (lo : a.row.key.stop < 2 ^ 64) (hi : a.row.value.start < 2 ^ 64)
    (next : run post s x 114 15 (ends a d) (fullTags t)) :
    run post s x 114 10 (borrowed a d) (fullTags t) := by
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
  keysMove a d 4 [slot .unit, slot (view d.page),
    rangeSlot a.row.key.stop a.row.value.start, .dead, .dead, slot (word a.second)]

private abbrev paired (a : Plan) (d : Data) :=
  keysMove a d 4 [slot .unit, slot (view d.page),
    rangeSlot a.row.key.stop a.row.value.start, blank, blank, .dead]

private theorem pair (lo : a.row.key.stop < 2 ^ 64) (hi : a.row.value.start < 2 ^ 64)
    (next : run post s x 114 16 (paired a d) (fullTags t)) :
    run post s x 114 15 (ends a d) (fullTags t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem destination (fit : a.second < 2 ^ 64)
    (next : run post s x 114 20 (range a d) (fullTags t)) :
    run post s x 114 16 (paired a d) (fullTags t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private abbrev consumed (a : Plan) (d : Data) :=
  keysMove a d 4 [slot .unit, blank, blank, .dead, .dead, blank]

private theorem shift (h : Running d .none page s x) (own : Owner x t)
    (r : LeafErase.CopySafe page a.row.key.stop a.second a.row.value.start)
    (next : ∀ y, let p := LeafErase.move page a.row.key.stop a.second a.row.value.start
      Running d .none p (update s p) y →
      run post (update s p) y 115 0 (consumed a d) (savedTags 4)) :
    run post s x 114 20 (range a d) (fullTags t) := by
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
    (next : run post s x 115 4 (shiftedKeys a d) (savedTags 4)) :
    run post s x 115 0 (consumed a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem moveKeys (h : Running d .none page s x)
    (r : LeafErase.CopySafe page a.row.key.stop a.second a.row.value.start)
    (next : ∀ y, let p := LeafErase.move page a.row.key.stop a.second a.row.value.start
      Running d .none p (update s p) y →
      run post (update s p) y 115 4 (shiftedKeys a d) (savedTags 4)) :
    run post s x 114 6 (beforeKeys a d) (savedTags 3) := by
  have wide : page.length < 2 ^ 64 := Nat.lt_trans h.small (by decide)
  have hi := Nat.lt_of_le_of_lt r.2.2.1 wide
  have lo := Nat.lt_of_le_of_lt r.2.1 hi
  have fit := Nat.lt_of_le_of_lt r.1 lo
  refine borrow h ?_
  intro y t hy own
  exact bounds lo hi (pair lo hi (destination fit
    (shift hy own r fun z hz => release (next z hz))))

end RemoveTail
