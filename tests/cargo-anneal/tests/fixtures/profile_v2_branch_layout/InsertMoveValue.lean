-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertLayout

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev valueMove (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  afterValueRange a a.endValue (xs ++
    idle 5 (blank :: idle 10 (blank :: .dead :: at250 (views d n))))

abbrev beforeValue (a : Plan) (d : Data) :=
  valueMove a d 1 (idle 6 [])

abbrev shiftedValue (a : Plan) (d : Data) :=
  valueMove a d 2 (idle 6 [])

private abbrev borrowed (a : Plan) (d : Data) :=
  valueMove a d 2
    [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private abbrev fullTags (t : Nat) := (savedTags 2).set 227 (tag t)

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 104 11 (borrowed a d) (fullTags t)) :
    run post s x 104 7 (beforeValue a d) savedRef := by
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
  valueMove a d 2 [slot .unit, slot (view d.page), blank,
    slot (word a.valStart), slot (word a.valEnd), .dead]

private theorem bounds (lo : a.valStart < 2 ^ 64) (hi : a.valEnd < 2 ^ 64)
    (next : run post s x 104 16 (ends a d) (fullTags t)) :
    run post s x 104 11 (borrowed a d) (fullTags t) := by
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
  valueMove a d 2 [slot .unit, slot (view d.page),
    withinRange a.valStart a.valEnd, .dead, .dead, slot (word a.endValue)]

private abbrev paired (a : Plan) (d : Data) :=
  valueMove a d 2 [slot .unit, slot (view d.page),
    withinRange a.valStart a.valEnd, blank, blank, .dead]

private theorem pair (lo : a.valStart < 2 ^ 64) (hi : a.valEnd < 2 ^ 64)
    (next : run post s x 104 17 (paired a d) (fullTags t)) :
    run post s x 104 16 (ends a d) (fullTags t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem destination (fit : a.endValue < 2 ^ 64)
    (next : run post s x 104 21 (range a d) (fullTags t)) :
    run post s x 104 17 (paired a d) (fullTags t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private abbrev consumed (a : Plan) (d : Data) :=
  valueMove a d 2 [slot .unit, blank, blank, .dead, .dead, blank]

private theorem shift (h : Running d (src a) page s x) (own : Owner x t)
    (r : Fits page a.valStart a.valEnd a.endValue)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.valStart a.valEnd a.endValue
      Running d (src a) p (update s p) y →
      run post (update s p) y 105 0 (consumed a d) (savedTags 2)) :
    run post s x 104 21 (range a d) (fullTags t) := by
  refine h.within own r.order r.stop r.room rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl
      (argument rfl rfl rfl rfl rfl)))
    rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro y p live _
  refine runEq (s := (update s p)) (x := y) (next y live) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem release
    (next : run post s x 105 4 (shiftedValue a d) (savedTags 2)) :
    run post s x 105 0 (consumed a d) (savedTags 2) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem moveValue (h : Running d (src a) page s x)
    (r : Fits page a.valStart a.valEnd a.endValue)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.valStart a.valEnd a.endValue
      Running d (src a) p (update s p) y →
      run post (update s p) y 105 4 (shiftedValue a d) (savedTags 2)) :
    run post s x 104 7 (beforeValue a d) savedRef := by
  have wide : page.length < 2 ^ 64 := Nat.lt_trans h.small (by decide)
  have hi := Nat.lt_of_le_of_lt r.stop wide
  have lo := Nat.lt_of_le_of_lt r.order hi
  have fit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt r.room wide)
  refine borrow h ?_
  intro y t hy own
  exact bounds lo hi (pair lo hi (destination fit
    (shift hy own r fun z hz => release (next z hz))))

end InsertTail
