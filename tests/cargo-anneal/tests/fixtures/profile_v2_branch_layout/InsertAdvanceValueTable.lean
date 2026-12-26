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

abbrev valueTableMove (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  afterValCell a a.valTarget (idle 34 (xs ++
    idle 4 (temp343 (at365 (views d n)))))

abbrev beforeValueTable (a : Plan) (d : Data) :=
  valueTableMove a d 5 (idle 6 [])

abbrev shiftedValueTable (a : Plan) (d : Data) :=
  valueTableMove a d 6 (idle 6 [])

private abbrev borrowed (a : Plan) (d : Data) :=
  valueTableMove a d 6
    [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private abbrev fullTags (t : Nat) := (savedTags 6).set 334 (tag t)

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 140 6 (borrowed a d) (fullTags t)) :
    run post s x 140 2 (beforeValueTable a d) (savedTags 5) := by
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
  valueTableMove a d 6 [slot .unit, slot (view d.page), blank,
    slot (word a.valCell), slot (word a.keyStart), .dead]

private theorem bounds (lo : a.valCell < 2 ^ 64) (hi : a.keyStart < 2 ^ 64)
    (next : run post s x 140 11 (ends a d) (fullTags t)) :
    run post s x 140 6 (borrowed a d) (fullTags t) := by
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
  valueTableMove a d 6 [slot .unit, slot (view d.page),
    withinRange a.valCell a.keyStart, .dead, .dead, slot (word a.valTarget)]

private abbrev paired (a : Plan) (d : Data) :=
  valueTableMove a d 6 [slot .unit, slot (view d.page),
    withinRange a.valCell a.keyStart, blank, blank, .dead]

private theorem pair (lo : a.valCell < 2 ^ 64) (hi : a.keyStart < 2 ^ 64)
    (next : run post s x 140 12 (paired a d) (fullTags t)) :
    run post s x 140 11 (ends a d) (fullTags t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem destination (fit : a.valTarget < 2 ^ 64)
    (next : run post s x 140 16 (range a d) (fullTags t)) :
    run post s x 140 12 (paired a d) (fullTags t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private abbrev consumed (a : Plan) (d : Data) :=
  valueTableMove a d 6 [slot .unit, blank, blank, .dead, .dead, blank]

private theorem shift (h : Running d (src a) page s x) (own : Owner x t)
    (r : Fits page a.valCell a.keyStart a.valTarget)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.valCell a.keyStart a.valTarget
      Running d (src a) p (update s p) y →
      run post (update s p) y 141 0 (consumed a d) (savedTags 6)) :
    run post s x 140 16 (range a d) (fullTags t) := by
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
    (next : run post s x 141 4 (shiftedValueTable a d) (savedTags 6)) :
    run post s x 141 0 (consumed a d) (savedTags 6) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem moveValueTable (h : Running d (src a) page s x)
    (r : Fits page a.valCell a.keyStart a.valTarget)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.valCell a.keyStart a.valTarget
      Running d (src a) p (update s p) y →
      run post (update s p) y 141 4 (shiftedValueTable a d) (savedTags 6)) :
    run post s x 140 2 (beforeValueTable a d) (savedTags 5) := by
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

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev temp (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  afterKey a n (slot (word a.valCell) :: idle 4 (blank :: blank ::
    idle 3 (blank :: blank :: slot (word a.keyStart) ::
    (xs ++ at299 (views d 5)))))

private abbrev locals (a : Plan) (d : Data) (xs : Slots) :=
  temp a d a.keyPos (xs ++ [blank, blank])

abbrev readValueCell (a : Plan) (d : Data) :=
  locals a d (idle 3 [])

abbrev stepValueTable (a : Plan) (d : Data) :=
  temp a d a.valTarget (idle 3 [blank, blank])

private abbrev operands (a : Plan) (d : Data) :=
  locals a d [blank, slot (word a.keyStart), slot (word a.valCell)]

private theorem load (lo : a.valCell < 2 ^ 64) (hi : a.keyStart < 2 ^ 64)
    (next : run post s x 128 10 (operands a d) (savedTags 5)) :
    run post s x 128 5 (locals a d (idle 3 [])) (savedTags 5) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok hi)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok lo)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private abbrev gap (a : Plan) := slot (word (a.keyStart - a.valCell))

private theorem distance (hi : a.keyStart < 2 ^ 64) (order : a.valCell ≤ a.keyStart)
    (next : run post s x 129 1
      (locals a d [gap a, slot (word a.keyStart), slot (word a.valCell)])
      (savedTags 5)) :
    run post s x 128 10 (operands a d) (savedTags 5) := by
  have lo := Nat.lt_of_le_of_lt order hi
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le a.keyStart a.valCell) hi
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub hi lo order))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem clear
    (next : run post s x 129 3 (locals a d [gap a, .dead, .dead]) (savedTags 5)) :
    run post s x 129 1
      (locals a d [gap a, slot (word a.keyStart), slot (word a.valCell)])
      (savedTags 5) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem subtract (base : a.keyPos < 2 ^ 64)
    (size : a.keyStart - a.valCell ≤ a.keyPos)
    (next : run post s x 130 2 (stepValueTable a d) (savedTags 5)) :
    run post s x 129 3 (locals a d [gap a, .dead, .dead]) (savedTags 5) := by
  have len := Nat.lt_of_le_of_lt size base
  have fit : a.valTarget < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) base
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub base len size))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

theorem advanceValueTable (order : a.valCell ≤ a.keyStart)
    (stop : a.keyStart ≤ a.keyPos) (base : a.keyPos < 2 ^ 64)
    (next : run post s x 130 2 (stepValueTable a d) (savedTags 5)) :
    run post s x 128 5 (readValueCell a d) (savedTags 5) := by
  have hi := Nat.lt_of_le_of_lt stop base
  have lo := Nat.lt_of_le_of_lt order hi
  have size := Nat.le_trans (Nat.sub_le a.keyStart a.valCell) stop
  exact load lo hi (distance hi order (clear (subtract base size next)))

end InsertTail
