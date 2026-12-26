-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertHeld

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes} {t : Nat}

abbrev keyTableMove (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  afterKeyCell a a.keyTarget (idle 28 (xs ++
    idle 4 (blank :: temp421 (heldViews d n))))

abbrev beforeKeyTable (a : Plan) (d : Data) :=
  keyTableMove a d 0 (idle 6 [])

abbrev shiftedKeyTable (a : Plan) (d : Data) :=
  keyTableMove a d 1 (idle 6 [])

private abbrev borrowed (a : Plan) (d : Data) :=
  keyTableMove a d 1
    [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private abbrev fullTags (d : Data) (t : Nat) := (heldTags d 1).set 411 (tag t)

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 168 6 (borrowed a d) (fullTags d t)) :
    run post s x 168 2 (beforeKeyTable a d) (heldTags d 0) := by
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
  keyTableMove a d 1 [slot .unit, slot (view d.page), blank,
    slot (word a.keyCell), slot (word a.valCell), .dead]

private theorem bounds (lo : a.keyCell < 2 ^ 64) (hi : a.valCell < 2 ^ 64)
    (next : run post s x 168 11 (ends a d) (fullTags d t)) :
    run post s x 168 6 (borrowed a d) (fullTags d t) := by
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
  keyTableMove a d 1 [slot .unit, slot (view d.page),
    withinRange a.keyCell a.valCell, .dead, .dead, slot (word a.keyTarget)]

private abbrev paired (a : Plan) (d : Data) :=
  keyTableMove a d 1 [slot .unit, slot (view d.page),
    withinRange a.keyCell a.valCell, blank, blank, .dead]

private theorem pair (lo : a.keyCell < 2 ^ 64) (hi : a.valCell < 2 ^ 64)
    (next : run post s x 168 12 (paired a d) (fullTags d t)) :
    run post s x 168 11 (ends a d) (fullTags d t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem destination (fit : a.keyTarget < 2 ^ 64)
    (next : run post s x 168 16 (range a d) (fullTags d t)) :
    run post s x 168 12 (paired a d) (fullTags d t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private abbrev consumed (a : Plan) (d : Data) :=
  keyTableMove a d 1 [slot .unit, blank, blank, .dead, .dead, blank]

private theorem shift (h : Running d (src a) page s x) (own : Owner x t)
    (r : Fits page a.keyCell a.valCell a.keyTarget)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.keyCell a.valCell a.keyTarget
      Running d (src a) p (update s p) y →
      run post (update s p) y 169 0 (consumed a d) (heldTags d 1)) :
    run post s x 168 16 (range a d) (fullTags d t) := by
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
    (next : run post s x 169 4 (shiftedKeyTable a d) (heldTags d 1)) :
    run post s x 169 0 (consumed a d) (heldTags d 1) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem moveKeyTable (h : Running d (src a) page s x)
    (r : Fits page a.keyCell a.valCell a.keyTarget)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.keyCell a.valCell a.keyTarget
      Running d (src a) p (update s p) y →
      run post (update s p) y 169 4 (shiftedKeyTable a d) (heldTags d 1)) :
    run post s x 168 2 (beforeKeyTable a d) (heldTags d 0) := by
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
  afterValTable a n (slot (word a.keyCell) :: idle 3 (blank :: blank ::
    slot (word a.valCell) :: idle 4 (blank :: blank ::
      idle 3 (blank :: blank ::
    (xs ++ temp382 (temp421 (heldViews d 0)))))))

private abbrev locals (a : Plan) (d : Data) (xs : Slots) :=
  temp a d (a.valTarget - a.valSlot) (xs ++ [blank, blank])

abbrev readKeyCell (a : Plan) (d : Data) :=
  locals a d (idle 3 [])

abbrev stepKeyTable (a : Plan) (d : Data) :=
  temp a d a.keyTarget (idle 3 [blank, blank])

private abbrev operands (a : Plan) (d : Data) :=
  locals a d [blank, slot (word a.valCell), slot (word a.keyCell)]

private theorem load (lo : a.keyCell < 2 ^ 64) (hi : a.valCell < 2 ^ 64)
    (next : run post s x 158 8 (operands a d) (heldTags d 0)) :
    run post s x 158 3 (locals a d (idle 3 [])) (heldTags d 0) := by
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

private abbrev gap (a : Plan) := slot (word (a.valCell - a.keyCell))

private theorem distance (hi : a.valCell < 2 ^ 64) (order : a.keyCell ≤ a.valCell)
    (next : run post s x 159 1
      (locals a d [gap a, slot (word a.valCell), slot (word a.keyCell)])
      (heldTags d 0)) :
    run post s x 158 8 (operands a d) (heldTags d 0) := by
  have lo := Nat.lt_of_le_of_lt order hi
  have fit := Nat.lt_of_le_of_lt (Nat.sub_le a.valCell a.keyCell) hi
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
    (next : run post s x 159 3 (locals a d [gap a, .dead, .dead]) (heldTags d 0)) :
    run post s x 159 1
      (locals a d [gap a, slot (word a.valCell), slot (word a.keyCell)])
      (heldTags d 0) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem subtract (base : (a.valTarget - a.valSlot) < 2 ^ 64)
    (size : a.valCell - a.keyCell ≤ (a.valTarget - a.valSlot))
    (next : run post s x 160 2 (stepKeyTable a d) (heldTags d 0)) :
    run post s x 159 3 (locals a d [gap a, .dead, .dead]) (heldTags d 0) := by
  have len := Nat.lt_of_le_of_lt size base
  have fit : a.keyTarget < 2 ^ 64 :=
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

theorem advanceKeyTable (order : a.keyCell ≤ a.valCell)
    (stop : a.valCell ≤ (a.valTarget - a.valSlot)) (base : (a.valTarget - a.valSlot) < 2 ^ 64)
    (next : run post s x 160 2 (stepKeyTable a d) (heldTags d 0)) :
    run post s x 158 3 (readKeyCell a d) (heldTags d 0) := by
  have hi := Nat.lt_of_le_of_lt stop base
  have lo := Nat.lt_of_le_of_lt order hi
  have size := Nat.le_trans (Nat.sub_le a.valCell a.keyCell) stop
  exact load lo hi (distance hi order (clear (subtract base size next)))

end InsertTail
