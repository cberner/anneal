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

abbrev keyMove (a : Plan) (d : Data) (n : Nat) (xs : Slots) :=
  afterKeyRange a a.endKey (xs ++
    idle 5 (blank :: idle 10 (blank :: .dead :: at281 (views d n))))

abbrev beforeKey (a : Plan) (d : Data) :=
  keyMove a d 3 (idle 6 [])

abbrev shiftedKey (a : Plan) (d : Data) :=
  keyMove a d 4 (idle 6 [])

private abbrev borrowed (a : Plan) (d : Data) :=
  keyMove a d 4
    [slot .unit, slot (view d.page), .dead, .dead, .dead, .dead]

private abbrev fullTags (t : Nat) := (savedTags 4).set 258 (tag t)

private theorem borrow (live : Running d (src a) page s x)
    (next : ∀ y t, Running d (src a) page s y → Owner y t →
      run post s y 115 6 (borrowed a d) (fullTags t)) :
    run post s x 115 2 (beforeKey a d) (savedTags 3) := by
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
  keyMove a d 4 [slot .unit, slot (view d.page), blank,
    slot (word a.keyStart), slot (word a.valStart), .dead]

private theorem bounds (lo : a.keyStart < 2 ^ 64) (hi : a.valStart < 2 ^ 64)
    (next : run post s x 115 11 (ends a d) (fullTags t)) :
    run post s x 115 6 (borrowed a d) (fullTags t) := by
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
  keyMove a d 4 [slot .unit, slot (view d.page),
    withinRange a.keyStart a.valStart, .dead, .dead, slot (word a.endKey)]

private abbrev paired (a : Plan) (d : Data) :=
  keyMove a d 4 [slot .unit, slot (view d.page),
    withinRange a.keyStart a.valStart, blank, blank, .dead]

private theorem pair (lo : a.keyStart < 2 ^ 64) (hi : a.valStart < 2 ^ 64)
    (next : run post s x 115 12 (paired a d) (fullTags t)) :
    run post s x 115 11 (ends a d) (fullTags t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange lo hi (moved rfl rfl rfl rfl)
      (moved rfl rfl rfl rfl)) rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private theorem destination (fit : a.endKey < 2 ^ 64)
    (next : run post s x 115 16 (range a d) (fullTags t)) :
    run post s x 115 12 (paired a d) (fullTags t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) (skipNone (by rfl) rfl))

private abbrev consumed (a : Plan) (d : Data) :=
  keyMove a d 4 [slot .unit, blank, blank, .dead, .dead, blank]

private theorem shift (h : Running d (src a) page s x) (own : Owner x t)
    (r : Fits page a.keyStart a.valStart a.endKey)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.keyStart a.valStart a.endKey
      Running d (src a) p (update s p) y →
      run post (update s p) y 116 0 (consumed a d) (savedTags 4)) :
    run post s x 115 16 (range a d) (fullTags t) := by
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
    (next : run post s x 116 4 (shiftedKey a d) (savedTags 4)) :
    run post s x 116 0 (consumed a d) (savedTags 4) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem moveKey (h : Running d (src a) page s x)
    (r : Fits page a.keyStart a.valStart a.endKey)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.keyStart a.valStart a.endKey
      Running d (src a) p (update s p) y →
      run post (update s p) y 116 4 (shiftedKey a d) (savedTags 4)) :
    run post s x 115 2 (beforeKey a d) (savedTags 3) := by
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
  {a : Plan} {page : Bytes}

private abbrev result (a : Plan) (d : Data) (xs : Slots) :=
  afterKeyRange a a.endKey (idle 6 (xs ++ idle 2 (blank :: idle 10
    (blank :: .dead :: at281 (views d 4)))))

abbrev keyNarrow (a : Plan) (d : Data) (j : Nat) (len : LocalSlot) :=
  afterKeyRange a j (idle 6 (slot (WriterArray.u32 a.endKey) :: .dead ::
    .dead :: len :: .dead :: blank :: idle 10
      (blank :: .dead :: at281 (views d 4))))

private theorem load (fit : a.endKey < 2 ^ 64)
    (next : run post s x 116 8
      (result a d [blank, blank, slot (word a.endKey)]) (savedTags 4)) :
    run post s x 116 4 (shiftedKey a d) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem convert (small : a.endKey < 4294967296)
    (next : run post s x 118 1 (keyNarrow a d a.endKey .dead) (savedTags 4)) :
    run post s x 116 8
      (result a d [blank, blank, slot (word a.endKey)]) (savedTags 4) := by
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.intTryFrom _ _ small) rfl (WriterArray.success_ok small)
    (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (argument rfl rfl rfl rfl rfl) rfl rfl
    (WriterArray.resultUnwrap _ _ small) rfl (WriterArray.u32_ok small)
    (putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private abbrev activated (a : Plan) (d : Data) :=
  afterKeyRange a a.endKey (idle 6 (slot (WriterArray.u32 a.endKey) ::
    .dead :: .dead :: blank :: blank :: blank :: idle 10
      (blank :: .dead :: at281 (views d 4))))

private theorem activate
    (next : run post s x 118 3 (activated a d) (savedTags 4)) :
    run post s x 118 1 (keyNarrow a d a.endKey .dead) (savedTags 4) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem length (h : Running d (src a) page s x)
    (small : a.key.length < 2 ^ 63)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 119 1
        (keyNarrow a d a.endKey (slot (word a.key.length))) (savedTags 4)) :
    run post s x 118 1 (keyNarrow a d a.endKey .dead) (savedTags 4) := by
  refine activate ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (keyTag h))
      (LeafTypes.sliceRef (keySource h) small) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y ok more active
  have hy := h.extend ok more
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (WriterSource.length ok (keySource h) small active _)
    (word_ok (Nat.lt_trans small (by decide))) (putLive rfl rfl) ?_
  intro z valid kept
  have hz := hy.extend valid kept
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := z) (next z hz) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem subLength (size : a.key.length ≤ a.endKey)
    (hi : a.endKey < 2 ^ 64)
    (next : run post s x 120 2 (keyNarrow a d a.keyPos .dead) (savedTags 4)) :
    run post s x 119 1
      (keyNarrow a d a.endKey (slot (word a.key.length))) (savedTags 4) := by
  have lo := Nat.lt_of_le_of_lt size hi
  have fit : a.keyPos < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub hi lo size))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem keepKeyEnd (h : Running d (src a) page s x)
    (small : a.endKey < 4294967296) (size : a.key.length ≤ a.endKey)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 120 2 (keyNarrow a d a.keyPos .dead) (savedTags 4)) :
    run post s x 116 4 (shiftedKey a d) (savedTags 4) := by
  have hi : a.endKey < 2 ^ 64 := Nat.lt_trans small (by decide)
  have fit : a.key.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt size (Nat.lt_trans small (by decide))
  exact load hi (convert small (length h fit fun y hy =>
    subLength size hi (next y hy)))

end InsertTail
