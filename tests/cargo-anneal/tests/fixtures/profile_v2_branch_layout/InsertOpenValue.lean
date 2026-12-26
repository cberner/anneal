-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertLayout
import InsertMoveValue

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan}

private abbrev summands (a : Plan) (d : Data) :=
  at209 a ([blank, blank, blank, blank, slot (word a.valStart),
    slot (word a.keySlot), blank, .dead, blank, .dead, .dead, blank,
    .dead, .dead, blank] ++ first d)

private abbrev combined (a : Plan) (d : Data) :=
  at209 a ([blank, blank, blank, slot (word (a.valStart + a.keySlot)),
    .dead, .dead, blank, slot (word a.valSlot), blank, .dead, .dead,
    blank, .dead, .dead, blank] ++ first d)

abbrev withTables (a : Plan) (d : Data) :=
  at209 a ([blank, blank, slot (word a.beforeValue), .dead, .dead,
    .dead, blank, .dead, blank, .dead, .dead, blank, .dead, .dead,
    blank] ++ first d)

private abbrev liveSlots (a : Plan) (d : Data) :=
  at209 a ([blank, blank, blank, blank, blank, .dead, blank, .dead,
    blank, .dead, .dead, blank, .dead, .dead, blank] ++ first d)

private abbrev firstSum (a : Plan) (d : Data) :=
  at209 a ([blank, blank, blank, slot (word (a.valStart + a.keySlot)),
    slot (word a.valStart), slot (word a.keySlot), blank, .dead,
    blank, .dead, .dead, blank, .dead, .dead, blank] ++ first d)

private theorem beginSum
    (next : run post s x 98 11 (liveSlots a d) savedRef) :
    run post s x 98 6 (counted a d) savedRef := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact rfl

private theorem prepare (start : a.valStart < 2 ^ 64)
    (slotSize : a.keySlot < 2 ^ 64)
    (next : run post s x 98 14 (summands a d) savedRef) :
    run post s x 98 6 (counted a d) savedRef := by
  refine beginSum ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok start)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok slotSize)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem addFirst (fit : a.valStart + a.keySlot < 2 ^ 64)
    (next : run post s x 99 1 (firstSum a d) savedRef) :
    run post s x 98 14 (summands a d) savedRef := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start size fit))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

private theorem prepareOther (other : a.valSlot < 2 ^ 64)
    (next : run post s x 99 5 (combined a d) savedRef) :
    run post s x 99 1 (firstSum a d) savedRef := by
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok other)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem addTables (fit : a.beforeValue < 2 ^ 64)
    (next : run post s x 100 3 (withTables a d) savedRef) :
    run post s x 98 6 (counted a d) savedRef := by
  have sum : a.valStart + a.keySlot < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) sum
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) sum
  have other : a.valSlot < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  refine prepare start size (addFirst sum (prepareOther other ?_))
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add sum other fit))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private abbrev keyLength (a : Plan) (d : Data) :=
  at209 a ([blank, blank, slot (word a.beforeValue), .dead, .dead,
    .dead, blank, .dead, blank, slot (word a.key.length), .dead, blank,
    .dead, .dead, blank] ++ first d)

private abbrev withKey (a : Plan) (d : Data) :=
  at209 a ([blank, slot (word (a.beforeValue + a.key.length)), .dead,
    .dead, .dead, .dead, blank, .dead, blank, .dead, .dead, blank,
    .dead, .dead, blank] ++ first d)

private abbrev valLength (a : Plan) (d : Data) :=
  at209 a ([blank, slot (word (a.beforeValue + a.key.length)), .dead,
    .dead, .dead, .dead, blank, .dead, blank, .dead, .dead, blank,
    slot (word a.val.length), .dead, blank] ++ first d)

private theorem measureKey (h : Running d (src a) page s x)
    (small : a.key.length < 2 ^ 63)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 101 1 (keyLength a d) savedRef) :
    run post s x 100 3 (withTables a d) savedRef := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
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

private theorem addKey (fit : a.beforeValue + a.key.length < 2 ^ 64)
    (next : run post s x 102 3 (withKey a d) savedRef) :
    run post s x 101 1 (keyLength a d) savedRef := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start size fit))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem measureValue (h : Running d (src a) page s x)
    (small : a.val.length < 2 ^ 63)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 103 1 (valLength a d) savedRef) :
    run post s x 102 3 (withKey a d) savedRef := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.refDeref h.valid (.inr (valTag h))
      (LeafTypes.sliceRef (valSource h) small) rfl rfl rfl)
    rfl (putLive (by rfl) (by rfl)) (by rfl) ?_
  intro y ok more active
  have hy := h.extend ok more
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (WriterSource.length ok (valSource h) small active _)
    (word_ok (Nat.lt_trans small (by decide))) (putLive rfl rfl) ?_
  intro z valid kept
  have hz := hy.extend valid kept
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := z) (next z hz) ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

private theorem addValue (fit : a.endValue < 2 ^ 64)
    (next : run post s x 104 3 (top a a.endValue (first d)) savedRef) :
    run post s x 103 1 (valLength a d) savedRef := by
  have start : a.beforeValue + a.key.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have size : a.val.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start size fit))
    (pair_ok fit) (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.overflow rfl rfl rfl rfl rfl
    (by rfl) (by rfl) (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (TbTrace.moveSum rfl (by rfl) (by rfl)) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · apply grid <;> rfl

theorem dest (h : Running d (src a) page s x)
    (small : a.endValue < 4294967296)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 104 3 (top a a.endValue (first d)) savedRef) :
    run post s x 98 6 (counted a d) savedRef := by
  have hi : a.endValue < 2 ^ 63 := Nat.lt_trans small (by decide)
  have sum : a.beforeValue + a.key.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  have key := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) sum
  have val : a.val.length < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi
  have wide : 2 ^ 63 < 2 ^ 64 := by decide
  exact addTables (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans sum wide))
    (measureKey h key fun y hy =>
      addKey (Nat.lt_trans sum wide) (measureValue hy val fun z hz =>
        addValue (Nat.lt_trans hi wide) (next z hz)))

end InsertTail

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private theorem bounds (lo : a.valStart < 2 ^ 64) (hi : a.valEnd < 2 ^ 64)
    (next : run post s x 104 7 (beforeValue a d) savedRef) :
    run post s x 104 3 (top a a.endValue (first d)) savedRef := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok lo)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok hi)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) (skipNone (by rfl) rfl)

theorem openValue (h : Running d (src a) page s x)
    (small : a.endValue < 4294967296)
    (r : Fits page a.valStart a.valEnd a.endValue)
    (next : ∀ y, let p := LeafEdit.copyWithin page a.valStart a.valEnd a.endValue
      Running d (src a) p (update s p) y →
      run post (update s p) y 105 4 (shiftedValue a d) (savedTags 2)) :
    run post s x 98 6 (counted a d) savedRef := by
  have wide : page.length < 2 ^ 64 := Nat.lt_trans h.small (by decide)
  have hi := Nat.lt_of_le_of_lt r.stop wide
  have lo := Nat.lt_of_le_of_lt r.order hi
  exact dest h small fun y hy => bounds lo hi (moveValue hy r next)

end InsertTail
