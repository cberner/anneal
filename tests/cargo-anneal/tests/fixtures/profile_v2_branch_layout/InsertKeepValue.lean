-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertMoveValue

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open LeafSlice (putLive)
open EditTail (idle blank)

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

private abbrev result (a : Plan) (d : Data) (xs : Slots) :=
  afterValueRange a a.endValue (idle 6 (xs ++ idle 2 (blank :: idle 10
    (blank :: .dead :: at250 (views d 2)))))

abbrev valueNarrow (a : Plan) (d : Data) (j : Nat) (len : LocalSlot) :=
  afterValueRange a j (idle 6 (slot (WriterArray.u32 a.endValue) :: .dead ::
    .dead :: len :: .dead :: blank :: idle 10
      (blank :: .dead :: at250 (views d 2))))

private theorem load (fit : a.endValue < 2 ^ 64)
    (next : run post s x 105 8
      (result a d [blank, blank, slot (word a.endValue)]) (savedTags 2)) :
    run post s x 105 4 (shiftedValue a d) (savedTags 2) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl (by rfl) (by rfl) ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (by rfl) (word_ok fit)
    (putLive (by rfl) (by rfl)) (by rfl) ?_
  refine runEq (s := s) (x := x) next ?_ ?_
  · apply grid <;> rfl
  · exact skipNone (by rfl) rfl

private theorem convert (small : a.endValue < 4294967296)
    (next : run post s x 107 1 (valueNarrow a d a.endValue .dead) (savedTags 2)) :
    run post s x 105 8
      (result a d [blank, blank, slot (word a.endValue)]) (savedTags 2) := by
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

private theorem length (h : Running d (src a) page s x)
    (small : a.val.length < 2 ^ 63)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 108 1
        (valueNarrow a d a.endValue (slot (word a.val.length))) (savedTags 2)) :
    run post s x 107 1 (valueNarrow a d a.endValue .dead) (savedTags 2) := by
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

private theorem subLength (size : a.val.length ≤ a.endValue)
    (hi : a.endValue < 2 ^ 64)
    (next : run post s x 109 2 (valueNarrow a d a.valPos .dead) (savedTags 2)) :
    run post s x 108 1
      (valueNarrow a d a.endValue (slot (word a.val.length))) (savedTags 2) := by
  have lo := Nat.lt_of_le_of_lt size hi
  have fit : a.valPos < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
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

theorem keepValueEnd (h : Running d (src a) page s x)
    (small : a.endValue < 4294967296) (size : a.val.length ≤ a.endValue)
    (next : ∀ y, Running d (src a) page s y →
      run post s y 109 2 (valueNarrow a d a.valPos .dead) (savedTags 2)) :
    run post s x 105 4 (shiftedValue a d) (savedTags 2) := by
  have hi : a.endValue < 2 ^ 64 := Nat.lt_trans small (by decide)
  have fit : a.val.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt size (Nat.lt_trans small (by decide))
  exact load hi (convert small (length h fit fun y hy =>
    subLength size hi (next y hy)))

end InsertTail
