-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafLocals
import LeafSection

namespace LeafBudget
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace SharedArith
open LeafContext LeafState LeafPlan LeafLocals WriterHeap
open LeafSlice (putLive)

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

/-- Append checks the bytes used since the start of the key section.
Local 112 retains that count when the value table code begins. -/
theorem check (h : Running d (some a) (mid d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (next : ∀ y, Running d (some a) (mid d a) s y → (y.path 1).tip = 2 →
      LeafPlan.run d a s y 50 5 (valueTable d a) (budgetTags d)) :
    LeafPlan.run d a s x 45 4 (budget d a) (budgetTags d) := by
  have stop : k d + a.1.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt p.keyBound p.stored.small) (by decide)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start)
    (putLive rfl rfl) rfl ?_
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafArgument.borrow h .key p.keySmall rfl rfl rfl)
    rfl (putLive rfl rfl) rfl ?_
  intro u vu borrowKey key
  refine WriterSteps.call (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (LeafArgument.length (h.extend vu borrowKey) .key p.keySmall key _)
    (word_ok len) (putLive rfl rfl) ?_
  intro w vw lengthCall
  have measured := borrowKey.trans lengthCall
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start len stop)) (pair_ok stop)
    (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok stop)
    (putLive rfl rfl) rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_

  -- Entry to key_section_start rechecks the builder's page slice. The
  -- key copy left the entire page initialized and its length unchanged.
  refine WriterSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.ready ((h.live tip).extend vw measured)
      rfl rfl rfl) rfl (putLive rfl rfl) rfl ?_
  intro z vz borrowSelf fresh
  have borrowed := measured.trans borrowSelf
  refine LeafCall.invoke h.accessible ((h.live tip).extend vz borrowed)
    (.inr fresh) (LeafSection.run h.ready) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (putLive rfl rfl) ?_
  intro b vb sectionCall
  have returned := borrowed.trans sectionCall
  have bound : d.layout.keys.base ≤ k d + a.1.length :=
    Nat.le_trans p.key.start (Nat.le_add_right _ _)
  have base := Nat.lt_of_le_of_lt bound stop
  have within : usage d a ≤ d.budget := Nat.sub_le_iff_le_add'.mpr p.key.stop
  have used := Nat.lt_of_le_of_lt within p.stored.budget
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub stop base bound)) (pair_ok used)
    (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok used)
    (putLive rfl rfl) rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok used)
    (putLive rfl rfl) rfl ?_
  refine steps 1 rfl ?_

  refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.readBudget h.ready ((h.live tip).extend vb returned)
      rfl rfl rfl) (word_ok p.stored.budget)
    (putLive rfl rfl) rfl ?_
  intro y vy readBudget _
  have test := SharedArith.le used p.stored.budget
  rw [decide_eq_true within] at test
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl test) rfl
    (putLive rfl rfl) rfl ?_
  have xy := returned.trans readBudget
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact steps 3 rfl (next y (h.extend vy xy) ((xy.tip _).trans tip))

end LeafBudget
