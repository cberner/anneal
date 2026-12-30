-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SavedSpace
import RollbackOpsClient

namespace MVCC.SavedSpace.Client
open FileGrowth RollbackOps.Client
open BitmapPool.Client (full pair)

def format : Format := ⟨64, 2, 1⟩
def fullRegion : Layout := ⟨1, 0⟩
def tail : Layout := ⟨0, 1⟩

-- The last full region can become a trailing partial region.
-- Only the right half must disappear from the free set.
theorem cut : Cuts format fullRegion tail BitmapPool.Client.initial single.bitmap := by
  have listed : BitmapPool.Lists full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  refine ⟨BitmapPool.Client.initial, ?_,
    .more (p := Pages.page 1) rfl (.split rfl (.mark rfl)) .endAt⟩
  intro p
  refine ⟨fun free => ⟨free, ?_⟩, And.left⟩
  have eq := List.eq_of_mem_singleton (((listed.clear pair) p).mp free)
  rw [eq]
  exact Nat.le_refl _

-- Dropping the second bitmap does not require allocating any of
-- its holes. Even an entirely busy region can be discarded.
theorem busy : Cuts format ⟨2, 0⟩ fullRegion full full :=
  ⟨full, fun _ => ⟨(fun h => by cases h), And.left⟩, .endAt⟩

theorem width : inside format fullRegion 0 1 ∧ ¬inside format tail 0 1 := by
  refine ⟨.inr ⟨rfl, Nat.lt_succ_self _⟩, ?_⟩
  rintro (lt | ⟨_, past⟩)
  · exact Nat.not_lt_zero _ lt
  exact Nat.lt_irrefl 1 past

end MVCC.SavedSpace.Client
