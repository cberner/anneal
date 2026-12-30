-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OwnershipImage
import PageCallsProof
import ShardsClient

namespace MVCC.OwnershipImage.Client
open AllocCells (Geometry)
open MemoryOps (State)

theorem outcome (law : Law) {g low x p M N} {i : Chain M N} {a b}
    (run : Input g low x p i a b) : (Shards.remove x.privateSet p).1 = b :=
  ((PageCalls.law.1 _ _).2.2.1 _).mp (((law.2.2 g low x p).2.2 _ _ i a b run).1)

-- Even with the same shard and atomic bit, the caller must
-- enqueue page 2 and immediately free page 571970.
theorem collision (law : Law) (g : Geometry) (low : Bool) (x : State) :
    let y := { x with privateSet := Shards.Client.one }
    (∃ i : SampleChain, ∃ a, Input g low y 2 i a false) ∧
    (∃ i : SampleChain, ∃ a, Input g low y 571970 i a true) ∧
    ∀ M N (i : Chain M N) a, ¬Input g low y 2 i a true := by
  intro y
  have miss : (Shards.remove y.privateSet 2).1 = false := rfl
  have hit : (Shards.remove y.privateSet 571970).1 = true := rfl
  obtain ⟨i, a, b, first⟩ := (law.2.2 g low y 2).2.1
  obtain ⟨j, c, d, second⟩ := (law.2.2 g low y 571970).2.1
  have l := (outcome law first).symm.trans miss
  have r := (outcome law second).symm.trans hit
  subst b d
  refine ⟨⟨i, a, first⟩, ⟨j, c, second⟩, ?_⟩
  intro M N k e bad
  cases miss.symm.trans (outcome law bad)

end MVCC.OwnershipImage.Client
