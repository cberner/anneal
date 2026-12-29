-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceOps
import MemoryOpsClient

namespace MVCC.ServiceOps.Client
open Isolation Reclaim

def g : Stage := ⟨⟨2, 3, [], [3], []⟩, 3,
  .queued ⟨.durable 4, fun _ _ => False⟩, some 2, fun _ => False⟩

def pending : State :=
  ⟨MemoryOps.Client.init, Unpersisted.extend Unpersisted.clear 3 true [0] []⟩

-- An irreversible writer adopts the epilogue page once. Its
-- uncommitted predicate flips while the filter remains conservative.
theorem adoption :
    owns g pending [0] ∧ claimed pending [0] ∧ ¬claimed pending [0, 0] ∧
    ¬owns { g with irreversible := none } pending [0] ∧
    Shards.contains pending.alloc.privateSet 0 = false ∧
    Shards.contains (pending.adopt 0).alloc.privateSet 0 = true ∧
    (pending.adopt 0).pending.pages 0 = false := by
  refine ⟨⟨rfl, .cons (fun _ h => by cases h) .nil, ?_⟩, ⟨rfl, True.intro⟩,
    ?_, (fun h => by cases h), rfl, rfl, rfl⟩
  · intro p
    simp [pending, Unpersisted.extend, Unpersisted.clear]
  · intro both
    have bad := both.2.1
    cases bad

end MVCC.ServiceOps.Client
