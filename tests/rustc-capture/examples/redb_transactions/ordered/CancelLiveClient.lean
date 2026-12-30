-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelLive
import Init.Data.List.Perm

namespace MVCC.CancelLive.Client
open Reclaim Isolation PublicMap
open GuardOps (State)

theorem lostResize (law : Law) {f x s a t}
    (ready : PublicDriver.Ready f x s)
    (run : Legal f x s a ⟨.explicitAbort, false, some true⟩ t) :
    let y := a.endAt x ⟨.explicitAbort, false, some true⟩
    y.db.repair = true ∧ (∀ p, p ∈ a.work.ledger.members → y.store p = none) ∧
      ∀ g i, FileSpace.unused t.free g i ↔ RollbackOps.returned a.alloc a.order g i := by
  have got := law.1 _ _ _ _ _ _ ready run
  refine ⟨?_, (fun p mem => got.result.2.2.2.2.2.2.2 p (got.order.mem_iff.mpr mem)), got.space⟩
  change _ = true
  rw [got.result.2.2.1]
  cases x.db.repair <;> rfl

theorem stagedDelete (law : Law) {f x s a r t p}
    (ready : PublicDriver.Ready f x s) (run : Legal f x s a r t)
    (live : p ∈ x.tracker.saves.live) (_deleted : p.name ∈ x.tracker.saves.deleted)
    (older : p.name ∉ x.tracker.saves.created) :
    p ∈ (a.endAt x r).tracker.saves.live :=
  (((law.1 _ _ _ _ _ _ ready run).saves.2.2 p).mpr ⟨live, .inr older⟩)

end MVCC.CancelLive.Client
