-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushPages

namespace MVCC.FlushPages.Client
open Reclaim Isolation PublicMap
open GuardOps (State)

theorem kept (law : Law) {f : File} {x : State} {w s table m i b out log p}
    (batch : Batch f x w s table m i b out log) (hit : User f x w p)
    (released : b.released p = true) : False := by
  have checked := law _ _ _ _ _ batch.loaded
  have both := (checked.1 _ hit).2.2.2 _ batch.clear
  exact (((checked.2 _ _ _ _ _ batch).1 p).mp released).elim both.1 both.2

theorem submit (law : Law) {f : File} {x : State} {w s r slot j t i b out m log}
    (history : DraftPages.Saved f x r slot j)
    (batch : Batch f (x.flushed w r j) (Writers.finishData w r j.ledger.members)
      (NativePrepare.shut t s) (slot.getD none) m i b out log) :
    NativeDispatch.Full (api f) (x.flushed w r j) (Writers.finishData w r j.ledger.members)
      (NativePrepare.shut t s) m (i.label b) out :=
  ((law _ _ _ _ _ batch.loaded).2 _ _ _ _ _ batch).2 history

-- A relocated table may use an untracked destination. Even with a
-- system default, the selected tree wins. Both queues must reject it.
def moved : Index := ⟨none, some ⟨⟨0, 1, 0⟩, [], []⟩, []⟩

theorem rejected (raw : Flush) (t : MemoryOps.State) :
    (moved.label { raw with owner := fun _ => .system }).owner 1 = .data ∧
    moved.clear { t with deferred := [1], metadata := [] } = false ∧
    moved.clear { t with deferred := [], metadata := [1] } = false ∧
    moved.clear { t with deferred := [0], metadata := [2] } = true := ⟨rfl, rfl, rfl, rfl⟩

end MVCC.FlushPages.Client
