-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveBatch
import LivePinsClient

namespace MVCC.SaveBatch.Client
open LivePins.Client

-- Both kinds of savepoint, a reader and two deferred ancestors
-- share id 5. Settling the staged creation and deletion loses one
-- persistent reference. Then dropping the ephemeral guard loses
-- just one more, without releasing the still-shared lock.
theorem stagedPair (law : Law) (commit : Bool) :
    Batch Persistent 4 1 4 0 1 true ∧
    Batch Active 4 0 3 0 1 false ∧
    Persistent 4 0 ∧ Active 3 0 ∧ ¬Batch Active 4 0 2 0 1 false := by
  have db : Batch Persistent 4 1 4 0 1 true := by
    have settled := (law.1 _ r staged 5 [7, 6]).settle commit 5
    cases commit <;> exact settled
  have guard : Batch Active 4 0 3 0 1 false := by
    have dropped := (law.1 _ r (staged.settle commit) 5 [7, 6]).drop 0 5
    cases commit <;> exact dropped (by decide)
  exact ⟨db, guard, db.2 0 (by decide), guard.2 0 (by decide), fun wrong => by
    have bad : (4 : Nat) = 3 := wrong.1.1
    cases bad⟩

end MVCC.SaveBatch.Client
