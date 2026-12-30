-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BatchHistory

namespace MVCC.BatchHistory.Client
open Reclaim Isolation PublicMap LiveDriver

theorem retained (law : Law) :
    ∃ (f : File) (x : GuardOps.State) (s : ServiceOps.State) (xs : List Item)
        (z : GuardOps.State) (v : ServiceOps.State),
      Replay f x s xs z v RangeLog.blank RangeLog.blank ∧ z.now = 2 ∧
      QueueIndex.retired z.disk .data 400 = some ⟨1, 1⟩ ∧ Live z.store 400 := by
  obtain ⟨f, x, s, _, _, _, _, _, z, v, _, _, _, proof, _, now,
    _, _, _, _, _, _, _, _, _, result⟩ := law
  exact ⟨f, x, s, _, z, v, proof, now, result⟩

end MVCC.BatchHistory.Client
