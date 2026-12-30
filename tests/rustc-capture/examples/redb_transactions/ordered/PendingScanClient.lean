-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PendingScan

namespace MVCC.PendingScan.Client

-- Ninety misses alone require 540 block advances. The hit still
-- comes from the first eligible live key after those misses.
theorem many (law : Law) :
    ∃ t, Bound [90, 91] (List.range 92) t ∧
      MirView.fold (reply [90, 91]) (.pending (List.range 92)) (t.events.filter relevant) =
        some (.done (some 90)) := by
  obtain ⟨⟨t, ok⟩, done⟩ := law.1 [90, 91] (List.range 92)
  have firstKey : first [90, 91] (List.range 92) = some 90 := by decide
  have seen := (done _ ok).computed
  rw [firstKey] at seen
  exact ⟨t, ok, seen⟩

-- A call that did look past key 3 cannot establish the result for
-- a pending map that contained key 3.
theorem changed {t} (skip : Bound [5] [3, 5] t) : ¬Bound [3, 5] [3, 5] t := by
  intro early
  have eq : [1, 0, 1, 1] = [1, 1] := skip.2.symm.trans early.2
  cases eq

end MVCC.PendingScan.Client
