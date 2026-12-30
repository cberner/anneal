-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyLive

namespace MVCC.EarlyLive.Client
open Reclaim Isolation PublicMap

theorem sweep (law : Law) {f x s a y t} (ready : PublicDriver.Ready f x s)
    (ok : Legal f x s a y t) (failed : EarlyCalls.decode a.stack = some (.prepare .sweep)) :
    y.db.invalid = true ∧ y.db.header = x.db.header ∧
      Driver.Intermediate (api f) x y a.offer a.quick (.preparation .sweep) := by
  obtain ⟨stage, run, _⟩ := law _ _ _ _ _ _ ready ok
  cases Option.some.inj (run.calls.decoded.symm.trans failed)
  exact ⟨run.invalid, run.header, run.report.2.2⟩

end MVCC.EarlyLive.Client
