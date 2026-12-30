-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageHistory

namespace MVCC.PageHistory.Client
open PageEvents
open Update.Descent.Versioned (Returned)

-- Identical images still occupy separate positions. The preexisting
-- prefix is outside this invocation's measured interval.
theorem repeated (law : Law) {base c q} (d : Delivery)
    (returned : Returned (backend base) c q (record [d] [d, d, d]) [d, d, d]) :
    q.requests.length = 2 ∧ q.requests.length ≠ 1 ∧ q.requests.length ≠ 3 := by
  have count : 2 = q.requests.length := (law.2 _ _ _ [d] [d, d, d] returned).2.1
  rw [← count]
  decide

theorem noSubstitution (law : Law) {base c q} {old other : Delivery}
    (different : other ≠ old) :
    ¬Returned (backend base) c q (record [old] [other]) [other] := by
  intro returned
  have eq : [other] = [old] := (law.2 _ _ _ [old] [other] returned).1
  exact different (List.cons.inj eq).1

end MVCC.PageHistory.Client
