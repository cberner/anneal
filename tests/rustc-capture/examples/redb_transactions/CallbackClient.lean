-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Callbacks

namespace MVCC.Callbacks.Client

def initial := Unpersisted.extend Unpersisted.clear 7 false [3, 8] [8, 3]

-- Rows mix pending and durable pages. The volatile predicate is
-- stateful. Repeating a call on a removed page must retain it, so a
-- duplicate cannot cause a second call to the memory free routine.
theorem mixed :
    (row .deferred .data initial [3, 5, 8]).map RowResult.freed = some [3, 8] ∧
    (row .deferred .data initial [3, 5, 8]).map RowResult.kept = some [5] ∧
    (row .deferred .system initial [3, 5, 8]).map RowResult.kept = some [5] ∧
    (row .immediate .data initial [3, 5, 8]).map RowResult.kept = some [] ∧
    (row .deferred .data initial [3, 3]).map RowResult.freed = some [3] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end MVCC.Callbacks.Client
