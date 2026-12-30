-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderExample

namespace MVCC.ReaderExample.Client

theorem restored (law : Law) : ∃ x : GuardOps.State,
    GuardOps.execute x (.build false) = some (none, GuardOps.references x) ∧
    GuardOps.execute x.acquire (.build false) = some (none, GuardOps.references x.acquire) ∧
    GuardOps.references x x.now = none ∧ GuardOps.references x.acquire x.now = some 1 := by
  obtain ⟨_, _, _, _, _, vacant, first, _, _, _, _, _, one, second⟩ := law
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, before⟩ := first
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, after⟩ := second
  exact ⟨_, before, after, vacant, one⟩

end MVCC.ReaderExample.Client
