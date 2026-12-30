-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageRoutesClient
import RequestTrace
import EntryRelease

namespace MVCC.PageRoutes
open PublicMap PageEvents

theorem law (requests : PageRequests.Law) (tables : TableEvents.Law) : Law := by
  intro f now id h x r e result v j y ok aligned op
  have finished := tables _ _ _ _ _ _ _ _ _ _ _ ok aligned op
  obtain ⟨q, due, pending, _, generated, _, _, writes, _, owed, _, guard, rest, _⟩ :=
    finished.caller
  obtain ⟨a, _, _, _, accepted, _, _, rfl⟩ := op.legal
  have prepared := requests f a.base a.before a.supply _ _ q
    accepted.table accepted.space generated
  exact ⟨q, due, pending, generated, owed, guard, prepared,
    trace (writes.append rest) op.suffix op.memory ok aligned accepted.cache
      accepted.table.live (grants prepared guard)⟩

end MVCC.PageRoutes
