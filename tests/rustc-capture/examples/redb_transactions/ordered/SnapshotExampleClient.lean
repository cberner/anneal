-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SnapshotExample

namespace MVCC.SnapshotExample.Client
open Isolation PublicMap PublicSnapshot RangeLog

theorem emptyValue (examples : Law) :
    ∃ f x s log y t c table, Survives f x s log y t table x.current.user blank c ∧
      Consult f x y t table c (.point [1]) (.point (some [])) ∧
      ¬Consult f x y t table c (.point [1]) (.point none) := by
  obtain ⟨f, x, s, _, opened, _, _, tested, _⟩ := examples
  obtain ⟨log, y, t, c, table, held, _, _, hit, _⟩ := tested
  obtain ⟨_, _, _, _, _, _, every, _⟩ := opened.2.2
  have law := (every _ _ _ _ _ _ held).legal (.point [1]) (by change 1 < 2 ^ 63; decide)
  refine ⟨f, x, s, log, y, t, c, table, held, hit, ?_⟩
  intro miss
  cases ((law _).mp hit).2.2.trans ((law _).mp miss).2.2.symm

end MVCC.SnapshotExample.Client
