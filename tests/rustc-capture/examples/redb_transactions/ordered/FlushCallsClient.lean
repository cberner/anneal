-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushCalls

namespace MVCC.FlushCalls.Client
open GuardOps (State)

theorem retained {x : State} {a : Input} {stack raw data system p k}
    (cut : Cutoff x a .immediate stack)
    (loaded : QueueIndex.Loaded (a.world x) .immediate raw data system)
    (entry : QueueIndex.retired a.work.disk .data p = some k)
    (early : k.id ≤ x.source.id) : QueueIndex.locations data p = [k] := by
  rw [cut.2.2 _ _ _ loaded p k entry, cut.2.1, ite_eq_right (Nat.not_lt.mpr early)]

theorem removed {x : State} {a : Input} {m stack raw data system p k}
    (cut : Cutoff x a m stack)
    (loaded : QueueIndex.Loaded (a.world x) m raw data system)
    (entry : QueueIndex.retired a.work.disk .data p = some k)
    (later : x.source.id < k.id) : QueueIndex.locations data p = [] := by
  rw [cut.2.2 _ _ _ loaded p k entry, cut.2.1, ite_eq_left later]

end MVCC.FlushCalls.Client
