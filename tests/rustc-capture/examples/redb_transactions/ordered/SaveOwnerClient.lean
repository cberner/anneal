-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveOwner

namespace MVCC.SaveOwner.Client
open Reclaim SaveGuard DeviceCall

-- A persistent handle may coexist with a reader of the same
-- transaction. It cannot consume that reader's reference.
theorem noRelease (law : Law) {x : GuardOps.State} (ok : x.tracker.saves.Ordered)
    {p} (mem : p ∈ x.tracker.saves.live) (persistent : p.persistent = true)
    {M N} {i : Invocation M State} {j : Invocation N State} {c}
    (drop : Started (handle (key p) false) i) (release : Started (guard c) j)
    (agrees : field (i.view.read i.input.after) = .guard (Slots.bit c)) :
    c = false ∧ (j.view.read j.input.after).events = [] := by
  have pair := ((law x ok).drop p mem).1
  rw [persistent] at pair
  exact pair.paired _ _ _ _ _ drop release agrees

end MVCC.SaveOwner.Client
