-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DraftPages

namespace MVCC.DraftPages.Client
open PublicMap Reclaim Isolation
open GuardOps (State)

-- A chain of edits cannot introduce a committed page from another
-- tree just because the page is readable and has the expected row.
theorem inherited (law : Law) {f : File} {pool bits xs x s c}
    (initial : Start f pool bits)
    (path : PublicDriver.Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs x s RangeLog.blank c) {w r binding j t recorded}
    (ready : PublicDriver.Ready f x s)
    (close : WriteDirectory.Call f x w s r binding j t recorded)
    {p} (visit : On f j (binding.getD none) p) (shared : p ∉ j.ledger.members) :
    Reach (api f).config.links j.disk.arena.store (seed x.source.root) p := by
  have draft := (law f).1 _ _ _ _ _ _ initial path
  have saved := (law f).2 x s ready draft |>.2 _ _ _ _ _ _ close
  exact (saved.2 p visit).resolve_left shared

end MVCC.DraftPages.Client
