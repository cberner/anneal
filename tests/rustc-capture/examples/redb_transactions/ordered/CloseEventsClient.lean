-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CloseEvents

namespace MVCC.CloseEvents.Client
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)

-- An error before the directory closes cannot discard the previous
-- primary directory. The partial allocations may be lost.
theorem early (law : Law) {f : File} {x : State} {s : ServiceOps.State}
    {w : Draft Rows} {j t} (ok : Valid (api f) x) (service : NativeDispatch.Usable (api f) x s)
    (valid : Head f x) (active : x.active w) (closed : x.db.leak ≠ .openTable)
    (ops : MemoryOps.Run (api f).config x.work s.alloc j t) :
    OrderedTrees.Directory f j.disk.arena.store x.current.user.root :=
  let path := (law _ _ _ ok service valid).1 _ _ _ _ _
    (.directory false .immediate active (fun h => by cases h) closed ops)
  path.2.1.current

end MVCC.CloseEvents.Client
