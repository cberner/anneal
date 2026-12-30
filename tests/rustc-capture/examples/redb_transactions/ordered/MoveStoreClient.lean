-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveStore

namespace MVCC.MoveStore.Client
open PublicMap TableBytes Reclaim

-- The move may read an unmapped ancestor and return immediately.
-- Its children must remain unchanged even if they have destinations.
theorem skipped (law : Law) (f : File) (h : Work) (x : MemoryOps.State)
    (p q : Spec.Page) (child : q.valid) :
    let m := Reloc.initial (store h.disk.arena.store)
    store h.disk.arena.store q = Reloc.store (Reloc.fetch m p) q :=
  (law f h x (fun _ => False) _ _ _ (.fetch .nil p)).2.1 q child

end MVCC.MoveStore.Client
