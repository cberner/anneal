-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SideWrites

namespace MVCC.SideWrites.Client
open Isolation PublicMap
open GuardOps (State)

-- A staged table need not occur in the directory yet.
theorem staged {f : File} {x : State} {w : Draft Rows} {r p}
    (pending : w.pending = some r) (hit : Reach (api f).tableLinks x.store (seed r) p) :
    ¬Apart f x w p := fun apart => apart.2 r pending hit

end MVCC.SideWrites.Client
