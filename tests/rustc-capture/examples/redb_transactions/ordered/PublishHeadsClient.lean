-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishHeads

namespace MVCC.PublishHeads.Client
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)

-- Even a failed pending-commit lookup publishes the user tree.
theorem afterLookup (law : Law) {f : File} {x : State} {w : Draft Rows}
    (ok : Valid (api f) x) (h : Head f x) (live : x.active w)
    (b : Flush) (quick : Bool) (mode : allowed x .deferred)
    (ready : Prepared (api f) x w (.normal .deferred) b)
    (full : Driver.Loops.Executed x .deferred b) :
    Head f (install x w (.normal .deferred) b true) :=
  (law f x ok h).2.2 _ _ _ _ _ live (.lookup b quick mode ready full)

end MVCC.PublishHeads.Client
