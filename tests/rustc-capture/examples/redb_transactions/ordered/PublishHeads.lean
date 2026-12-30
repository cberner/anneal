-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectoryHeads

namespace MVCC.PublishHeads
open Reclaim Isolation PublicMap DirectoryHeads

-- Publication may happen twice. A failure after the first memory
-- install keeps its user tree. The epilogue can replace only the
-- system tree and the id of the new user snapshot.
def Law :=
  ∀ f x, Valid (api f) x → Head f x →
    (∀ w j m, Actions (api f).config none x.work j →
      Head f (discard x w (.before m) j.disk)) ∧
    (∀ w r y, Driver.Cancel (api f) x w r y → Head f y) ∧
    ∀ w offered quick req y, x.active w →
      Driver.Call (api f) x w offered quick req y → Head f y

end MVCC.PublishHeads
