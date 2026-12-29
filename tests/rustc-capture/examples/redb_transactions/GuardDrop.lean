-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MemoryOps
import Delayed

namespace MVCC.GuardDrop
open Reclaim Isolation MemoryOps

-- The remove guard does not free its page. Keep the borrow across
-- the interval, including reads through a newly registered snapshot.
-- Recheck the shard and filter at destruction, when the leaf write
-- and the change to the private map actually take place.
def Law :=
  ∀ M (a : Api M) x es y (w : Draft M) p first last,
    Laws a → Valid a x → x.active w →
    Aligned a.config x.work first → Aligned a.config y.work last →
    allowed first p .remove true = some .edit → Delayed.Interval a p x es y →
    History a x es y ∧ y.store p = x.store p ∧
    allowed last p .remove true = some .edit ∧
    (∀ raw : Blob, Pages.capacity a.config.size p = raw.length →
      Call a.config y.work last (y.work.write p raw) last (some p)) ∧
    ∃ v, y.active v ∧ v.version.user.id = w.version.user.id ∧
      v.version.user.data = w.version.user.data ∧ Delayed.Release a x es y p v

end MVCC.GuardDrop
