-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueJournal
import QueueStoreClient

namespace MVCC.QueueJournal.Client
open QueueStore

-- An empty pagination key is observable by get, but does not set
-- the system flag. Requeueing only a restored allocation sets data.
theorem work :
    (flags ⟨[], []⟩ [[]]).more = false ∧
    (flags ⟨[], [11]⟩ [[]]).data = true ∧
    (flags ⟨[], []⟩ [[7], []]).system = true ∧
    (QueueStore.Client.diverted.map fun result =>
      (flags ⟨[], []⟩ result.2).system) = some true ∧
    QueueIndex.unique ([2, 3] ++ [3, 4]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end MVCC.QueueJournal.Client
