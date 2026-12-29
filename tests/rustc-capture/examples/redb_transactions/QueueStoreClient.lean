-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueStore

namespace MVCC.QueueStore.Client

def pending := Unpersisted.extend Unpersisted.clear 3 false [1, 3, 5] []
def mixed : Feed := ⟨[1, 2, 3], [[4, 5]]⟩
def diverted := defer mixed pending
def q : Durable := ⟨true, [⟨mixed, 7⟩], ⟨[6], [[]]⟩, [7]⟩

-- Distinguish suffix drain, queue extension, deferred diversion,
-- skipped stores and the different retry/repair paths.
theorem test :
    write 2 [1, 2, 3] [[], [4, 5], []] = some [[2, 3], [4, 5], [1]] ∧
    write 2 [1, 2, 3] [[]] = none ∧ write 200 [] [[]] = none ∧
    diverted.map Prod.snd = some [[2, 4]] ∧
    diverted.bind (fun r => r.1.execute pending.pages) = some [1, 3, 5] ∧
    (q.run false).map Reclaim.Queues.pages = some [1, 2, 3, 4, 5, 6, 7] ∧
    (q.run true).map Reclaim.Queues.pages = some [7] ∧
    ({ q with requested := false }.run false).map Reclaim.Queues.pages = some [7] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MVCC.QueueStore.Client
