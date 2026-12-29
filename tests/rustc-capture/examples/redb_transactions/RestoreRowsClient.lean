-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RestoreRows
import NativeDispatchProof

namespace MVCC.RestoreRows.Client
open NativePrepare.Client

def memory := Unpersisted.extend (Unpersisted.extend Unpersisted.clear
  3 false [3, 4] [4, 3]) 5 false [6] [6]

-- Persisted id 2, tracked id 3 with a noncanonical set order and
-- a later id 5. The old allocation map is still available on abort.
theorem copies :
    read 1 memory file [3, 5] = some [0, 4, 3, 6] ∧
    read 2 memory file [3, 5] = some [4, 3, 6] ∧
    read 3 memory file [3, 5] = some [6] ∧
    read 5 memory file [3, 5] = some [] ∧
    read 2 (Unpersisted.erase memory 4) file [3, 5] = some [3, 6] ∧
    read 1 memory [([], [])] [3, 5] = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A system push cannot be confused with a restored or retired data
-- page. Neither vector can be replaced by an unrelated empty one.
def reset := { MemoryOps.Client.init with restored := [0, 4, 3, 6] }
def user := reset.queue 7 .data
def both := user.queue 8 .system

theorem vectors :
    QueueJournal.Data.vector (QueueJournal.dataOf both) = [0, 4, 3, 6, 7] ∧
    both.metadata = [8] ∧ ¬QueueJournal.Recorded b both := by
  refine ⟨rfl, rfl, ?_⟩
  intro bad
  have lost := bad 7
  cases lost

end MVCC.RestoreRows.Client
