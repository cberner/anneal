-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveCounterClient
import DeviceCallProof
import LockImageProof

namespace MVCC.SaveCounter
open DeviceCall

theorem conversion (n k) (room : n + k < 18446744073709551615) :
    Passes (convert n k) 9 := by
  have ok : LockRun.full k 0 = false :=
    decide_eq_false (Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.le_add_left k n) room))
  have query : ReadCode.activeLocks (n + k + 1) (k + 1) = some n :=
    ReadCode.lockCount.2.1 n (k + 1)
  unfold convert
  rw [ok]
  cases n <;> cases k <;> exact ⟨rfl, rfl, rfl, rfl, query, rfl, rfl, rfl⟩

theorem deletion (n k) : Passes (remove n k) 9 := by
  cases k <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law := by
  intro n k
  have links := Links.law.allSaveMir
  exact ⟨fun room => DeviceCall.law _ _ _ links.link_convertPin _ (conversion n k room),
    DeviceCall.law _ _ _ links.link_removePin _ (deletion n k)⟩

end MVCC.SaveCounter
