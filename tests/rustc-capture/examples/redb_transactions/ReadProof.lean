-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadCode
import SlotProof

namespace MVCC.ReadCode
open Flow TxReadMir

theorem snapshotPaths : SnapshotPaths := ⟨rfl, rfl⟩

theorem registration : Registration := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem references : ReferencePaths := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem guards : GuardPaths := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem counter : Counter := by
  intro n
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  cases n with
  | zero => rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    rfl

theorem lockCount : LockCount := by
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩
  · intro n k
    change (if k ≤ n + k then some (n + k - k) else none) = _
    rw [ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel]
  · intro total k tooMany
    change (if k ≤ total then some (total - k) else none) = _
    rw [ite_eq_right (Nat.not_le.mpr tooMany)]

theorem code : Law :=
  ⟨snapshotPaths, registration, references, guards, counter, lockCount⟩

theorem observe_latest {Map} (h : Header Map) :
    observe h = some (latest h).user := by
  unfold observe
  rw [snapshotPaths.1]
  change (load h).map Version.user = _
  rw [load_latest]
  rfl

end MVCC.ReadCode
