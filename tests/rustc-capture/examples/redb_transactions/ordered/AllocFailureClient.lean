-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocFailure

namespace MVCC.AllocFailure.Client
open AllocCells DeviceCall PoolFrames

theorem noSubstitute (law : Law) {g n point m e} (legal : Legal g n point)
    {M} {t : AllocEntry.Stack M} (began : Began g n m point e t)
    (other : Nat) (changed : other ≠ e) : ¬ Began g n m point other t := by
  intro swap
  have original := (law _ _ _ legal m e).records _ _ began
  have fresh := (law _ _ _ legal m other).records _ _ swap
  exact changed (Cell.failed.inj (fresh.same.2.2.symm.trans original.same.2.2))

-- A failed write, with and without a retry, follows address
-- calculation, leaves the lock and skips both inserts.
theorem written (law : Law) {g n p} (ok : AllocRun.Sized g n p)
    (m : Method) (grew : Bool) (e : Nat) :
    ∃ t : AllocEntry.Stack (ReplayDevice.Tracked State),
      Began g n m (.write p grew) e t ∧
      (log t.helper).take 2 = [.unlock,
        .write (Buddy.address g.layout (Pages.page p)) (Pages.capacity g.size p) 1] ∧
      .track p ∉ log t.worker ∧ .record p ∉ log t.entry := by
  have valid := law g n (.write p grew) ok m e
  obtain ⟨t, start⟩ := valid.available
  have got := valid.records _ _ start
  refine ⟨t, start, ?_, got.skipped p⟩
  rw [got.helper]
  rfl

end MVCC.AllocFailure.Client
