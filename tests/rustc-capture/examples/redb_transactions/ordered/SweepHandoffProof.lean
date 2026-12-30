-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepHandoffClient

namespace MVCC.SweepHandoff
open Reclaim Isolation Driver Driver.Loops PublicMap
open GuardOps (State)

variable {f : File} {x : State} {s : ServiceOps.State} {a : FlushCalls.Input}
  {m : Durability}

theorem supply (system : a.SystemBatch f x s m) : ∃ i, Closing f x s a m i := by
  obtain ⟨d, u, out, plan, calls, same⟩ := (SweepRecords.seen system.scan).scheduled
  obtain ⟨i, ok, _⟩ := sample (s := NativePrepare.shut a.alloc s) (rows := tables a)
    (site := .complete) system.scan.read plan trivial out calls same
  exact ⟨i, system.loaded, system.clear, ok, system.operations, system.system, system.rows⟩

theorem close (writes : WriteDirectory.Law) {i} (ready : PublicDriver.Ready f x s)
    (user : a.User f x s) (start : Closing f x s a m i) :
    ∃ h p, Complete x s a m i h p ∧ (attach a h p).SystemBatch f x s m ∧
      Executed (a.world x) m a.batch := by
  obtain ⟨h, p, run⟩ := returned (pending writes ready user) start.scan
  obtain ⟨d, u, out, plan, calls, eq⟩ := run.seen.scheduled
  have supplied : NativeSweep.Supplied (a.world x) m none a.batch :=
    ⟨_, _, _, _, _, _, _, ⟨run.stack.read, pending writes ready user, plan, calls⟩, eq⟩
  exact ⟨h, p, run, ⟨start.loaded, start.clear, run.stack, start.operations, start.system,
    start.rows⟩, (NativeSweep.full supplied).1⟩

theorem law (writes : WriteDirectory.Law) : Law :=
  ⟨fun _ _ _ _ _ _ _ _ => returned, fun _ _ _ _ _ => ⟨supply, fun _ => close writes⟩⟩

end MVCC.SweepHandoff
