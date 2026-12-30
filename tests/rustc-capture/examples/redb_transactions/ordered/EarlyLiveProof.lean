-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyLiveClient
import SystemSplitProof
import EarlyCallsProof
import SweepRecordsProof

namespace MVCC.EarlyLive
open Reclaim Isolation PublicMap
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State}
  {w : Draft Rows} {mode : Durability} {stage : EarlyCalls.Stage}

theorem stopped {turns e b} (progress : Progress x s e b turns) :
    SweepRecords.Interrupted x s e b := by
  unfold Progress at progress
  unfold SweepRecords.Interrupted
  cases r : Driver.Loops.stage e with
  | skipped => rw [r] at progress; exact ⟨progress.1, progress.2.1⟩
  | failed =>
    rw [r] at progress
    obtain ⟨k, a, run, _⟩ := progress
    exact ⟨k, a, run⟩
  | finished =>
    rw [r] at progress
    obtain ⟨a, run, _⟩ := progress
    exact ⟨a, run⟩

theorem dispatch {quick turns} (run : Service f x s turns w mode stage y t)
    (ok : stage.possible (ReturnCode.policy quick x.db.repair) = true) :
    (request mode stage).expected = .before mode ∧ y.db.header = x.db.header ∧
      PublicDriver.Invoke f x s (.commit w quick (request mode stage)) y t := by
  cases run with
  | directory live allowed closed ops =>
    exact ⟨rfl, rfl, .commit (.directory quick _ live allowed closed ops)⟩
  | record user ops => exact ⟨rfl, rfl, .commit (.flush user (.record quick ops))⟩
  | prepare b e user allowed stop ops =>
    exact ⟨rfl, rfl, .commit (.flush user (.interrupted b quick e ok allowed
      (SweepRecords.interrupted.mp (stopped stop)) (SystemSplit.early ops)))⟩

theorem law (driver : PublicDriver.Law) : Law := by
  intro f x s a y t ready legal
  obtain ⟨stage, inputs, op⟩ := legal
  have calls := EarlyCalls.seen op
  obtain ⟨exit, header, step⟩ := dispatch (quick := a.quick) inputs op.possible
  have check := (driver f).2 _ _ ready
  have report := (check.1 _ _ _ step).2.1
  refine ⟨stage, ⟨inputs, calls, exit, header, ?_, step, report,
    fun c => check.2 _ _ _ c c (.snoc .nil step (.quiet trivial))⟩, ?_⟩
  · rw [report.2.1.2.1, exit]
    exact Bool.or_true _
  · intro other alt
    exact Option.some.inj ((EarlyCalls.seen alt).decoded.symm.trans calls.decoded)

end MVCC.EarlyLive
