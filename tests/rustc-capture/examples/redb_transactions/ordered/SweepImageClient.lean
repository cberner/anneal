-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepImage
import HorizonImageProof
import ProcessImageProof
import WorkImageProof
import SweepRecordsProof
import NativeSweepProof

namespace MVCC.SweepImage
open Reclaim Isolation Driver Driver.Loops

variable {M C W A : Type} {x : World M} {m : Durability} {s : ServiceOps.State}
variable {a : Tables} {stop d u out}

theorem data (x : World M) (s : ServiceOps.State) (m) (a : Tables) :
    ∃ process : Option ProcessImage.Sample, Started x s a m process := by
  cases m with
  | immediate => exact ⟨none, trivial⟩
  | deferred =>
    obtain ⟨i, h⟩ := ProcessImage.law.1 s.pending (SweepRecords.lo x)
      (SweepRecords.hi x .deferred) a.data
    exact ⟨some i, h⟩

theorem copied {i : Option (ProcessImage.Calls C W A)} (h : Started x s a m i) :
    ∃ p, Callback x s a m i p ∧ SweepRecords.Call x s.pending a.data m p := by
  cases m <;> cases i <;> try contradiction
  · exact ⟨none, trivial, trivial⟩
  · obtain ⟨t, ok⟩ := (ProcessImage.law.2 _ _ _ _ _ _ _ _ h).1
    exact ⟨some t, ok, ok.bound⟩

theorem records {h p}
    (run : NativeSweep.Trace x m stop a.input s.pending a.data a.system d u out)
    (limit : HorizonFrames.Bound x.window (SweepRecords.phase x m) h)
    (callback : SweepRecords.Call x s.pending a.data m p) (raw : Flush) :
    SweepRecords.Bound x m s stop (NativeSweep.supply raw a.system d u stop out)
      (a.stack h p) := by
  have plan := (SweepRecords.planned x m (a.stack h p)).symm.trans run.schedule
  have done := (SweepRecords.applied s.pending stop plan).symm.trans run.calls
  exact ⟨run.loaded, limit, callback, d, u, out, plan, done, rfl⟩

theorem failed {b} (run : NativeSweep.Supplied x m stop b)
    (e : ReturnCode.Early) (mode : e.mode = m)
    (h : match stage e with
       | .skipped => False
       | .failed => stop ≠ none
       | .finished => stop = none) :
    Stopped x e b ∧ NativeSweep.Eligible x m b := by
  subst m
  apply (NativeSweep.law M x).2.2.1
  unfold NativeSweep.Abort
  cases eq : stage e <;> rw [eq] at h
  · cases h
  · cases stop with
    | none => exact False.elim (h rfl)
    | some n => exact ⟨n, run⟩
  · exact h ▸ run

end MVCC.SweepImage
