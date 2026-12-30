-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepImageClient
import EarlyLive

namespace MVCC.SweepImage
open Reclaim Isolation Driver Driver.Loops

theorem law : Law := by
  intro M x m s stop a tables matchIndex
  have sweep := NativeSweep.law M x
  obtain ⟨d, u, out, run, effects⟩ :=
    sweep.1 m stop a.input s.pending a.data a.system tables matchIndex
  have work := WorkImage.law m d u stop
  have limit := HorizonImage.law x.window (SweepRecords.phase x m)
  constructor
  · obtain ⟨q, ready⟩ := limit.1
    obtain ⟨p, start⟩ := data x s m a
    obtain ⟨is, entry⟩ := work.1
    refine ⟨⟨q, p, is⟩, ready, start, ?_⟩
    intro v w plan
    have same := run.schedule.symm.trans plan
    cases same
    exact entry
  intro T C W A i h
  obtain ⟨t, path⟩ := (HorizonFrames.law x.window (SweepRecords.phase x m)).1
  obtain ⟨p, checked, calls⟩ := copied h.data
  have marks := work.2 T i.marks (h.marks d u run.schedule)
  refine ⟨d, u, out, t, p, limit.2 T i.limit h.limit t path, checked, marks, run, effects, ?_⟩
  intro raw b
  have seen := records (a := a) (s := s) run path calls raw
  have supplied : NativeSweep.Supplied x m stop b :=
    ⟨a.input, s.pending, a.data, a.system, d, u, out, run, rfl⟩
  exact ⟨seen, SweepRecords.seen seen, marks.ids.symm,
    fun done => sweep.2.1 m b (done ▸ supplied), failed supplied⟩

namespace Client

-- The deferred worker can fail during the system pass after all
-- data callbacks. The exact same flush is an early driver input.
theorem interrupted {T C W A} {x : GuardOps.State} {s n a}
    {i : Calls T C W A} {d u out h p}
    (ran : Applied x .deferred s (some n) a i d u out h p) (raw : Flush) (turns) :
    let b := NativeSweep.supply raw a.system d u (some n) out
    i.marks = [] ∧ b.processed = [] ∧ b.extracted = out.released ∧
    EarlyLive.Progress x s .pending b turns ∧ Stopped x .pending b := by
  obtain ⟨input, _, _, _, stop⟩ := ran.result raw
  exact ⟨ran.marks.interrupted (by intro e; cases e), rfl, rfl,
    ⟨n, a.stack h p, input, fun bad => by cases bad⟩,
    (stop .pending rfl (by intro e; cases e)).1⟩

end Client
end MVCC.SweepImage
