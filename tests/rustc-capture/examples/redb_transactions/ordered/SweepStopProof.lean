-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepStopClient

namespace MVCC.SweepStop
open Reclaim Isolation Driver Driver.Loops PublicMap
open GuardOps (State)

variable {x y : State} {s t : ServiceOps.State} {e : ReturnCode.Early} {b : Flush} {n : Nat}
  {f : File} {w : Draft Rows} {m : Durability} {st : EarlyCalls.Stage} {i : Option Scan}

theorem seen (recent : Unpersisted.Matches x.window.durable x.disk s.pending)
    (h : Started i x s e b n) : Seen i x s e b n := by
  cases i with
  | none =>
    obtain ⟨skip, rest⟩ := h
    refine ⟨?_, skip⟩
    rw [EarlyLive.Progress, skip]
    exact rest
  | some a =>
    obtain ⟨ok, start, stores⟩ := h
    obtain ⟨q, p, done⟩ := SweepHandoff.returned recent start
    refine ⟨?_, ok, q, p, done, stores⟩
    have stack := done.stack
    unfold Fits at ok
    unfold EarlyLive.Progress
    cases c : stage e <;> rw [c] at ok
    · cases ok
    · cases j : a.calls.stop e.mode a.site with
      | none => exact False.elim (ok j)
      | some k =>
        rw [j] at stack
        exact ⟨k, a.tables.stack q p, stack, stores⟩
    · rw [ok] at stack
      exact ⟨a.tables.stack q p, stack, stores⟩

theorem supplyService (service : EarlyLive.Service f x s n w m st y t) :
    ∃ i, Service i f x s n w m st y t := by
  cases service with
  | directory live mode closed ops => exact ⟨none, rfl, .directory live mode closed ops⟩
  | record user ops => exact ⟨none, rfl, .record user ops⟩
  | prepare b e user mode stop ops =>
    obtain ⟨scan, start⟩ := supply stop
    exact ⟨scan, trivial, .prepare b e user mode start ops⟩

theorem records (writes : WriteDirectory.Law) (ready : PublicDriver.Ready f x s)
    (service : Service i f x s n w m st y t) :
    EarlyLive.Service f x s n w m st y t ∧
    EarlyLive.WithScan (Seen i) f x s n w m st y t := by
  cases service.2 with
  | directory live mode closed ops =>
    exact ⟨.directory live mode closed ops, .directory live mode closed ops⟩
  | record user ops => exact ⟨.record user ops, .record user ops⟩
  | prepare b e user mode start ops =>
    have delivered := seen (SweepHandoff.pending writes ready user) start
    exact ⟨.prepare b e user mode delivered.1 ops, .prepare b e user mode delivered ops⟩

theorem law (writes : WriteDirectory.Law) : Law :=
  fun _ _ _ _ _ _ _ _ _ => ⟨supplyService, fun _ => records writes⟩

end MVCC.SweepStop
