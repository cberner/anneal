-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimLiveClient
import TrimRunProof
import DurableLiveProof

namespace MVCC.TrimLive
open Reclaim Isolation PublicMap TrimPolicy TrimTurns TypedCalls
open GuardOps (State)

variable {f : File} {x y : State} {s z t out : ServiceOps.State} {a : DurableLive.Input}
  {l h : Layout} {ps : List Nat} {b : Attempt}

theorem replay {d mode log} (ready : TrimCut.Ready d z l) (raw : Ran mode log z l t h) :
    Actual d mode log z l t h ∧ TrimCut.Ready d t h ∧ TrimCut.Remains z t h ∧
      (changed log = true → TrimCut.strict l h) ∧
      t = z.resized t.alloc.bitmap t.alloc.free ∧ TrimRun.Extend d z t := by
  cases mode with
  | none =>
    cases log with
    | some => cases raw
    | none =>
      obtain ⟨rfl, rfl⟩ := raw
      exact ⟨⟨rfl, rfl⟩, ready, fun _ _ =>
        ⟨fun hit => ⟨hit, (ready.inside hit).2⟩, And.left⟩,
        (fun e => by cases e), rfl, fun _ _ _ _ _ _ _ _ past => past⟩
  | some force =>
    cases log with
    | none => cases raw
    | some pair =>
      obtain ⟨turn, call⟩ := pair
      obtain ⟨steps, used⟩ := raw
      obtain ⟨done, _, seen⟩ := TrimRun.law.1 _ _ _ _ _ _ _ ready steps
      exact ⟨⟨done, seen _ used⟩, done.ready, done.retains, done.strict, done.fields,
        done.service⟩

theorem prepared (prior : Prior f x s a z)
    (fields : a.flush.closed = z.resized a.flush.closed.alloc.bitmap a.flush.closed.alloc.free)
    (extend : TrimRun.Extend (disk a) z a.flush.closed) :
    a.flush.SystemBatch f x s .immediate := by
  unfold FlushCalls.Input.SystemBatch
  rw [fields]
  refine ⟨prior.loaded, prior.clear, prior.scan, ?_, prior.system, ?_⟩
  · rw [← fields]
    exact extend _ _ _ _ _ _ rfl rfl prior.operations
  · cases prior.rows with
    | durable r rows system log data sent => exact .durable r rows system log data sent

theorem shrank (error : b.route.error = some .resize) : changed b.log = true := by
  obtain ⟨m, two, log, exit, ok⟩ := b
  cases exit with
  | write => cases error
  | disk e =>
    change some e = some Publication.Error.resize at error
    cases Option.some.inj error
    exact (Bool.and_eq_true_iff.mp ok).2

theorem failed {p} (call : DurableLive.Service f x a ps p y out)
    (error : p.error = some .resize) :
    out = a.flush.closed ∧ y.db.header = x.db.header ∧ y.db.invalid = true := by
  cases call with
  | disk => exact ⟨rfl, rfl, Bool.or_true _⟩
  | write => cases error

theorem law (driver : PublicDriver.Law) (drafts : DraftPages.Law) : Law := by
  intro f x s a z l h b ps y out ready tracked raw
  obtain ⟨actual, ok, positions, strict, fields, service⟩ := replay raw.ready raw.run
  have system := prepared raw.prior fields service
  have done := DurableLive.derive driver drafts ready tracked raw.user system
    raw.pending raw.service raw.stack
  exact ⟨actual, ok, positions,
    ⟨raw.user, system, raw.pending, ps, b.route, raw.service, raw.stack⟩, done,
    fun error => ⟨strict (shrank error), failed raw.service error⟩⟩

end MVCC.TrimLive
