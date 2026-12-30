-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableLiveClient
import DurableCallsProof
import DurableRowsProof
import ReleaseScanProof
import FlushCallsProof
import OutcomeProof

namespace MVCC.DurableLive
open Reclaim Isolation PublicMap DurableCalls
open GuardOps (State)

variable {f : File} {x y : State} {s out : ServiceOps.State} {a : Input}
  {ps : List Nat} {p : Path}

theorem released (service : Service f x a ps p y out)
    (seen : Seen a.queue (a.repair x) x.restoredId.isSome ps p a.stack) :
    ReleaseScan.releases a.stack.post = ps := by
  cases service with
  | disk =>
    have post := seen.callbacks
    cases eq : a.stack.post with
    | none => rfl
    | some t => rw [eq] at post; exact post.2.1
  | write _ _ _ scan => exact ReleaseScan.observed scan seen.callbacks

theorem dispatch (user : a.flush.User f x s) (full : a.flush.Full f x s .immediate)
    (service : Service f x a ps p y out) :
    PublicDriver.Invoke f x s (a.event p) y out := by
  apply PublicDriver.Invoke.commit
  apply CloseEvents.Commit.flush user
  cases service with
  | disk e => exact .disk a.flush.batch e.site full
  | write cfg drain room scan =>
    exact .durable a.flush.batch cfg full drain room (ReleaseScan.erase scan)

theorem header (result : Driver.Effects x y a.flush.offered a.flush.batch.quick p.request) :
    y.db.header = Writers.evolve x.db.header a.flush.offered p.request.expected := by
  have run := ((Outcome.law Rows x.db a.flush.offered a.flush.batch.quick
    x.restoredId.isSome x.changed p.request).1 result.1).1
  have eq := Option.some.inj ((result.2.2 x.restoredId.isSome).symm.trans run)
  exact congrArg Outcome.Result.header eq

theorem determined {qs q} (done : Derived f x s a y out ps p)
    (service : Service f x a qs q y out)
    (used : Bound a.queue (a.repair x) x.restoredId.isSome qs q a.stack) :
    qs = ps ∧ q.io = p.io ∧ q.failed = p.failed ∧ q.error = p.error := by
  have records := DurableCalls.seen used
  have same := Option.some.inj (records.decision.symm.trans done.records.decision)
  exact ⟨(released service records).symm.trans done.released, congrArg Prod.fst same,
    congrArg (fun result => result.2.2.failed) same,
    records.cause.symm.trans done.records.cause⟩

theorem derive (driver : PublicDriver.Law) (drafts : DraftPages.Law)
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (user : a.flush.User f x s) (system : a.flush.SystemBatch f x s .immediate)
    (pending : a.transfer x) (service : Service f x a ps p y out)
    (raw : Bound a.queue (a.repair x) x.restoredId.isSome ps p a.stack) :
    Derived f x s a y out ps p := by
  have seen := DurableCalls.seen raw
  obtain ⟨full, cutoff, scan, loaded⟩ := FlushCalls.law drafts _ _ _ _ _ _ _ _ ready tracked
    user system raw.submit
  have step := dispatch user full service
  have check := (driver f).2 _ _ ready
  have report := (check.1 _ _ _ step).2.1
  have effects : Driver.Effects x y a.flush.offered a.flush.batch.quick p.request := report.2.1
  refine ⟨seen, released service seen, cutoff, scan,
    DurableRows.law.2 _ _ _ _ _ loaded pending, ?_, ?_, step, report,
    fun c => check.2 _ _ _ c c (.snoc .nil step (.quiet trivial))⟩
  · rw [header (a := a) (p := p) effects]
    exact seen.frames _ _ _
  · rw [effects.2.1, seen.submit.store]
    exact congrArg (fun b => x.db.invalid || b) seen.failed.symm

theorem law (driver : PublicDriver.Law) (drafts : DraftPages.Law) : Law := by
  intro f x s a y out ready tracked legal
  obtain ⟨ps, p, service, raw⟩ := legal.calls
  have result := derive driver drafts ready tracked legal.user legal.system
    legal.pending service raw
  exact ⟨ps, p, service, result, fun _ _ => determined result⟩

end MVCC.DurableLive
