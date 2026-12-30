-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredLive

namespace MVCC.DeferredLive.Client
open Isolation PublicMap Outcome
open GuardOps (State)

theorem lookup (law : Law) {f : File} {x : State} {s out} {a : Input}
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (input : Legal f x s a out)
    (failed : DeferredCalls.decode a.stack = some .lookup) :
    let y := a.world x .lookup
    History (api f) x [.finish a.flush.offered (.installed .deferred true)] y ∧
      y.db.invalid = true ∧ Effect a x .lookup := by
  obtain ⟨r, run, _⟩ := law f x s a out ready tracked input
  cases Option.some.inj (run.calls.decoded.symm.trans failed)
  exact ⟨(run.replay RangeLog.blank).history, run.error.trans (Bool.or_true _), run.memory⟩

theorem early (law : Law) {f : File} {x : State} {s out} {a : Input}
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (input : Legal f x s a out)
    (failed : DeferredCalls.decode a.stack = some .io) :
    let y := a.world x .io
    History (api f) x [.finish a.flush.offered (.before .deferred)] y ∧
      y.db.header = x.db.header ∧ Effect a x .io := by
  obtain ⟨r, run, _⟩ := law f x s a out ready tracked input
  cases Option.some.inj (run.calls.decoded.symm.trans failed)
  exact ⟨(run.replay RangeLog.blank).history, rfl, run.memory⟩

-- An execution that skips the purge cannot stand in for either a
-- same-version restore or one that selects an older data snapshot.
theorem skipped {f : File} {x : State} {s out} {a : Input}
    (mark : x.restoredId.isSome = true)
    {q : DeferredTurns.Batch}
    (bad : DeferredCalls.Accepted q a.quick false a.flush.batch.stored a.stack) :
    ¬Legal f x s a out := by
  intro run
  obtain ⟨_, skipped⟩ := bad
  obtain ⟨_, done⟩ := run.execution
  have same := done.submit.dispatch.2.symm.trans skipped.submit.dispatch.2
  rw [mark] at same
  have tag := congrArg (fun ds => ds[2]?) same
  change some 1 = (some 0 : Option Nat) at tag
  cases tag

theorem sameId {f : File} (x : State) (w : Draft Rows) (p : Reclaim.Savepoint Rows)
    (root : Root) (j : Reclaim.Work) {s out} {a : Input}
    (same : p.snap.id = x.now)
    {q : DeferredTurns.Batch}
    (bad : DeferredCalls.Accepted q a.quick false a.flush.batch.stored a.stack) :
    (x.restore w p root j).source.id = x.now ∧
    ¬Legal f (x.restore w p root j) s a out := ⟨same, skipped rfl bad⟩

theorem older (law : Law) {f : File} {x : State} {s out} {a : Input}
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (past : x.source.id < x.now)
    {q : DeferredTurns.Batch}
    (bad : DeferredCalls.Accepted q a.quick false a.flush.batch.stored a.stack) :
    ¬Legal f x s a out := by
  intro run
  obtain ⟨_, checked, _⟩ := law _ _ _ _ _ ready tracked run
  have id := checked.splitAt.2.1
  cases tag : x.restoredId with
  | some i => exact skipped (by rw [tag]; rfl) bad run
  | none =>
    rw [tag] at id
    exact Nat.lt_irrefl x.source.id (id ▸ past)

theorem inherited (law : Law) {f : File} {x : State} {s out} {a : Input}
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (legal : Legal f x s a out) :
    ∃ added, (a.queue x).initial =
      a.flush.alloc.metadata.filter a.flush.closed.pending.pages ++ added := by
  obtain ⟨_, done, _⟩ := law _ _ _ _ _ ready tracked legal
  obtain ⟨more, before⟩ := done.extraction.split.before
  refine ⟨more.filter a.flush.closed.pending.pages, ?_⟩
  rw [done.extraction.initial, before, List.filter_append]
  rfl

end MVCC.DeferredLive.Client
