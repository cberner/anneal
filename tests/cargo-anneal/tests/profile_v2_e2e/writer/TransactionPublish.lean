-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionImage

namespace TransactionCreate
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.Reclaim
open TransactionInsert (file results)
open TransactionDirectory (directory)

-- Close the new directory with no pending data edit. The checksum
-- value is a service input. The checked grant and the tracked set
-- both contain exactly the same order-one page.
noncomputable def finished := Writers.finishData draft closed [number]
noncomputable def flushed := changed.flushed draft closed data
def shut := NativePrepare.shut alloc privateService
def index : FlushPages.Index := ⟨some view, none, []⟩
noncomputable def raw :=
  { Schedule.flush data (fun _ => false) with present := QueueIndex.present [] }
noncomputable def batch := index.label raw
noncomputable def published := install flushed finished (.normal .deferred) batch false
def delivered := DirectDrain.hand shut 1 (.normal .deferred) [number]

theorem close : WriteDirectory.Call file changed draft privateService closed (some none)
    data alloc [number] := by
  have same : (api file).resolve changed.store draft.version.user.root = some none := resolved
  rw [← same]
  exact .close (r := root) (i := data) (set := [number]) 0 rfl
    (fun h => by cases h) (.skip (.inl rfl)) .nil rfl (.refl _)

theorem loaded : FlushPages.Loaded file flushed finished none index := by
  refine ⟨⟨0, stored⟩, ⟨0, trivial, rfl⟩, ?_⟩
  intro k p other
  have impossible : False := by
    induction other with
    | extra _ _ bad => cases bad
    | sibling fromRoot atPage link different =>
      have eq := only ⟨_, atPage⟩
      cases eq
      have value := Option.some.inj (read.symm.trans atPage)
      cases value
      exact noSiblings link
    | child _ _ _ ih => exact ih
  exact False.elim impossible

-- The first deferred commit has no retired pages. Both issuance
-- histories use the same initial reader, cutoff and empty journal.
theorem fresh {x : GuardOps.State} {w : Draft Rows} {s : ServiceOps.State}
    {r : Root} {i : FlushPages.Index} (images : FlushPages.Loaded file x w r i)
    (baseId : x.source.id = x.now) (window : x.window = flushed.window)
    (clock : x.db.clock = 1) (id : w.version.user.id = x.db.clock)
    (emptyJournal : ∀ p, x.disk.journal p = none)
    (metadata : s.alloc.metadata = []) (vacantRows : QueueJournal.dataOf s.alloc = ⟨[], []⟩) :
    ∃ log, FlushPages.Batch file x w s r .deferred i
      { Schedule.flush x.work (fun _ => false) with present := QueueIndex.present [] } s log := by
  let b := i.label
    { Schedule.flush x.work (fun _ => false) with present := QueueIndex.present [] }
  have source : QueueJournal.Source x.now (b.plan x (.normal .deferred))
      b.finalWork.disk ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim ((Nat.ne_of_lt h.1) baseId)⟩⟩
  have scanned : NativePrepare.Scanned x .deferred s none b := by
    refine ⟨⟨[], [], []⟩, [], [], ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], s.pending⟩,
      SnapshotSchedule.noRows _ ?_, ?_, rfl, rfl⟩
    · intro p a h
      rw [emptyJournal] at h
      cases h
    · rw [window, clock]
      rfl
  obtain ⟨log, swept⟩ := SweepRecords.checked scanned
  have queues : s.alloc.deferred = [] := congrArg QueueJournal.Data.retired vacantRows
  refine ⟨log, images, ?_, swept,
    ⟨_, s, .start [] rfl, metadata, .nil⟩, ⟨id, fun _ h => False.elim (vacant h)⟩,
    .deferred ⟨[], []⟩ [] metadata.symm ?_ rfl ?_⟩
  · rw [FlushPages.Index.clear, queues, metadata]
    rfl
  · rw [vacantRows]
    exact source
  · rw [vacantRows]
    rfl

theorem full :
    ∃ log, FlushPages.Batch file flushed finished shut none .deferred index raw shut log :=
  fresh loaded rfl rfl rfl rfl (fun _ => rfl) rfl rfl

theorem commit : ∃ a, Invoke file changed privateService published delivered
    (.deferred a (.register .done)) := by
  obtain ⟨sweep, checked⟩ := full
  obtain ⟨calls, log⟩ :=
    DeferredCalls.available ⟨[], []⟩ false false batch.stored (.register .done)
  let a : DeferredLive.Input :=
    ⟨⟨draft, closed, some none, data, alloc, [number], index, raw, shut, sweep⟩, false, calls⟩
  have decode := (DeferredCalls.seen log).decoded
  refine ⟨a, ⟨close, fun _ => ⟨rfl, rfl⟩, checked,
    ⟨.register .done, log⟩, ?_⟩, decode, rfl⟩
  rw [DeferredLive.Input.handoff, show a.stack = calls from rfl, decode]
  refine ⟨?_, .done⟩
  intro p mem
  change p ∈ [number] at mem
  cases List.eq_of_mem_singleton mem
  exact ⟨.head _, rfl⟩

noncomputable def prefixOf (a : DeferredLive.Input) : List Item :=
  [beginWrite, create, ⟨changed, privateService, .deferred a (.register .done),
    published, delivered⟩]

theorem publishedRun (ok : FirstWrite.Checked directory file) :
    ∃ a, Run file opened initial (prefixOf a) published delivered RangeLog.blank RangeLog.blank := by
  obtain ⟨a, call⟩ := commit
  exact ⟨a, .snoc (created ok) call (.quiet trivial)⟩

end TransactionCreate
