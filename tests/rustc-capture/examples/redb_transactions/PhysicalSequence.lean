-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalDriverProof

namespace MVCC.PhysicalDriver.Client
open Reclaim Isolation Isolation.Schedule Isolation.Schedule.Post Anneal.Redb

theorem markFull (p : M1.Page) :
    BitmapOps.put (BitmapOps.put BitmapPool.Client.full p false) p true =
      BitmapPool.Client.full := by
  funext r d i j
  by_cases eq : r = p.region ∧ d = p.order ∧ i = p.index / 64
  · simp only [BitmapOps.put, ite_eq_left eq]
    cases h : decide (j = p.index % 64) <;>
      simp [BitmapOps.edit, BitmapPool.Client.full, h]
  · simp only [BitmapOps.put, ite_eq_right eq]

theorem filledGrid : BitmapPool.Client.both = BitmapPool.Client.full := by
  unfold BitmapPool.Client.both BitmapPool.Client.split BitmapPool.Client.reserved
    BitmapPool.Client.initial
  rw [markFull, markFull]

def retired := (newWriter deferred).alloc.queue 0 .data
def copied : ServiceOps.State :=
  ⟨retired.issued 1 BitmapPool.Client.full [] (.track [1]), deferred.pending⟩
def finished := NativePrepare.shut copied.alloc copied
def settled := DirectDrain.hand finished 2 (.normal .immediate) [1]
def replaceBatch := { replace with present := QueueIndex.present [] }
def pinned := privateCopy.acquire.flushed toClose (root 1) privateCopy.work

-- The second writer must use copy-on-write. Its failed conditional
-- free of page 0 supplies the data queue. The right bit is the only
-- remaining free extent in this file.
theorem written :
    Run db first vacant rewrite privateCopy copied ∧
    MemoryOps.allowed (newWriter deferred).alloc 0 .insert true ≠ some .edit ∧
    copied.alloc.deferred = [0] ∧ copied.alloc.metadata = [] := by
  have start := created.1.snoc (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)
  have retire : MemoryOps.Call cfg published.start.work (newWriter deferred).alloc
      published.start.work retired none :=
    .defer 0 .data (fun _ h => by cases h) rfl
  have take : BitmapPool.Issue (retired.arena published.start.work) retired.bitmap
      1 BitmapPool.Client.full [] := by
    rw [← filledGrid]
    exact ⟨.next .nil (.take (p := Pages.page 1) (hints := []) rfl),
      MemoryOps.Client.mark ((MemoryOps.Client.mark lists).clear _), .nil⟩
  have issue : MemoryOps.Call cfg published.start.work retired privateCopy.work
      copied.alloc none :=
    .issue (data := true) 1 (data 44) take
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩ rfl
  have write : ChangeOf db published.start (Writers.start published.db)
      privateCopy.work (update published 44) :=
    .update [3] (some [44]) (some [40]) (root 0) (root 1) (pair 44) none rfl
      ⟨update_at_gap [3] [] single.entries (some [40]) (some [44]) gap
        (pair 40).sorted (pair 44).sorted, leaf (p := 1) (v := 44) rfl⟩
  exact ⟨start.snoc (.change (w := Writers.start published.db) rfl
    (.step (.step .nil retire) issue) write), (fun h => by cases h), rfl, rfl⟩

theorem syncedData :
    NativePrepare.Directory db privateCopy.acquire toClose copied (root 1)
      (some (root 1)) privateCopy.work copied.alloc [1] :=
  ⟨syncedOk.live, syncedOk.closed, .nil, ⟨[1], rfl, .refl _⟩, syncedOk.same, syncedOk.found, syncedOk.tree⟩

theorem secondBatch :
    NativeDispatch.Full db pinned cur finished .immediate replaceBatch finished := by
  have source : QueueJournal.Source pinned.now
      (replaceBatch.plan pinned (.normal .immediate)) privateCopy.disk
      ⟨[0], []⟩ [] := by
    refine ⟨rfl, ?_, ?_, (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩⟩
    · intro p
      change (p == 0) = [0].contains p
      rw [Bool.eq_iff_iff, beq_iff_eq, List.contains_iff_mem, List.mem_singleton]
    · intro p mem
      have eq := List.mem_singleton.mp mem
      subst p
      exact ⟨⟨.data, 1, none, false⟩, rfl, rfl, Nat.le_refl _, fun _ h => by cases h⟩
  exact ⟨⟨⟨[], [], []⟩, [], [], ⟨[], []⟩, ⟨[], []⟩,
      ⟨[], [], finished.pending⟩, noRows _ (noRetirements rfl), rfl, rfl, rfl⟩,
    .start [] ⟨rfl, .nil, fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩⟩,
    ⟨closed.data, closed.system, closed.onlySystem⟩,
    .durable NativePrepare.Client.request [[0]] rfl source rfl rfl⟩

-- The new reader opened during the edit. It pins retirement 2
-- through the epilogue, even after settlement of the pending commit.
theorem kept :
    Run db first vacant pinnedInputs withReader settled ∧
    withReader.owns 0 transaction snapshot ∧ withReader.store 0 = some (data 40) ∧
    withReader.store 1 = some (data 44) ∧ withReader.now = 2 := by
  have seen := written.1.snoc (.read .begin)
  have idle : NativePost.RunPost db withReader settled sentinel
      (.empty false) withReader settled :=
    .scanned (ps := []) (ids := []) (job := .flush)
      NativePost.Client.table rfl (.idle _ _)
  exact ⟨seen.snoc (.commit (.flush syncedData (.durable replaceBatch policy
      secondBatch (mid := settled) .done (by unfold fits; decide) idle))),
    ⟨reg [transaction], rfl, .head _, rfl⟩, rfl, rfl, rfl⟩

def tx3 := throughOpen ++ [.commit third false (.write policy (.empty false))]

theorem opened :
    Run db first vacant throughOpen unpinned.start NativePrepare.Client.start :=
  let released := kept.1.snoc (.read (.drop transaction (i := 0)
    (g := reg [transaction]) rfl (.head _)))
  released.snoc (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)

-- Compare real rollback, a stopped scan, and finished publication
-- from the same writer after the last release. Only the last state
-- has both a free bit and permission to start a new writer.
theorem endings :
    Run db first vacant (throughOpen ++ [.cancel caller NativeDispatch.Client.cancel])
      NativeDispatch.Client.rollback NativeDispatch.Client.discarded ∧
    Run db first vacant (throughOpen ++ [.commit third false (.preparation .sweep)])
      NativeDispatch.Client.stopped NativePrepare.Client.done ∧
    Run db first vacant tx3 after DirectDrain.Client.delivered ∧
    NativeDispatch.Client.rollback.store 0 = some (data 40) ∧
    NativeDispatch.Client.stopped.store 0 = none ∧
    ¬Writers.canStart NativeDispatch.Client.stopped.db ∧
    Writers.canStart after.db ∧ after.store 0 = none ∧ after.now = 3 :=
  ⟨opened.snoc (.cancel NativeDispatch.Client.abort.1),
    opened.snoc (.commit NativeDispatch.Client.write.1),
    opened.snoc (.commit NativeDispatch.Client.write.2.2.1), rfl, rfl,
    (fun h => by cases h.2.1), ⟨rfl, rfl, by unfold fits; decide, rfl⟩, rfl, rfl⟩

def next := newWriter DirectDrain.Client.delivered
def reused := next.alloc.issued 0 NativePost.Client.busy [] (.track [0])

theorem reuse :
    (∀ bitmap free, ¬BitmapPool.Issue (settled.alloc.arena withReader.work)
      settled.alloc.bitmap 0 bitmap free) ∧
    Driver.Run db first tx3 after ∧
    MemoryOps.Call cfg after.start.work next.alloc (after.start.work.issue cfg 0 raw [])
      reused none ∧ Shards.contains reused.privateSet 0 = true := by
  let laws := Maps.laws dir ord
  let ⟨ok, link⟩ := starts starting
  have held := (law _ db laws).2 _ _ _ _ _ ok (fun _ => link) kept.1
  have old := held.2.2.2.2.1 snapshot (.inr (.inr (.inl ⟨0, reg [transaction], rfl, rfl⟩)))
  have published := (law _ db laws).2 _ _ _ _ _ ok (fun _ => link) endings.2.2.1
  refine ⟨?_, published.1, ?_, rfl⟩
  · intro bitmap free issue
    have fresh := ((old.2 rfl).2 0 bitmap free issue).1
    exact (fresh 0 ⟨data 40, kept.2.2.1⟩).ne rfl
  · exact .issue (data := true) 0 raw
      ⟨.next .nil (.take (p := Pages.page 0) (hints := []) rfl),
        MemoryOps.Client.mark NativePost.Client.bitmap.2.1, .nil⟩
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩ rfl

end MVCC.PhysicalDriver.Client
