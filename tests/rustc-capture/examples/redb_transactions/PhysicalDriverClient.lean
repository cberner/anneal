-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalDriver
import RestoreRowsProof

namespace MVCC.PhysicalDriver.Client
open Reclaim Isolation Isolation.Schedule Isolation.Schedule.Post Anneal.Redb

def bits := BitmapPool.Client.initial
def pool := [BitmapPool.Client.pair]
def vacant := initial bits pool
def firstLeaf : ServiceOps.State :=
  ⟨MemoryOps.Client.tracked, Unpersisted.clear⟩
def shut := NativePrepare.shut firstLeaf.alloc firstLeaf
def deferred := DirectDrain.hand shut 1 (.normal .deferred) [0]
def b := { commit with present := QueueIndex.present [] }

theorem lists : BitmapPool.Lists bits pool :=
  let noneFree : BitmapPool.Lists BitmapPool.Client.full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  noneFree.clear _

theorem starting : beginWith db (Readers.emptyMap ord) pool bits :=
  ⟨⟨by decide, .cons (fun _ h => by cases h) .nil, rfl⟩, rfl, lists⟩

-- Split the first free region. The second update changes the same
-- private leaf in place. The bitmap still shows the right page free.
theorem createLeaf :
    Run db first vacant [.client .start, .client (.change insertSeven),
      .client (.change insertThree)] filled firstLeaf := by
  have start : Run db first vacant [.client .start] first.start (newWriter vacant) :=
    .snoc .nil (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)
  have issue : MemoryOps.Call cfg first.start.work (newWriter vacant).alloc
      firstPage firstLeaf.alloc none :=
    .issue (data := true) 0 raw
      ⟨(BitmapPool.Client.roundTrip _).1,
        (MemoryOps.Client.mark lists).clear _, .cons (fun _ h => by cases h) .nil⟩
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩ rfl
  have add : ChangeOf db first.start w firstPage insertSeven :=
    .update [7] (some [70]) none (some ⟨0, 0, 1⟩) (some ⟨0, 0, 1⟩) single none
      rfl sevenBytes
  have next : ChangeOf db middle (Writers.advance w insertSeven) both insertThree :=
    .update [3] (some [40]) none (some ⟨0, 0, 1⟩) (root 0) (pair 40) none rfl
      ⟨update_at_gap [3] [] single.entries none (some [40]) gap single.sorted
        (pair 40).sorted, leaf (p := 0) (v := 40) rfl⟩
  have firstEdit := start.snoc (.change (w := w) rfl (.step .nil issue) add)
  exact firstEdit.snoc (.change (w := Writers.advance w insertSeven) (j := both)
    (t := firstLeaf.alloc) rfl (.step .nil (.write 0 (data 40) .insert true rfl rfl)) next)

theorem noRows {x : Schedule.State} (m : Durability)
    (noneRetired : ∀ p a, x.disk.journal p = some a → a.retired = none) :
    QueueIndex.Loaded x m ⟨[], [], []⟩ [] [] := by
  have absent (f : Family) : QueueIndex.Matches x m f [] := by
    refine ⟨rfl, ?_⟩
    intro p
    cases eq : QueueIndex.expected x m f p with
    | none => rfl
    | some k =>
      let ⟨a, _, entry, _, retired, _⟩ := (QueueIndex.membership _ _ _ _ _).mp eq
      rw [noneRetired p a entry] at retired
      cases retired
  exact ⟨by cases m <;> rfl, rfl, absent _, absent _⟩

theorem firstFlush :
    NativePrepare.Directory db filled partialDraft firstLeaf (root 0)
      (some (root 0)) both firstLeaf.alloc [0] :=
  ⟨dataOk.live, dataOk.closed, .nil, ⟨[0], rfl, .refl _⟩, dataOk.same, dataOk.found, dataOk.tree⟩

theorem firstBatch :
    NativeDispatch.Full db dataClosed full shut .deferred b shut := by
  have source : QueueJournal.Source dataClosed.now (b.plan dataClosed (.normal .deferred))
      b.finalWork.disk ⟨[], []⟩ [] :=
    ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h),
      fun _ => ⟨(fun h => by cases h), fun h => False.elim (Nat.lt_irrefl _ h.1)⟩⟩
  exact ⟨⟨⟨[], [], []⟩, [], [], ⟨[], []⟩, ⟨[], []⟩, ⟨[], [], shut.pending⟩,
      noRows _ (fun _ _ h => by cases h), rfl, rfl, rfl⟩,
    .start [] rfl, ⟨ready.data, ready.system, ready.onlySystem⟩,
    .deferred ⟨[], []⟩ [] rfl source rfl rfl⟩

theorem created :
    Run db first vacant createInputs published deferred ∧
    published.now = 1 ∧ published.window.durable = 0 ∧
    deferred.pending.pages 0 = true ∧ deferred.pending.allocation 0 = some 1 ∧
    Shards.contains deferred.alloc.privateSet 0 = false := by
  have owner : NativeDispatch.Register dataClosed full b shut [0] false deferred := by
    refine ⟨?_, .done⟩
    intro p mem
    exact ⟨mem, rfl⟩
  exact ⟨createLeaf.snoc (.commit (.flush firstFlush
    (.register b false .done (fun _ => ⟨rfl, rfl⟩) firstBatch owner))),
    rfl, rfl, rfl, rfl, rfl⟩

end MVCC.PhysicalDriver.Client
