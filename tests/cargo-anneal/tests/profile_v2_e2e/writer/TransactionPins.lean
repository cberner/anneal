-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionCreate

namespace TransactionPins
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.MachineHistory
open TransactionInsert (file results)
open TransactionCreate (base opened initial active service writer)
open RangeLog (blank)

-- Work at one transaction id. The service supplies the persistent
-- system-table writes. Follow the reader, temporary savepoint and
-- database reference separately through the staged deletion.
def owner := base.db.readers.first
def reg : Registration Rows := ⟨base.current.user, [owner]⟩
def temporary := active.savepoints (active.tracker.saves.add active.current.user false)
def saved := temporary.savepoints (temporary.tracker.saves.add temporary.current.user true)
def borrowed := saved.savepoints (saved.tracker.saves.drop 1)
def kept := borrowed.savepoints (borrowed.tracker.saves.drop 0)
def staged := kept.savepoints (kept.tracker.saves.delete 1)
def last := ReleaseLive.released staged 0 reg owner

def Opening (x : GuardOps.State) (xs : List Item) :=
  Run file opened initial xs x service blank blank

def done := RangeLog.put blank 0 owner.name none

def before : List Item := [⟨opened, initial, .service .start, active, service⟩]
def step (x y : GuardOps.State) : Item := ⟨x, service, .service .admin, y, service⟩
def localOnly := before ++ [step active temporary]
def stored := localOnly ++ [step temporary saved]
def held := stored ++ [step saved borrowed]
def deleted := held ++ [step borrowed kept, step kept staged]
def calls (i : ReleaseImage.Sample) :=
  deleted ++ [⟨staged, service, .release 0 reg owner i, last, service⟩]

theorem point {x xs} (run : Opening x xs) : SaveOwner.At x :=
  (results.machineHistory.1 _ _ _ _ _ _ _ _ TransactionCreate.ready run).counts

def Witness :=
  SaveName.Assigned 0 0 ∧ SaveName.Assigned 1 0 ∧ SaveOwner.Transferred 2 ∧
  SaveBatch.Register 1 0 false ∧ SaveBatch.Register 2 0 true ∧
  SaveOwner.Drops 2 false ∧ SaveOwner.Drops 1 true ∧
  GuardOps.references borrowed 0 = some 3 ∧ GuardOps.references staged 0 = some 2 ∧
  SaveBatch.Batch SaveBatch.Active 2 1 1 1 1 false ∧
  ∃ i : ReleaseImage.Sample, Replay file opened initial (calls i) last service blank done ∧
    ReleaseImage.Started i 0 1 ∧
    (i.locks.view.read i.locks.input.after).unlocked = true ∧
    (i.entry.view.read i.entry.input.after).removed = false ∧
    GuardOps.references last 0 = some 1 ∧
    ∀ commit, SaveBatch.Batch SaveBatch.Persistent 0 1 0 0 1 true ∧
      GuardOps.references (last.savepoints (last.tracker.saves.settle commit)) 0 = none

theorem checked : Witness := by
  have first : Opening active before :=
    .snoc .nil TransactionCreate.beginCall (.quiet trivial)
  have temp : Opening temporary localOnly :=
    .snoc first ⟨trivial, .save (w := writer) false rfl rfl⟩ (.quiet trivial)
  have both : Opening saved stored :=
    .snoc temp ⟨trivial, .save (w := writer) true rfl rfl⟩ (.quiet trivial)
  have three : Opening borrowed held :=
    .snoc both ⟨trivial, .drop 1⟩ (.quiet trivial)
  let db := temporary.tracker.saves.fresh temporary.current.user true
  have left : Opening kept (held ++ [step borrowed kept]) :=
    .snoc three ⟨trivial, .drop 0⟩ (.quiet trivial)
  have two : Opening staged deleted :=
    .snoc left ⟨trivial, .delete (w := writer) (p := db) rfl (.head _) rfl⟩ (.quiet trivial)
  obtain ⟨i, seen⟩ := (results.releaseImage.1 0 1).mpr (by decide)
  have finish : Run file opened initial (calls i) last service blank done :=
    .snoc two ⟨rfl, .head _, rfl, rfl, rfl, seen⟩ .drop
  have run := results.machineHistory.1 _ _ _ _ _ _ _ _ TransactionCreate.ready finish
  have entry := (results.releaseImage.2.1 _ _ _ i 0 1 seen).1
  obtain ⟨t, link⟩ := entry
  have dbDrop := (point both).drop db (.head _)
  have localDrop := (point three).drop (active.tracker.saves.fresh active.current.user false)
    (.tail _ (.head _))
  have id := (point temp).fresh (by change 1 < 18446744073709551615; decide)
  refine ⟨((point first).fresh (by change 0 < 18446744073709551615; decide)).1, id.1,
    id.2.1 (by change 2 < 18446744073709551615; decide), ?_, ?_, dbDrop.1, localDrop.1,
    rfl, rfl, localDrop.2 (by change 3 ≤ 18446744073709551615; decide), i, run, seen,
    link.unlocked, link.removed, rfl, ?_⟩
  · exact ((point first).counts.pins.register active.current.user false
      (by change 1 < 18446744073709551615; decide)).1
  · exact ((point temp).counts.pins.register temporary.current.user true
      (by change 2 < 18446744073709551615; decide)).1
  · intro commit
    have final := run.counts.counts.pins.settle commit 0
    cases commit <;> exact ⟨final, rfl⟩

end TransactionPins
