-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionChange

namespace TransactionChange
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver MVCC.LiveSnapshot
open TransactionInsert (file results row)
open TransactionDirectory (directory)
open TransactionCreate (published delivered)
open TransactionReader (position table snap attach drop)

def bits := BitmapOps.put alloc.bitmap (Pages.page 1) false
def released := RollbackOps.discard
  (({ alloc with user := .ignore } : MemoryOps.State).freed 1 bits [Pages.page 1] .ignore)
def final := { after with alloc := released }
def abort : Cancellation.Input := ⟨.explicitAbort, false, none⟩
noncomputable def cancelled := Driver.rolled changed draft data abort

theorem order : (Shards.take alloc.privateSet).1 = [1] := by redb_kernel_refl

theorem unwind : RollbackOps.Unwind data alloc abort [1] released := by
  have all : BitmapPool.Lists alloc.bitmap [] := by
    change BitmapPool.Lists (TransactionInsert.allocated 1) []
    rw [TransactionInsert.fullAgain]
    exact TransactionPool.busy
  have listed : BitmapPool.Contents bits [Pages.page 1] :=
    ⟨all.clear _, .cons (fun _ h => by cases h) .nil⟩
  exact ⟨order.symm ▸ List.Perm.refl _, _, .cons .clear listed .nil, ⟨rfl, rfl⟩, rfl⟩

-- Read the new value privately. The same key is still absent from the
-- retained table. Record both observations in the interleaved run.
noncomputable def askWriter : Item :=
  ⟨changed, after, .service (.inspect 2 (.point row.key) (.point (some row.value))),
    changed, after⟩
noncomputable def askReader : Item :=
  ⟨changed, after, .service (.read (.answer 1 table (.point row.key) (.point none))),
    changed, after⟩

noncomputable def past := [attach, drop, beginWrite, insert, askWriter, askReader]
noncomputable def cancel (calls : CancelCalls.Stack) : CancelLive.Input :=
  ⟨draft, data, alloc, [1], calls⟩

theorem before (dir : FirstWrite.Checked directory file) (ok : FirstWrite.Checked row file) :
    Keeps file published delivered RangeLog.blank past changed after position table snap := by
  have edit := (step dir ok).1
  have run := (TransactionReader.held.snoc beginCall (.quiet trivial)).snoc edit (.quiet trivial)
  have lookup : PublicAnswers.Request (.point row.key) := by change 3 < 2^63; decide
  have mine : Invoke file changed after changed after
      (.service (.inspect 2 (.point row.key) (.point (some row.value)))) :=
    privateRead dir ok _ lookup
  have writerRead := run.snoc mine (.quiet trivial)
  have live : changed.owns 1 table snap := ⟨⟨snap, [table]⟩, rfl, .head _, rfl⟩
  have read := TransactionReader.second dir
  obtain ⟨stack, opened⟩ := read.1
  obtain ⟨_, _, _, _, _, _, each, _⟩ := (read.2 stack opened).result
  have ask := (each _ _ _ _ _ _ ⟨writerRead, live⟩).2.2 _ lookup (.point none)
  have miss := ask.mpr ⟨.inl rfl, congrArg Option.isSome TransactionCreate.resolved, rfl⟩
  exact ⟨.snoc writerRead miss.1 (.quiet rfl), live⟩

theorem rollback (dir : FirstWrite.Checked directory file) (ok : FirstWrite.Checked row file) :
    ∃ calls, let a := cancel calls
      let last : Item := ⟨changed, after, .cancel a abort, cancelled, final⟩
      Keeps file published delivered RangeLog.blank (past ++ [last]) cancelled final
        position table snap ∧
      CancelLive.Returned changed cancelled a abort ∧ cancelled.store 1 = none := by
  obtain ⟨calls, log⟩ := (results.cancelCalls changed.db.leak changed.db.repair [1] abort).1
  have legal : CancelLive.Legal file changed after (cancel calls) abort released :=
    ⟨rfl, .nil, unwind, log⟩
  have stop : Invoke file changed after cancelled final (.cancel (cancel calls) abort) :=
    ⟨released, legal, rfl, rfl⟩
  have kept := before dir ok
  have read := TransactionReader.second dir
  obtain ⟨stack, opened⟩ := read.1
  obtain ⟨_, _, _, _, _, _, each, _⟩ := (read.2 stack opened).result
  have ready := (each _ _ _ _ _ _ kept).1.ready.publicState
  have returned := (results.cancelLive.1 _ _ _ _ _ _ ready legal).result
  exact ⟨calls, ⟨.snoc kept.1 stop (.quiet trivial), kept.2⟩, returned,
    returned.2.2.2.2.2.2.2 1 (.head _)⟩

end TransactionChange
