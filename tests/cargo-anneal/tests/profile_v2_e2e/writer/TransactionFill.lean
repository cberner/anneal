-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionChange
import TransactionInstall

namespace TransactionFill
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver
open TransactionInsert (file results row)
open TransactionCreate (number root privateService)
open TransactionChange (rows)
open TransactionDirectory (directory)

-- Use the same writer for both reservations. The first page remains
-- private when we return from inserting the row on the second page.
noncomputable def data := TransactionInsert.written TransactionCreate.changed.work row
def alloc := TransactionCreate.alloc.issued 1 (TransactionInsert.allocated 1)
  [] (.track [1, number])
def after := { privateService with alloc }
noncomputable def op : Change Rows :=
  change (.update row.key (some row.value) none) root rows none data (some TransactionChange.root)
noncomputable def draft := Writers.advance TransactionCreate.draft op
noncomputable def changed := TransactionCreate.changed.edit TransactionCreate.draft op data
noncomputable def insert : Item :=
  ⟨TransactionCreate.changed, privateService, .service (.change op), changed, after⟩

theorem paid {now id} (ok : FirstWrite.Checked row file)
    (sound : Reclaim.Sound (api file).config now id TransactionCreate.changed.work)
    (aligned : MemoryOps.Aligned (api file).config TransactionCreate.changed.work
      TransactionCreate.alloc) :
    FirstWrite.Delivered row file TransactionCreate.changed.work TransactionCreate.alloc
      data alloc :=
  (TransactionInsert.rowGrant ok sound aligned (fun h => by cases h)
    (TransactionPool.readyRow _)).delivered

def Filled :=
  Run file TransactionCreate.opened TransactionCreate.initial
    [TransactionCreate.beginWrite, TransactionCreate.create, insert] changed after
    RangeLog.blank RangeLog.blank

theorem step (dir : FirstWrite.Checked directory file) (ok : FirstWrite.Checked row file) :
    Filled ∧ Tree file changed.store TransactionChange.root rows := by
  have past := TransactionCreate.created dir
  have pre := (((results.liveDriver file).2 _ _ TransactionCreate.ready).2 _ _ _ _ _ past
    ).ready.publicState
  have aligned := (pre.service rfl).aligned.memory
  obtain ⟨q, n, out, _, call, installed⟩ :=
    FirstWrite.Client.placed results.firstWrite ok pre.valid.sound aligned
      (paid ok pre.valid.sound aligned)
  have held := TransactionCreate.held 999 (by decide)
  have same : StagedEdits.current file TransactionCreate.changed TransactionCreate.draft = none :=
    congrArg (fun b : Option Root => b.getD none) (TransactionCreate.lookup held)
  obtain ⟨level, tree, image, entries, _⟩ := installed.output
  refine ⟨.snoc past ?_ (.quiet trivial), ⟨_, _, image, entries⟩⟩
  rw [← same] at call
  exact ⟨trivial, .change (w := TransactionCreate.draft) rfl
    (.edit (TransactionReader.opened held) call (TransactionChange.separate 999))⟩

end TransactionFill
