-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionReader

namespace TransactionChange
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.LiveDriver
open TransactionInsert (file results row)
open TransactionCreate (published delivered closed)
open TransactionDirectory (directory)
open TransactionReader (kept position)

noncomputable def active := kept.start
noncomputable def writer := Writers.start kept.db
def service := PhysicalDriver.newWriter delivered
noncomputable def data := TransactionInsert.written active.work row
def alloc := TransactionInsert.tracked service.alloc 1
def after := { service with alloc }
def root : Root := some ⟨1, 999, 1⟩
def rows : Rows := [(FirstInsert.key false, FirstInsert.value false)]
noncomputable def op : Change Rows :=
  change (.update row.key (some row.value) none) closed rows none data (some root)
noncomputable def draft := Writers.advance writer op
noncomputable def changed := active.edit writer op data

noncomputable def beginWrite : Item := ⟨kept, delivered, .service .start, active, service⟩
noncomputable def insert : Item :=
  ⟨active, service, .service (.change op), changed, after⟩

theorem beginCall : Invoke file kept delivered active service (.service .start) :=
  ⟨trivial, .start ⟨rfl, rfl, by unfold fits; decide, rfl⟩⟩

-- The new data reservation cannot substitute an edit of the directory.
-- The directory is the adjacent order-one extent in the same region.
theorem separate (sum : Nat) :
    PageLineage.Unaffected (row.input file).delivered TransactionCreate.changed.store
      (some (TableBytes.header TransactionDirectory.page sum 1))
      (TreeStorage.children file.format) := by
  intro e mem
  have eq : e = ⟨row.page, some (row.image file)⟩ := List.eq_of_mem_singleton mem
  subst e
  rintro ⟨_, path⟩
  cases path with
  | root entry =>
    obtain ⟨_, same, atRoot⟩ := entry
    cases Option.some.inj same
    cases atRoot
  | child _ atP edge =>
    obtain ⟨_, _, _, _, branch, _⟩ := edge
    have bad := (TransactionCreate.decoded atP).symm.trans branch
    cases bad

theorem apart : PageLineage.Unaffected (row.input file).delivered active.store
    closed (TreeStorage.children file.format) := separate 0

theorem step (dir : FirstWrite.Checked directory file) (ok : FirstWrite.Checked row file) :
    Invoke file active service changed after (.service (.change op)) ∧
    Tree file changed.store root rows ∧
    TreeStorage.Holds file.format changed.store closed 0 (some TransactionCreate.view) := by
  have ready := TransactionReader.retained dir
  have pre := (((results.liveDriver file).2 _ _ ready).1 _ _ _ beginCall).after.publicState
  have aligned := (pre.service rfl).aligned.memory
  have paid : FirstWrite.Delivered row file active.work service.alloc data alloc :=
    (TransactionInsert.rowGrant ok pre.valid.sound aligned (fun h => by cases h)
      (TransactionPool.readyRow _)).delivered
  obtain ⟨q, n, out, _, call, installed⟩ :=
    FirstWrite.Client.placed results.firstWrite ok pre.valid.sound aligned paid
  have same : StagedEdits.current file active writer = none :=
    congrArg (fun b : Option Root => b.getD none) TransactionCreate.resolved
  obtain ⟨level, tree, held, entries, _⟩ := installed.output
  have frame := ((results.pageLineage file _ _ _ _ _ _ _ _ pre.valid.sound aligned
    call.memory).2 closed _ apart)
  have alive := (results.treeStorage _ _ _ _ _ TransactionCreate.stored).2.2.1 _ frame
  refine ⟨⟨trivial, ?_⟩, ⟨_, _, held, entries⟩, alive⟩
  rw [← same] at call
  exact .change (w := writer) rfl (.edit (TransactionReader.opened TransactionCreate.stored)
    call apart)

-- Read the pending root before it has been installed in the directory.
-- The public reader below consults the same directory without that
-- override and gets a miss.
theorem privateRead (dir : FirstWrite.Checked directory file) (ok : FirstWrite.Checked row file)
    (q : Query) (request : PublicAnswers.Request q) :
    Invoke file changed after changed.opened after
      (.service (.inspect 2 q (expected rows q))) := by
  obtain ⟨_, ⟨n, v, tree, contents⟩, held⟩ := step dir ok
  have read := (results.orderedTrees.2 file).table _ _ n v rows tree contents
  exact ⟨trivial, .inspect (w := draft) q _ rfl ⟨TransactionReader.opened held,
    PublicAnswers.full tree read.calls q request⟩⟩

end TransactionChange
