-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionLeaves

namespace TransactionFill
open MVCC MVCC.PublicMap MVCC.LiveDriver
open TransactionInsert (file results)
open TransactionCreate (number closed)
open TransactionReplace (update)

noncomputable def work := TransactionReplace.finalWork data
def selectedRoot : Root := some ⟨1, 0, 1⟩
def recorded := [1, number]

theorem apart : PageLineage.Unaffected update.delivered data.disk.arena.store
    TransactionChange.root (TreeStorage.children file.format) := by
  have row := dataPage (s := data.disk.arena.store) 999 (by decide) rfl
  intro e mem reached
  have eq : e = ⟨TransactionDirectory.page, some TransactionReplace.result⟩ :=
    List.eq_of_mem_singleton mem
  subst e
  obtain ⟨p, listed, same⟩ := ((results.pageScope _ _ _ _ _ row).2.2.2.2 _).mp reached
  have only : p = WriterPage.page := List.eq_of_mem_singleton listed
  subst p
  cases same

theorem ready (past : Filled) : Ready file changed after :=
  (((results.liveDriver file).2 _ _ TransactionCreate.ready).2 _ _ _ _ _ past).ready

theorem close (past : Filled) (ran : TransactionReplace.check = true) :
    WriteDirectory.Call file changed draft after closed (some selectedRoot)
      work alloc recorded := by
  have pre := (ready past).publicState
  have aligned := (pre.service rfl).aligned.memory
  have writable : PageCalls.Edit alloc number .insert true :=
    ((results.pageCalls.1 _ _).2.1 _ _).mpr rfl
  obtain ⟨q, n, out, fin, root, event, _⟩ :=
    TransactionReplace.place (h := data) ran (by rfl) pre.valid.sound aligned writable
  have write : WriteDirectory.UpdateRoot file changed draft after TransactionCreate.root
      (some selectedRoot) work alloc := by
    rw [← root]
    exact .insert (staged := TransactionChange.root) (i := data)
      (e := update.edit q n out) (v := update.delivered) (result := fin)
      0 rfl .nil event rfl rfl apart
  exact .close (r := TransactionCreate.root) (i := work) (set := recorded) 0 rfl
    (fun h => by cases h) write .nil rfl (.refl _)

end TransactionFill
