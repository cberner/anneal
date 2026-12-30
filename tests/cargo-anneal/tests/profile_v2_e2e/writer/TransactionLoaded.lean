-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionClose

namespace TransactionFill
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.TreeStorage
open TransactionInsert (file results)
open TransactionCreate (number closed)
open TransactionDirectory (page key)
open TransactionReplace (value result)

noncomputable def finished := Writers.finishData draft closed recorded
noncomputable def flushed := changed.flushed draft closed work
def index : FlushPages.Index := ⟨some directory, some selected, []⟩

theorem stored : Holds file.format flushed.store closed 0 (some directory) :=
  replacedPage rfl

theorem field : TableBytes.read value = some selectedRoot :=
  results.tableBytes.2.2.2.2.2 1 WriterPage.page 0 1
    ⟨by decide, by decide, by decide⟩ (by decide) (by decide)

theorem resolved : (api file).resolve flushed.store closed = some selectedRoot := by
  have obs := ((DirectoryMap.law file.format file.extra file.name _ _).1 _ _ stored).2
  change DirectoryMap.resolve file.format file.name flushed.store closed =
    (Spec.lookup key [(key, value)]).bind TableBytes.read at obs
  rw [Spec.lookup, ite_eq_left rfl] at obs
  exact obs.trans field

theorem decoded {b} (atRoot : flushed.store number = some b) :
    node file.format b = some (.leaf [(key, value)]) := by
  have leaf : Spec.leaf file.format (TableBytes.store flushed.store) page [(key, value)] :=
    stored.2.1.2
  exact (here (p := page) atRoot).symm.trans (Decode.leaf leaf)

-- The one directory slot switches roles to the selected table.
-- No branch or extension reaches a sibling table.
theorem only {i p} (path : Visit (api file).config.links flushed.store (seed closed) i p) :
    i = 0 → p = number := by
  induction path with
  | root entry =>
    obtain ⟨_, same, atRoot⟩ := entry
    cases Option.some.inj same
    exact fun _ => atRoot.symm
  | child _ read edge ih =>
    intro zero
    rcases edge with ⟨same, _, _, _, branch, _⟩ | ⟨_, next, _⟩ | bad
    · rw [ih (same.trans zero)] at read
      cases (decoded read).symm.trans branch
    · cases zero.symm.trans next
    · cases bad

theorem loaded : FlushPages.Loaded file flushed finished selectedRoot index := by
  refine ⟨⟨0, stored⟩, ⟨0, dataPage 0 (by decide) rfl⟩, ?_⟩
  intro k p other
  have impossible : False := by
    induction other with
    | extra _ _ bad => cases bad
    | sibling fromRoot atPage link different =>
      rw [only fromRoot rfl] at atPage
      obtain ⟨_, _, _, found, mem, got, target⟩ := link
      cases (decoded atPage).symm.trans found
      rw [List.eq_of_mem_singleton mem] at got
      cases Option.some.inj (field.symm.trans got)
      exact different ⟨_, rfl, target⟩
    | child _ _ _ ih => exact ih
  exact False.elim impossible

end TransactionFill
