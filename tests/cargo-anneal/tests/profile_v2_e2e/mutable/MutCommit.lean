-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutReturned
import MutDeleted
import TreeCheckVerify

namespace MutCursor
open Spec TreeFlow TreeFlow.RemovePath

variable {a : Profile} {i : Image}
variable {pos : Scan.Data} {l r u v : List Entry} {e : Entry} {t : View}

theorem Valid.live (valid : Valid a i) (view : i.view = some t) :
    WellFormedTree a.cfg i.db i.height t ∧ t.rows.length < 2 ^ 64 := by
  unfold Valid at valid
  rw [view] at valid
  exact valid

theorem Image.live (view : i.view = some t) : i.rows = t.rows := by
  rw [Image.rows, view]

-- Read back the bytes selected by the installed child, including the
-- case where finishing a singleton deletion clears the root entirely.
theorem from_root {dir db h ys root}
    (result : TreeEdit.After a.cfg dir db h ys root) (fits : ys.length < 2 ^ 64) :
    ∃ j, j.db = db ∧ j.rows = ys ∧ j.view.map View.root = root.map Prod.fst ∧
      (j.height = h ∨ j.height + 1 = h) ∧ Valid a j ∧ Installed a j dir := by
  cases root with
  | none =>
    obtain ⟨rfl, rfl⟩ := result
    exact ⟨⟨db, 0, none⟩, rfl, rfl, rfl, .inl rfl, True.intro, rfl⟩
  | some child =>
    obtain ⟨k, height, t, same, rows, valid, _, _, tracked, read⟩ := result
    rw [← same] at read
    rw [← rows] at fits
    exact ⟨⟨db, k, some t⟩, rfl, rows, congrArg some same, height,
      ⟨valid, fits⟩, tracked, read⟩

theorem Selected.commit {allow d x log p}
    (pick : Selected a i allow d pos l r t x e u v log) (valid : Valid a i)
    (grant : Granted a i t x (d.slot x) p) :
    ∃ j, Applied a i p (d.slot x) j ∧ OldPair a i p (d.slot x) e ∧
      Deleted a i j e u v := by
  have old := valid.live pick.view
  have rows := Image.live pick.view
  have height := Nat.lt_trans (Point.height old.1 old.2) (show 128 < 2 ^ 64 by decide)
  have remove := (TreeCheck.edits a.order grant.sep).1.2.2.2
  obtain ⟨checked, calls, _, finish, verified, untouched, done⟩ :=
    remove p.job p.dir i.db i.height t p.search p.hops p.reply p.edits p.ids
      p.sum p.root p.finish grant.base grant.cfg grant.root height grant.edit grant.install
  have first := old_pair grant checked.2.2.1 pick.row
  obtain ⟨one, _, single⟩ := calls.2.2 grant.single
  have pop := single grant.inPlace _ grant.slot
  rw [grant.cfg] at pop
  rw [one] at finish
  obtain ⟨writes, protect, db, run, present, disjoint, other, ys, effect, count, result⟩ := done
  rw [one] at count
  have fits := Nat.lt_trans (show ys.length < t.rows.length from Nat.le_of_eq count) old.2
  obtain ⟨j, store, same, root⟩ := from_root (a := a) result fits
  have before := rows.trans (pick.here.rows.trans pick.step.split)
  have hit := Direct.dropKey (key := e.1) ⟨_, e.2, grant.slot, first.2.1⟩ effect
  rw [← rows] at hit count pop finish
  have after := same.trans (survivors valid before hit)
  refine ⟨j, ?_, first, deleted valid root.2.2.1 before after ?_⟩
  · exact ⟨pop, finish, verified, untouched,
      ⟨writes, protect, db, run, present, disjoint, other, store.symm⟩, root⟩
  · rw [same, count]

end MutCursor
