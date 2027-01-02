-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedHistorySpec
import MapEditRows
import Init.RCases

namespace Ordered.History
open Spec

variable {fixed : Bool} {c : Config} {cmp : Compare}

theorem edited {s : Version} {k value prior db header count}
    (out : Update.Output fixed c cmp s.store s.height s.root k value prior db header count) :
    ∃ t, t.store = db ∧ Step fixed c cmp s (.edit k value prior) t := by
  have witness := out
  obtain ⟨level, root, same, _, _, _, change⟩ := out
  exact ⟨⟨db, level, root⟩, rfl, .edit witness change.valid same⟩

theorem changed {s t k value prior} (step : Step fixed c cmp s (.edit k value prior) t) :
    Update.Change c cmp s.store s.height s.root k value prior t.store t.height t.root ∧
      t.rows.length < 2 ^ 64 := by
  cases step with
  | edit out valid root =>
    obtain ⟨level, tree, same, size, bound, _, change⟩ := out
    obtain ⟨depth, view⟩ := Ordered.Edit.uniqueView valid change.valid (root.trans same.symm)
    rw [← depth, ← view] at change
    refine ⟨change, ?_⟩
    change (Update.rows t.root).length < _
    rwa [view, size]

private theorem one {s t op} (ready : s.ready c) (step : Step fixed c cmp s op t) :
    t.ready c ∧ op.answer s.rows ∧ t.rows = op.rows cmp s.rows := by
  cases op with
  | edit k value prior =>
    obtain ⟨change, bound⟩ := changed step
    exact ⟨⟨change.valid, bound⟩, change.old, change.exactRows⟩
  | relocate =>
    cases step with
    | @relocate view plan mem root out =>
      have rows : s.rows = view.rows := by
        unfold Version.rows
        rw [root, Update.singleton]
      have size := ready.2
      rw [rows] at size
      refine ⟨⟨out.valid, ?_⟩, trivial, ?_⟩
      · simpa only [Version.rows, Update.singleton, Spec.relocate] using size
      · change Update.rows (some (Spec.relocate (Reloc.address plan mem) view)) = s.rows
        rw [Update.singleton, rows]
        rfl

theorem determined : Determined fixed c cmp := by
  intro s ops t ready runs
  induction runs with
  | done => exact ⟨ready, trivial, rfl⟩
  | next step _ ih =>
    obtain ⟨newReady, response, eq⟩ := one ready step
    obtain ⟨valid, replies, rows⟩ := ih newReady
    rw [eq] at replies rows
    exact ⟨valid, ⟨response, replies⟩, rows⟩

end Ordered.History
