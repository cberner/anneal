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

private theorem one {s t op} (ready : s.ready c) (step : Step fixed c cmp s op t) :
    t.ready c ∧ op.answer s.rows ∧ t.rows = op.rows cmp s.rows := by
  cases step with
  | @edit t k value prior header count out valid root =>
    obtain ⟨level, tree, same, size, bound, _, change⟩ := out
    have eq := (Ordered.Edit.uniqueView valid change.valid (root.trans same.symm)).2
    refine ⟨⟨valid, ?_⟩, change.old, ?_⟩
    · change (Update.rows t.root).length < _
      rwa [eq, size]
    · change Update.rows t.root = edit cmp k value (Update.rows s.root)
      rw [eq]
      exact change.exactRows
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
