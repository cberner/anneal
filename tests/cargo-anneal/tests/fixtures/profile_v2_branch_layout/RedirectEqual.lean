-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RedirectSpec
import Init.Data.List.Lemmas

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

theorem fields {p q : Page} :
    (p.region = q.region ∧ p.index = q.index ∧ p.order = q.order) ↔ p = q := by
  cases p
  cases q
  exact ⟨fun h => by dsimp only at h; rw [h.1, h.2.1, h.2.2],
    fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

theorem comparePages (p q : Page) : p = q ∨ p ≠ q := by
  by_cases h : p.region = q.region ∧ p.index = q.index ∧ p.order = q.order
  · exact .inl (fields.mp h)
  · exact .inr (fun eq => h (fields.mpr eq))

theorem equality (p q : Page) : Equality p q := by
  by_cases region : p.region = q.region
  · by_cases idx : p.index = q.index
    · refine .yes rfl region (.yes rfl idx (.jump rfl (.done rfl ?_)))
      exact ⟨fun h => fields.mp ⟨region, idx, h⟩, fun h => (fields.mpr h).2.2⟩
    · refine .yes rfl region (.no rfl idx (.jump rfl (.jump rfl (.done rfl ?_))))
      exact fun h => idx (fields.mpr h).2.1
  · refine .no rfl region (.jump rfl (.jump rfl (.done rfl ?_)))
    exact fun h => region (fields.mpr h).1

theorem Redirect.skip (r : Redirect) :
    r.same = true ↔ r.child = r.before ∧ (r.a.sum r.i).toNat = 999 := by
  unfold same equal
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, fields]

end TreeFlow
