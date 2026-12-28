-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec

namespace Point
open Spec

-- A client can dispose of the table and look up the page number in
-- another store. Only the allocation behind the old guard must stay
-- live. No equality between the two table snapshots is needed.
theorem oldRead {fixed c cmp s h t q v}
    (req : ReadArgs) (law : Lookup fixed c cmp) (tree : WellFormedTree c s h t)
    (size : t.rows.length < 2 ^ 64) (key : typed fixed q)
    (member : (q, v) ∈ t.rows) :
    ∃ image g, s t.root = some image ∧
      Read req fixed c cmp s ⟨t.root, image⟩ t.rows.length q
        (fun _ => none) (.hit g) ∧
      ∀ b, Held g.source b → ValueRead fixed g v b := by
  let ⟨_, find, image, loaded, _, query⟩ := law.2.2 s h t tree size req
  let ⟨answer, run, ok, _⟩ := query q key (fun _ => none)
  have found := ((find q).1 v).mpr member
  cases answer with
  | miss =>
    change t.get q = none at ok
    rw [found] at ok
    cases ok
  | failed => cases ok
  | hit g =>
    let ⟨w, atKey, slice⟩ := ok
    rw [found] at atKey
    cases atKey
    exact ⟨image, g, loaded, run, slice.2⟩

theorem gap {fixed c cmp s h t q}
    (req : ReadArgs) (law : Lookup fixed c cmp) (tree : WellFormedTree c s h t)
    (size : t.rows.length < 2 ^ 64) (key : typed fixed q)
    (noRow : ∀ v, (q, v) ∉ t.rows) :
    ∃ image, s t.root = some image ∧
      Read req fixed c cmp s ⟨t.root, image⟩ t.rows.length q
        (fun _ => none) .miss := by
  let ⟨_, find, image, loaded, _, query⟩ := law.2.2 s h t tree size req
  let ⟨answer, run, ok, _⟩ := query q key (fun _ => none)
  cases answer with
  | miss => exact ⟨image, loaded, run⟩
  | failed => cases ok
  | hit =>
    let ⟨v, found, _⟩ := ok
    exact False.elim (noRow v (((find q).1 v).mp found))

-- Failing an I/O operation and returning an empty Option cannot be
-- substituted for one another on a present key.
theorem lostHit {fixed fault v} :
    ¬Correct fixed fault (some v) .miss :=
  fun bad => by cases bad

theorem noSpuriousError {fixed result p e} :
    ¬Correct fixed (fun _ => none) result (.failed p e) :=
  fun bad => by cases bad

end Point
