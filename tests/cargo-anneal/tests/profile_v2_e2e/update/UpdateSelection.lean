-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateDeletePath
import UpdateLawSpec

namespace Update
open Spec PageLog TreeFlow TreeEdit

private theorem select {c cmp d s h v} (order : KeyOrder c cmp)
    (data : Present c s d) (image : Image c d h v) (k : Bytes) :
    ∃ (t : Driver.Search) (hit : Bool), t.p = v.root ∧ t.Open d s hit ∧
      Selected cmp k hit t ∧ (lookup k v.rows).isSome = hit := by
  induction h generalizing v with
  | zero =>
    have loc : d v.root = some (.leaf v.rows) := image.2
    have leaf : Spec.leaf c s v.root v.rows := data _ _ loc
    obtain ⟨page, read, fields⟩ := Fields.leaf_fields leaf
    obtain ⟨i, hit, run, same⟩ :=
      (Point.routing false order).1 page _ fields leaf.2.2.1 k
    have bound := run.1.1
    rw [List.length_map] at bound
    have below : hit = true → i < v.rows.length := by
      intro yes
      have lt := (List.getElem?_eq_some_iff.mp (run.1.2.1.mp yes)).1
      rw [List.length_map] at lt
      exact lt
    refine ⟨.stop v.root page v.rows i v.root false, hit, rfl,
      ⟨loc, read, bound, below⟩, run.2.1, ?_⟩
    rw [same]
    cases hit with
    | false => rfl
    | true =>
      rw [List.getElem?_eq_some_iff.mpr ⟨below rfl, rfl⟩]
      rfl
  | succ h ih =>
    obtain ⟨vs, ks, loc, part, rows, _, sub⟩ := image
    obtain ⟨valid, _, base⟩ := data _ _ loc
    obtain ⟨page, read, fields⟩ := Fields.branch_fields base valid
    have live : Spec.live vs := fun x mem => (sub x mem).nonempty data
    obtain ⟨i, eq, w, atChild, next, same⟩ :=
      (Point.routing false order).2 v.root _ _ _ _ fields part live k
    obtain ⟨t, hit, root, look, below, found⟩ :=
      ih (sub w (List.mem_of_getElem? atChild))
    refine ⟨.frame v.root page (vs.map View.root) ks i t (subtree v.root),
      hit, rfl, ⟨loc, read, ?_, look, fun _ => ⟨_, _, rfl⟩⟩,
      ⟨⟨eq, next.2.1⟩, below⟩, ?_⟩
    · rw [List.getElem?_map, atChild, Option.map_some, root]
    · rw [rows, same]
      exact found

theorem selection {c cmp} (order : KeyOrder c cmp) : Selection c cmp :=
  fun _ _ _ _ start => select order start.1.2.2 start.image

end Update
