-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdatePathSpec
import ProbeBranch
import TreeReach
import FlowFields
import FieldBounds

namespace Update
open Spec PageLog TreeEdit TreeFlow

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
  {h i j : Nat} {t : View} {ks : List Bytes} {k : Bytes} {hit eq : Bool}

private theorem earlier (order : KeyOrder c cmp)
    (a : Located c ks k i hit) (b : Located c ks k j eq) : i ≤ j := by
  apply Nat.le_of_not_lt
  intro lt
  have valid := Nat.lt_of_lt_of_le lt a.1
  have atJ : ks[j]? = some ks[j] := List.getElem?_eq_some_iff.mpr ⟨valid, rfl⟩
  have before := a.2.2.1 j _ atJ lt
  apply MapProof.irrefl order k
  cases b.2.2.2 j _ atJ (Nat.le_refl _) with
  | inl same => exact same.1 ▸ before
  | inr after => exact order.trans _ _ _ after before

theorem unique (order : KeyOrder c cmp)
    (a : Located c ks k i hit) (b : Located c ks k j eq) : i = j :=
  Nat.le_antisymm (earlier order a b) (earlier order b a)

-- Interface to the recursive step, shared by insertion and deletion.
-- Agreement with the slot is checked against the output of a search
-- in the actual parent bytes. Recover the child at that very slot.
theorem descend (fixed : Bool) (order : KeyOrder c cmp)
    (present : Present c s d) (image : Image c d h t)
    {p child : Page} {page ps}
    (root : p = t.root) (whereAt : d p = some (.branch ps ks))
    (read : s p = some page) (atChild : ps[i]? = some child)
    (slot : ∀ j hit, Located c ks k j hit →
      position cmp k ks = some (j, hit) → i = j) :
    ∃ n v used eq, Image c d n v ∧ child = v.root ∧
      Fields.BranchFields c page used ps ks ∧
      Point.Branch fixed c cmp p page ks k i eq child ∧
      lookup k t.rows = lookup k v.rows := by
  have loc := (congrArg d root.symm).trans whereAt
  obtain ⟨n, vs, _, rfl, part, rows, _, sub⟩ := image.ofBranch loc
  obtain ⟨valid, used, branch⟩ := present _ _ whereAt
  obtain ⟨bs, same, fields⟩ := Fields.branch_fields branch valid
  cases same.symm.trans read
  have live : Spec.live vs := fun v mem => (sub v mem).nonempty present
  obtain ⟨j, eq, v, atV, run, old⟩ :=
    (Point.routing fixed order).2 p _ vs ks _ fields part live k
  have index := slot j eq run.1 run.2.1
  subst i
  rw [List.getElem?_map, atV, Option.map_some] at atChild
  cases atChild
  rw [rows]
  exact ⟨n, v, used, eq, sub v (List.mem_of_getElem? atV), rfl, fields, run, old⟩

theorem fields {p page xs} (present : Present c s d)
    (loc : d p = some (.leaf xs)) (read : s p = some page) :
    Fields.LeafFields c page xs ∧ ordered c xs := by
  have base : Spec.leaf c s p xs := present p _ loc
  obtain ⟨_, same, ok⟩ := Fields.leaf_fields base
  cases same.symm.trans read
  exact ⟨ok, base.2.2.1⟩

theorem bytes {page xs v} (fields : Fields.LeafFields c page xs)
    (atRow : xs[i]? = some (k, v)) :
    Slot c page xs k i true (some v) := by
  refine ⟨rfl, ?_⟩
  intro w same
  cases same
  exact ⟨atRow, TreeFlow.entry fields atRow⟩

end Update
