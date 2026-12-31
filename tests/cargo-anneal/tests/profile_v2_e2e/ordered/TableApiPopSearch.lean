-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopCursorSpec
import UpdateProbe
import UpdateDeletePath
import EntryCuts
import ScanLaws

namespace TableApi.Pop
open Spec Dispatch Point

open PageLog TreeFlow TreeEdit

variable {c : Config} {cmp : Compare} {d : Directory} {s : Store}
  {t : View} {h : Nat} {k : Bytes} {e : Entry}

-- The pivot at a branch is an inclusive upper fence. Equality goes
-- left, even when a different code path provided the saved index.
theorem branchSlot {vs : List View} {ks : List Bytes} {u : View}
    {i j : Nat} (order : KeyOrder c cmp) (part : Partition c vs ks)
    (slot : vs[i]? = some u) (row : e ∈ u.rows)
    (bound : j ≤ ks.length)
    (lo : ∀ a q, ks[a]? = some q → a < j → c.lt q e.1)
    (hi : ∀ a q, ks[a]? = some q → j ≤ a → q = e.1 ∧ j = a ∨ c.lt e.1 q) :
    i = j := by
  induction part generalizing i j with
  | last v =>
    have top : i < 1 := (List.getElem?_eq_some_iff.mp slot).1
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ top)).trans
      (Nat.eq_zero_of_le_zero bound).symm
  | @next v vs q ks left right _ ih =>
    cases i with
    | zero =>
      have same : v = u := Option.some.inj slot
      subst v
      cases j with
      | zero => rfl
      | succ j =>
        exact False.elim (MapProof.irrefl order e.1
          (across order (left _ row) (lo 0 q rfl (Nat.zero_lt_succ _))))
    | succ i =>
      have below : vs[i]? = some u := slot
      cases j with
      | zero =>
        have smaller := right _ (memberRows (List.mem_of_getElem? below) row)
        apply False.elim
        apply MapProof.irrefl order e.1
        cases hi 0 q rfl (Nat.le_refl _) with
        | inl atKey => exact atKey.1 ▸ smaller
        | inr lt => exact order.trans _ _ _ lt smaller
      | succ j =>
        apply congrArg Nat.succ
        refine ih below (Nat.le_of_succ_le_succ bound) ?_ ?_
        · exact fun a b atB lt => lo (a + 1) b atB (Nat.succ_lt_succ lt)
        · intro a b atB ge
          cases hi (a + 1) b atB (Nat.succ_le_succ ge) with
          | inl eq => exact .inl ⟨eq.1, Nat.succ.inj eq.2⟩
          | inr lt => exact .inr lt

theorem keySlot {ks : List Bytes} {i : Nat} (order : KeyOrder c cmp)
    (sorted : ks.Pairwise c.lt) (slot : ks[i]? = some k) :
    position cmp k ks = some (i, true) := by
  obtain ⟨j, hit, found, _, yes, lo, hi⟩ := MapProof.position_ok order k sorted
  have le : j ≤ i := Nat.le_of_not_gt (fun lt => MapProof.irrefl order k (lo i k slot lt))
  have eq : j = i := by
    cases hi i k slot le with
    | inl same => exact same.2
    | inr lt => exact False.elim (MapProof.irrefl order k lt)
  subst j
  rw [yes.mpr slot] at found
  exact found

private def Contains (e : Entry) : Driver.Search → Prop
  | .stop _ _ xs i _ _ => xs[i]? = some e
  | .frame _ _ _ _ _ rest _ => Contains e rest

private theorem search {a : Driver.Search} (order : KeyOrder c cmp)
    (data : Present c s d) (image : Image c d h t) (root : a.p = t.root)
    (live : a.Open d s true) (found : Contains e a) :
    e ∈ t.rows ∧ Update.Selected cmp e.1 true a := by
  induction a generalizing h t with
  | stop p page xs i q own =>
    obtain ⟨loc, read, _⟩ := live
    have rows := (image.ofLeaf ((congrArg d root.symm).trans loc)).2
    rw [rows]
    have here : xs[i]? = some e := found
    have sorted := (Update.fields data loc read).2
    refine ⟨List.mem_of_getElem? here, keySlot order (MapProof.sorted_keys sorted) ?_⟩
    rw [List.getElem?_map, here]; rfl
  | frame p page ps ks i child after ih =>
    obtain ⟨loc, _, index, lower, _⟩ := live
    obtain ⟨n, vs, _, rfl, part, rows, _, sub⟩ :=
      image.ofBranch ((congrArg d root.symm).trans loc)
    rw [List.getElem?_map] at index
    cases atNode : vs[i]? with
    | none => rw [atNode] at index; cases index
    | some next =>
      rw [atNode] at index
      have atRoot : next.root = child.p := Option.some.inj index
      have mem := List.mem_of_getElem? atNode
      obtain ⟨below, route⟩ := ih (sub next mem) atRoot.symm lower found
      have valid : Spec.live vs := fun x m => (sub x m).nonempty data
      have sorted := MapProof.sorted_separators order.trans part valid
      obtain ⟨j, hit, ok, bound, _, lo, hi⟩ := MapProof.position_ok order e.1 sorted
      have same := branchSlot order part atNode below bound lo hi
      rw [rows]
      exact ⟨memberRows mem below, ⟨hit, same.symm ▸ ok⟩, route⟩

private theorem atTip {j : TreeFlow.RemovePath.Job} {i : Nat} (w : Direct.Cuts.Path)
    (ids : j.a.ids = [i]) (row : j.xs[i]? = some e) : Contains e (w.up j).t := by
  induction w with
  | leaf =>
    change j.xs[j.a.ids.headD 0]? = some e
    rw [ids]; exact row
  | branch _ _ _ ih => exact ih

-- Discharge the point-delete probe precondition from the endpoint and
-- the local reads alone. Pop itself does not search a second time.
theorem sampled {j : TreeFlow.RemovePath.Job} {i : Nat} {w : Direct.Cuts.Path}
    (order : KeyOrder c cmp) (base : TreeEdit.Starts c d s h t)
    (root : (w.up j).t.p = t.root) (live : (w.up j).t.Open d s true)
    (ids : j.a.ids = [i]) (row : j.xs[i]? = some e) :
    Update.Sampled c cmp e.1 true (w.up j).t :=
  (Update.probes order _ _ _ _ _ _ _ base root live).mpr
    (search order base.1.2.2 base.image root live (atTip w ids row)).2

end TableApi.Pop
