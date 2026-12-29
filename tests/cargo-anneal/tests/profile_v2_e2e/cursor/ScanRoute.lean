-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanPathSpec
import ScanLists
import Map
import FieldBounds

namespace Scan
open Spec

variable {c : Config} {cmp : Compare} {s : Store} {h : Nat} {t : View}
variable {vs : List View} {ks : List Bytes}

theorem Level.valid (level : Level c s h t vs ks) : live vs :=
  fun u hu => (Tree.tree_laws c s h u (level.children u hu)).1

theorem Level.images (level : Level c s h t vs ks) :
    ∃ page used, s t.root = some page ∧
      Fields.BranchFields c page used (vs.map View.root) ks := by
  let ⟨used, data⟩ := level.data
  let ⟨page, load, fields⟩ := Fields.branch_fields data (Decode.roots level.children)
  exact ⟨page, used, load, fields⟩

-- Recover the child views from the bytes, so two saved paths in the
-- same snapshot cannot disagree about the contents of a shared ancestor.
theorem Level.decode (level : Level c s h t vs ks) :
    readPage c s t.root = some (.branch (vs.map View.root) ks) ∧
      readChildren (readTree c s (h + 1)) (vs.map View.root) = some vs := by
  let ⟨_, data⟩ := level.data
  refine ⟨Decode.branch data (Decode.roots level.children), Decode.children ?_⟩
  intro v mem
  rw [Decode.reconstruct (level.children v mem), ite_eq_left (Nat.lt_succ_self _)]

theorem Level.same {us : List View} {js : List Bytes}
    (one : Level c s h t vs ks) (two : Level c s h t us js) : vs = us := by
  have root := Option.some.inj (one.decode.1.symm.trans two.decode.1)
  have eq := (Node.branch.inj root).1
  have left := one.decode.2
  rw [eq, two.decode.2] at left
  exact (Option.some.inj left).symm

theorem at_child {α : Type} (a b : List α) (u : α) :
    (a ++ u :: b)[a.length]? = some u := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem split_child {α : Type} {vs : List α} {i : Nat} {v : α}
    (slot : vs[i]? = some v) :
    ∃ a b, vs = a ++ v :: b ∧ a.length = i := by
  let ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp slot
  refine ⟨vs.take i, vs.drop (i + 1), ?_, List.length_take_of_le (Nat.le_of_lt hi)⟩
  have same := List.take_append_drop i vs
  rw [List.drop_eq_getElem_cons hi, eq] at same
  exact same.symm

theorem child_bytes {page used : Bytes} {i : Nat} {v : View}
    (fields : Fields.BranchFields c page used (vs.map View.root) ks)
    (slot : vs[i]? = some v) :
    (vs.map View.root)[i]? = some v.root ∧
      Fields.ChildAt page ks.length i v.root := by
  have atPage : (vs.map View.root)[i]? = some v.root := by
    rw [List.getElem?_map, slot]
    rfl
  let ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atPage
  rw [fields.count] at bound
  let ⟨q, atQ, bytes⟩ := fields.child i (Nat.le_of_lt_succ bound)
  rw [Option.some.inj (atQ.symm.trans atPage)] at bytes
  exact ⟨atPage, bytes⟩

-- Every fence has a live row on its left, even when the fence itself is
-- absent. This supplies the sortedness premise for the model probes.
private theorem witness (part : Partition c vs ks) (ne : live vs) :
    ∀ k, k ∈ ks → ∃ e, e ∈ contents vs ∧ (e.1 = k ∨ c.lt e.1 k) := by
  induction part with
  | last v => intro k hk; cases hk
  | @next v vs k ks cap _ _ ih =>
    intro q hq
    rw [Tree.contents_cons]
    cases List.mem_cons.mp hq with
    | inl same =>
      let ⟨e, _, eq⟩ := List.exists_cons_of_ne_nil (ne v (.head _))
      have he : e ∈ v.rows := by rw [eq]; exact .head _
      rw [same]
      exact ⟨e, List.mem_append_left _ he, cap _ he⟩
    | inr tail =>
      let ⟨e, he, left⟩ := ih (fun x hx => ne x (.tail v hx)) q tail
      exact ⟨e, List.mem_append_right _ he, left⟩

private theorem separators (tr : Transitive c) (part : Partition c vs ks)
    (ne : live vs) : ks.Pairwise c.lt := by
  induction part with
  | last _ => exact .nil
  | @next v vs k ks _ below rest ih =>
    have ok : live vs := fun x hx => ne x (.tail v hx)
    refine .cons ?_ (ih ok)
    intro q hq
    let ⟨e, he, cap⟩ := witness rest ok q hq
    cases cap with
    | inl eq => rw [← eq]; exact below _ he
    | inr lt => exact tr _ _ _ (below _ he) lt

private theorem keys {xs : List Entry} (sorted : ordered c xs) :
    (xs.map Prod.fst).Pairwise c.lt := by
  induction xs with
  | nil => exact .nil
  | cons e xs ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    refine .cons ?_ (ih rest)
    intro k mem
    let ⟨i, found⟩ := getIndex mem
    rw [List.getElem?_map] at found
    cases eq : xs[i]? with
    | none => rw [eq] at found; cases found
    | some y =>
      rw [eq] at found
      cases found
      exact first y (List.mem_of_getElem? eq)

theorem routing (ord : KeyOrder c cmp) : Routing c cmp (model cmp) := by
  constructor
  · intro page xs _ sorted k
    let ⟨i, hit, found, loc⟩ := MapProof.position_ok ord k
      (ks := xs.map Prod.fst) (keys sorted)
    exact ⟨i, hit, loc, found, found⟩
  · intro p page vs ks used fields part ne k
    let ⟨i, hit, v, probe, slot, _⟩ := MapProof.route ord vs ks part ne k
    let ⟨j, flag, found, loc⟩ :=
      MapProof.position_ok ord k (separators ord.trans part ne)
    cases Option.some.inj (found.symm.trans probe)
    exact ⟨i, hit, v, slot, loc, probe, probe, (child_bytes fields slot).2⟩

end Scan
