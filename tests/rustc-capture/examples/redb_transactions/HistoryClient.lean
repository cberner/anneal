-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapProof
import QueryClient

namespace MVCC.Isolation.Maps
open Anneal.Redb

variable {cfg : Reclaim.Config} {fmt : Layout}
  {dir : Directory cfg fmt} {ord : KeyOrder}
  {x y z : World (Contents ord)} {before after : List (Event (Contents ord))}

-- One bound for all point keys and ordered scans at the observation
-- site. The two traversals start in the *present* store. Their answer
-- is specified by the same historical, ordered contents, even after
-- both header slots have changed. The directory can project a missing
-- table to an empty map. A typed open still requires a present table.
def Observations (dir : Directory cfg fmt) (z : World (Contents ord))
    (s : Snapshot (Contents ord)) :=
  (dir.resolve z.store s.root = none →
    ∀ q v, ¬(api dir ord).read z.store s.root q v) ∧
  ∀ r, dir.resolve z.store s.root = some r →
  let p := index r
  Readers.Represents fmt (decodePage fmt) ord z.store (dir.resolve z.store) s ∧
  ∃ depth, ∀ fuel, depth < fuel →
    (∀ k, get fmt ord z.store p k fuel = some (lookup ord k s.data.entries)) ∧
    ∀ l h rev,
      let xs := range s.data l h rev
      rangeScan fmt ord z.store p l h rev fuel = some xs ∧
      (∀ e, e ∈ xs ↔ e ∈ s.data.entries ∧ inRange ord l h e.1 = true) ∧
      Ascending (if rev then ord.reverse else ord) xs

theorem observations (s : Snapshot (Contents ord))
    (rep : tree dir z.store s.root s.data) : Observations dir z s := by
  constructor
  · intro missing _ _ read
    have found : (dir.resolve z.store s.root).isSome = true := read.1
    rw [missing] at found
    cases found
  intro r success
  unfold tree Directory.table at rep
  rw [success] at rep
  change ValidTree fmt ord z.store (index r) s.data.entries at rep
  let ⟨d, point⟩ := get_correct rep
  let ⟨n, scan⟩ := rangeScan_correct rep
  refine ⟨⟨_, success, rep⟩, max d n, ?_⟩
  intro fuel bound
  exact ⟨fun k => point k fuel (Nat.lt_of_le_of_lt (Nat.le_max_left ..) bound),
    fun l h rev =>
      ⟨scan l h rev fuel (Nat.lt_of_le_of_lt (Nat.le_max_right ..) bound),
        range_correct s.data l h rev⟩⟩

-- An excluded upper bound and its complementary lower bound (or
-- vice versa) split the actual ordered sequence into adjacent parts,
-- even when comparator-equivalent keys have different representations.
theorem partition (hi lo : Anneal.Redb.Bound)
    (complement : ∀ k,
      inRange ord lo .unbounded k = !inRange ord .unbounded hi k)
    (remaining : ∀ k q, ord.lt k q = true →
      inRange ord .unbounded hi k = false → inRange ord .unbounded hi q = false)
    {xs} (sorted : Ascending ord xs) :
    scan ord .unbounded hi xs ++ scan ord lo .unbounded xs = xs := by
  induction sorted with
  | nil => rfl
  | @cons x xs earlier _ ih =>
    let left := scan ord .unbounded hi xs
    let right := scan ord lo .unbounded xs
    change (if inRange ord .unbounded hi x.1 then x :: left else left) ++
      (if inRange ord lo .unbounded x.1 then x :: right else right) = x :: xs
    rw [complement x.1]
    cases first : inRange ord .unbounded hi x.1 with
    | true => exact congrArg (List.cons x) ih
    | false =>
      have empty : left = [] := by
        cases eq : left with
        | nil => rfl
        | cons y tail =>
          have mem : y ∈ left := eq.symm ▸ List.mem_cons_self ..
          let ⟨ys, inside⟩ := (scan_mem ord .unbounded hi xs y).mp mem
          rw [remaining _ _ (earlier y ys) first] at inside
          cases inside
      change left ++ right = xs at ih
      change left ++ x :: right = x :: xs
      rw [empty, List.nil_append] at ih
      rw [empty, List.nil_append, ih]

theorem allRows (ord : KeyOrder) (xs : List Anneal.Redb.Entry) :
    scan ord .unbounded .unbounded xs = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

theorem beforeKey (m : Contents ord) (k : Blob) :
    scan ord .unbounded (.excluded k) m.entries ++
      scan ord (.included k) .unbounded m.entries = m.entries := by
  apply partition _ _ _ _ m.sorted
  · intro b
    simp [inRange]
  · intro x y xy ge
    exact ord.asymm _ _ (ord.le_lt k x y ge xy)

theorem afterKey (m : Contents ord) (k : Blob) :
    scan ord .unbounded (.included k) m.entries ++
      scan ord (.excluded k) .unbounded m.entries = m.entries := by
  apply partition _ _ _ _ m.sorted
  · intro b
    simp [inRange]
  · intro x y xy gt
    simp [inRange] at gt ⊢
    exact ord.lt_le k x y gt (ord.asymm x y xy)

theorem startRows (dir : Directory cfg fmt) (m : Contents ord) (seek : Gap.Seek) :
    (Gap.start (api dir ord) m seek).rows = m.entries := by
  have before : ∀ k, (Gap.mk
      (range m .unbounded (.excluded k) true)
      (range m (.included k) .unbounded false)).rows = m.entries := by
    intro k
    simp only [Gap.rows, range, ite_true, Bool.false_eq_true, ite_false,
      List.reverse_reverse]
    exact beforeKey m k
  have after : ∀ k, (Gap.mk
      (range m .unbounded (.included k) true)
      (range m (.excluded k) .unbounded false)).rows = m.entries := by
    intro k
    simp only [Gap.rows, range, ite_true, Bool.false_eq_true, ite_false,
      List.reverse_reverse]
    exact afterKey m k
  rcases seek with ⟨u, b⟩
  cases u with
  | false =>
    cases b with
    | unbounded => exact allRows ord m.entries
    | included k => exact before k
    | excluded k => exact after k
  | true =>
    cases b with
    | unbounded =>
      change (scan ord .unbounded .unbounded m.entries).reverse.reverse ++ [] = _
      rw [List.reverse_reverse, List.append_nil, allRows]
    | included k => exact after k
    | excluded k => exact before k

-- Apply the milestone theorem at an arbitrary cut, including inside
-- a writer's lifetime. Lookup, ordered ranges and mixed-direction
-- cursors all see the last publication before that cut.
theorem snapshot (ok : Valid (api dir ord) x)
    (prefixPath : History (api dir ord) x before y) :
    let s := (replay (api dir ord) x before).visible
    let i := y.db.readers.next
    (∀ after z, History (api dir ord) y.acquire after z →
      ∀ h t, z.owns i h t → t = s ∧ Observations dir z s) ∧
    (∀ l u rev bs out z owner,
      Walk (api dir ord) y.acquire i l u rev bs out z owner →
      (∃ trace, History (api dir ord) y.acquire trace z) ∧ z.owns i owner s ∧
      out = consume (range s.data (bound l) (bound u) rev) bs) ∧
    ∀ cursor seek ms out z,
      Gap.Tour (api dir ord) y.acquire i cursor seek ms out z →
      let g := Gap.start (api dir ord) s.data seek
      g.rows = s.data.entries ∧ out = g.play ms := by
  have correct := laws dir ord
  have cut := (isolationLaw _ _ _ _ _ correct ok prefixPath).2
  refine ⟨?_, cut.2.2.2, fun h pos ms out z tour =>
    ⟨startRows _ _ _, (Gap.law.2.2 _ _ _ _ _ correct ok prefixPath
      h pos ms out z tour).2⟩⟩
  intro after z tail h t has
  have valid := (tail.verify correct (prefixPath.verify correct ok).1.acquire).1
  have same := ((cut.2.2.1 after z tail).2 h t has).1
  have proof := (valid.pins _ (.inl (Readers.Has.holds has))).backed.tree
  exact ⟨same, same ▸ observations t proof⟩

end MVCC.Isolation.Maps
