-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TakePlanClient
import BitmapSearchProof
import RegionLimitsProof

namespace MVCC.TakePlan
open BitmapOps Buddy
open MergePlan (Region Fits)
open RegionLimits (Contains Valid)

variable {r : Region} {a b : Grid} {z d i : Nat} {v : Result} {levels : Levels}

theorem path {n} (depth : r.top + 1 - d = n) : Path r a z levels d (run a z levels n d) := by
  induction n generalizing d with
  | zero => exact .limit (Nat.sub_eq_zero_iff_le.mp depth)
  | succ n ih =>
    have order : d ≤ r.top := Nat.le_of_lt_succ
      (Nat.lt_of_sub_pos (depth.symm ▸ Nat.succ_pos _))
    have next : r.top + 1 - (d + 1) = n := by
      rw [← Nat.sub_sub, depth, Nat.add_sub_cancel]
    rw [run]
    cases found : probe a z d levels with
    | some i => exact .hit order found
    | none => exact .up order found (ih next)

theorem bit (ok : Input r a z levels) (order : d ≤ r.top) (found : probe a z d levels = some i) :
    locate a ⟨z, i, d⟩ (levels d).reverse ∧ used a ⟨z, i, d⟩ = false := by
  have search := BitmapSearch.law _ _ (ok.complete d order)
  exact ⟨search.1.symm.trans found, ((search.2.2.2.2 i).mp found).1⟩

theorem marked {p : M1.Page} (layout : Contains r z a) :
    Contains r z (BitmapOps.put a p true) := by
  intro q region free
  rcases BitmapPool.comparePage q p with same | same
  · subst q
    rw [BitmapOps.same] at free
    cases free
  rw [different _ _ _ _ same] at free
  exact layout q region free

theorem halve (room : Valid r a (whole z i d)) :
    Valid r (BitmapOps.put a (right z i d) false) (left z i d) := by
  have atEnd : Fits r (right z i d) := by
    have fit := room.size
    refine ⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2.1, fit.2.2.2.2.1,
      Nat.le_of_succ_le fit.2.2.2.2.2.1, ?_⟩
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
    change (right z i d).stop ≤ r.pages
    rw [stop_eq]
    exact RegionLimits.covers fit
  refine ⟨⟨atEnd.1, atEnd.2.1, atEnd.2.2.1, atEnd.2.2.2.1, atEnd.2.2.2.2.1,
    atEnd.2.2.2.2.2.1, Nat.le_of_succ_le atEnd.2.2.2.2.2.2⟩, ?_⟩
  intro q region free
  rcases BitmapPool.comparePage q (right z i d) with child | child
  · subst q; exact atEnd
  rw [different _ _ _ _ child] at free
  exact room.free q region free

theorem allBusy (ok : Input r a z levels) (large : r.top < d) : Full a z d := by
  intro k le j
  cases e : atBit (a z k) j with
  | true => rfl
  | false =>
    have fit := ok.blocks ⟨z, j, k⟩ rfl e
    exact False.elim (Nat.not_le_of_lt (Nat.lt_of_lt_of_le large le) fit.2.2.2.2.2.1)

theorem oneMore (here : ∀ i, atBit (a z d) i = true) : Full a z d ↔ Full a z (d+1) := by
  refine ⟨fun busy k le => busy k (Nat.le_of_succ_le le), ?_⟩
  intro busy k le
  rcases Nat.eq_or_lt_of_le le with eq | high
  · subst k; exact here
  · exact busy k high

theorem checked (ok : Input r a z levels) (route : Path r a z levels d v) :
    Checked r a z d v := by
  induction route with
  | limit large =>
    exact ⟨⟨fun _ => allBusy ok large, fun _ => rfl⟩, fun _ => rfl, fun _ h => by cases h⟩
  | @hit d i order found =>
    obtain ⟨selected, openBit⟩ := bit ok order found
    refine ⟨⟨(fun h => by cases h), ?_⟩, (fun h => by cases h), ?_⟩
    · intro busy
      have impossible := (busy d (Nat.le_refl _) i).symm.trans openBit
      cases impossible
    · intro j eq
      cases Option.some.inj eq
      exact ⟨.hit selected, ok.blocks _ rfl openBit, marked ok.blocks⟩
  | @up d v order full _ ih =>
    have current := ((BitmapSearch.law _ _ (ok.complete d order)).2.2.2.1.mp full)
    have both := oneMore current
    rw [below]
    cases e : v.index with
    | none =>
      exact ⟨⟨fun _ => both.mpr (ih.exhausted.mp e), fun _ => rfl⟩,
        fun _ => ih.unchanged e, fun _ h => by cases h⟩
    | some i =>
      obtain ⟨taken, fit⟩ := ih.reserved _ e
      refine ⟨⟨(fun h => by cases h), ?_⟩, (fun h => by cases h), ?_⟩
      · intro busy
        cases e.symm.trans (ih.exhausted.mpr (both.mp busy))
      · intro j eq
        cases Option.some.inj eq
        exact ⟨.split taken, halve fit⟩

theorem unique (ok : Input r a z levels) {other} (second : Input r a z other)
    (valid : d ≤ r.top) : probe a z d other = probe a z d levels := by
  have left := BitmapSearch.law _ _ (ok.complete d valid)
  have right := BitmapSearch.law _ _ (second.complete d valid)
  unfold probe
  cases e : BitmapSearch.search (a z d) (levels d) with
  | none => exact right.2.2.2.1.mpr (left.2.2.2.1.mp e)
  | some i => exact (right.2.2.2.2 i).mpr ((left.2.2.2.2 i).mp e)

theorem same (ok : Input r a z levels) {other} (second : Input r a z other)
    (route : Path r a z levels d v) : take r a z d other = v := by
  induction route with
  | @limit d large =>
    rw [take, Nat.sub_eq_zero_of_le large]
    rfl
  | @hit d i valid found =>
    have eq : r.top + 1 - d = (r.top - d) + 1 := Nat.succ_sub valid
    rw [take, eq, run, unique ok second valid, found]
  | @up d v valid miss _ ih =>
    have eq : r.top + 1 - d = (r.top - d) + 1 := Nat.succ_sub valid
    rw [take, Nat.succ_sub_succ] at ih
    rw [take, eq, run, unique ok second valid, miss, ih]

theorem law : Law := by
  intro r a z d levels ok
  have route : Path r a z levels d (take r a z d levels) := path rfl
  exact ⟨route, checked ok route, fun _ next => same ok next route⟩

end MVCC.TakePlan
