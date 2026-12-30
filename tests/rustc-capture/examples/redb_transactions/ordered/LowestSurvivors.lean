-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestSources

namespace MVCC.LowestExtent
open BitmapOps Buddy
open TakePlan (Input take)

variable {a b : Grid} {p q : M1.Page} {z d i x : Nat}

theorem cleared {value} (free : used a q = false)
    (other : q ≠ p ∨ value = false) : used (BitmapOps.put a p value) q = false := by
  rcases BitmapPool.comparePage q p with same | same
  · subst q
    rw [BitmapOps.same]
    exact other.resolve_left (fun h => h rfl)
  rw [different _ _ _ _ same]
  exact free

-- A split keeps the same base address. A free block that disappears
-- during alloc_inner must have supplied the address it returns.
theorem unaffected (free : used a q = false) (pick : Reservation.Take a p b) :
    used b q = false ∨ q.start = p.start := by
  induction pick with
  | @hit p _ found =>
    rcases BitmapPool.comparePage q p with same | same
    · exact .inr (congrArg M1.Page.start same)
    · exact .inl (cleared free (.inl same))
  | split _ ih =>
    rcases ih with old | eq
    · exact .inl (cleared old (.inr rfl))
    · exact .inr (eq.trans (start_eq _ _ _).symm)

theorem first (p : M1.Page) :
    (parent p).start ≤ p.start ∧ (parent p).start ≤ (buddy p).start := by
  have small := Nat.le_of_eq (start_eq p.region (parent p).index p.order).symm
  have large := firstHalf p.region (parent p).index p.order
  rcases pair p with ⟨this, other⟩ | ⟨this, other⟩
  · exact ⟨Nat.le_trans small (Nat.le_of_eq (congrArg M1.Page.start this.symm)),
      Nat.le_trans large (Nat.le_of_eq (congrArg M1.Page.start other.symm))⟩
  · exact ⟨Nat.le_trans large (Nat.le_of_eq (congrArg M1.Page.start this.symm)),
      Nat.le_trans small (Nat.le_of_eq (congrArg M1.Page.start other.symm))⟩

-- A loser can merge with a candidate that would otherwise be
-- considered later. The parent is at least as large and starts at
-- the earlier address, so that opportunity remains available.
theorem covers (release : BitmapPool.Give a p b) (ok : Eligible z d q)
    (free : q = p ∨ used a q = false) : Available b z d q.start := by
  induction release generalizing q with
  | @clear a p =>
    refine ⟨q, ok, ?_, Nat.le_refl _⟩
    rcases free with rfl | clear
    · exact BitmapOps.same _ _ _
    · exact cleared clear (.inr rfl)
  | @merge a p b bit _ ih =>
    have merged (same : q = p ∨ q = buddy p) : Available b z d q.start := by
      rcases same with eq | eq <;> subst q
      · exact (ih (q := parent p) ⟨ok.1, Nat.le_succ_of_le ok.2⟩ (.inl rfl)).later (first p).1
      · exact (ih (q := parent p) ⟨ok.1, Nat.le_succ_of_le ok.2⟩ (.inl rfl)).later (first p).2
    rcases free with eq | old
    · exact merged (.inl eq)
    rcases BitmapPool.comparePage q (buddy p) with same | same
    · exact merged (.inr same)
    · exact ih ok (.inr (cleared old (.inl same)))

theorem survives (release : BitmapPool.Give a p b) (found : Available a z d x) :
    Available b z d x := by
  obtain ⟨q, ok, free, bound⟩ := found
  exact (covers release ok (.inr free)).later bound

variable {r : MergePlan.Region} {levels : TakePlan.Levels}

theorem minimum (ok : Input r a z levels)
    (found : (take r a z d levels).index = some i) (j : Nat)
    (free : atBit (a z d) j = false) : i ≤ j := by
  have fits := ok.blocks ⟨z, j, d⟩ rfl free
  have order : d ≤ r.top := fits.2.2.2.2.2.1
  obtain ⟨k, hit, earlier⟩ := BitmapSearch.firstFree (ok.complete d order) free
  have eq : TakePlan.probe a z d levels = some k := hit
  rw [TakePlan.take, Nat.succ_sub order, TakePlan.run, eq] at found
  have same : k = i := Option.some.inj found
  exact same ▸ earlier

theorem exhausted (ok : Input r a z levels) (noneAt : (take r a z d levels).index = none)
    (found : Available a z d x) : False := by
  obtain ⟨⟨u, j, k⟩, ⟨region, valid⟩, clear, _⟩ := found
  change u = z at region
  subst u
  have busy := ((TakePlan.law _ _ _ _ _ ok).2.1.exhausted.mp noneAt) k valid j
  cases busy.symm.trans clear

theorem remains (ok : Input r a z levels) (found : (take r a z d levels).index = some i)
    (available : Available a z d x) :
    (M1.Page.mk z i d).start ≤ x ∨ Available (take r a z d levels).grid z (d + 1) x := by
  obtain ⟨⟨u, j, k⟩, ⟨region, valid⟩, free, raw⟩ := available
  change u = z at region
  change d ≤ k at valid
  subst u
  rcases Nat.eq_or_lt_of_le valid with eq | lt
  · subst k
    exact .inl (Nat.le_trans (Nat.mul_le_mul_right _ (minimum ok found j free)) raw)
  · have reservation := ((TakePlan.law _ _ _ _ _ ok).2.1.reserved i found).1
    rcases unaffected free reservation with kept | used
    · exact .inr ⟨⟨z, j, k⟩, ⟨rfl, lt⟩, kept, raw⟩
    · exact .inl (used ▸ raw)

end MVCC.LowestExtent
