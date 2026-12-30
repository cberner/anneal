-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionLimitsClient
import MergePlanProof

namespace MVCC.RegionLimits
open MergePlan BitmapOps Buddy

variable {r u : Region} {a : Grid} {p : M1.Page} {v : Result}

theorem covers (fit : Fits r p) : p.stop ≤ r.pages :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp fit.2.2.2.2.2.2

theorem parentFits (fit : Fits r p) (second : Fits r (buddy p)) :
    Fits r (parent p) := by
  have bound : (parent p).stop ≤ r.pages := by
    change (whole p.region (parent p).index p.order).stop ≤ r.pages
    rw [← stop_eq]
    cases pair p with
    | inl eq => rw [← eq.2]; exact covers second
    | inr eq => rw [← eq.1]; exact covers fit
  have higher : p.order < r.top := by
    apply Nat.lt_of_le_of_ne fit.2.2.2.2.2.1
    intro top
    have atLeast : 2 ^ (r.top + 1) ≤ (parent p).stop := by
      rw [← top]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.not_le_of_lt fit.2.2.2.2.1 (Nat.le_trans atLeast (Nat.le_trans bound fit.1))
  exact ⟨fit.1, fit.2.1, fit.2.2.1, fit.2.2.2.1, fit.2.2.2.2.1, higher,
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr bound⟩

theorem Valid.up (ok : Valid r a p) (other : used a (buddy p) = false) :
    Valid r (BitmapOps.put a (buddy p) true) (parent p) := by
  have size := ok.free (buddy p) rfl other
  refine ⟨parentFits ok.size size, ?_⟩
  intro q region free
  rcases BitmapPool.comparePage q (buddy p) with same | same
  · exact same.symm ▸ size
  rw [BitmapOps.different _ _ _ _ same] at free
  exact ok.free q region free

theorem full (ok : Valid r a p)
    (stop : p.order = r.top ∨ r.width p.order ≤ (buddy p).index) :
    used a (buddy p) = true := by
  cases hit : used a (buddy p) with
  | true => rfl
  | false =>
    have size := ok.free (buddy p) rfl hit
    cases stop with
    | inl eq =>
      have more : p.order < r.top := (parentFits ok.size size).2.2.2.2.2.1
      exact False.elim (Nat.ne_of_lt more eq)
    | inr edge => exact False.elim (Nat.not_lt_of_le edge size.2.2.2.2.2.2)

theorem distinct (p : M1.Page) : buddy p ≠ p := by
  intro eq
  have bad := congrArg (fun q : M1.Page => p.index ^^^ q.index) eq
  change p.index ^^^ (p.index ^^^ 1) = p.index ^^^ p.index at bad
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at bad
  cases bad

def Final (r : Region) (region : Nat) (v : Result) :=
  Fits r v.block ∧ Contains r region v.grid ∧ used v.grid (buddy v.block) = true

theorem stopped (ok : Valid r a p) (busy : used a (buddy p) = true) (why : Route) :
    Final r p.region (stop a p why) := by
  refine ⟨ok.size, ?_, (BitmapOps.different _ _ _ _ (distinct p)).trans busy⟩
  intro q eq bit
  rcases BitmapPool.comparePage q p with same | same
  · subst q; exact ok.size
  have clear := (BitmapOps.different a p q false same).symm.trans bit
  exact ok.free q eq clear

theorem finalState (ok : Valid r a p) (walk : MergePlan.Path r a p v) :
    Final r p.region v := by
  induction walk with
  | top limit => exact stopped ok (full ok (.inl limit)) _
  | outside _ edge => exact stopped ok (full ok (.inr edge)) _
  | busy _ _ hit => exact stopped ok hit _
  | join _ _ miss _ ih => exact ih (ok.up miss)

theorem single (walk : MergePlan.Path r a p v) (busy : used a (buddy p) = true) :
    v.block = p ∧ v.grid = BitmapOps.put a p false := by
  cases walk with
  | join _ _ hit _ => cases busy.symm.trans hit
  | _ => exact ⟨rfl, rfl⟩

theorem agrees {w} (here : Valid r a p) (there : Valid u a p)
    (left : MergePlan.Path r a p v) (right : MergePlan.Path u a p w) :
    w.block = v.block ∧ w.grid = v.grid := by
  induction left generalizing w with
  | top limit => exact single right (full here (.inl limit))
  | outside _ edge => exact single right (full here (.inr edge))
  | busy _ _ hit => exact single right hit
  | join _ _ miss _ ih =>
    cases right with
    | top limit => cases (full there (.inl limit)).symm.trans miss
    | outside _ edge => cases (full there (.inr edge)).symm.trans miss
    | busy _ _ hit => cases hit.symm.trans miss
    | join _ _ _ up =>
      have eq := ih (here.up miss) (there.up miss) up
      exact eq

theorem law : Law := by
  intro r a p ok
  have one := (compute (a := a) ok.size).path
  obtain ⟨fit, inside, buddy⟩ := finalState ok one
  exact ⟨fit, inside, buddy, fun _ other => agrees ok other one (compute other.size).path⟩

end MVCC.RegionLimits
