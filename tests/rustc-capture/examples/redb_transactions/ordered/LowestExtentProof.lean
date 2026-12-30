-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestSurvivors

namespace MVCC.LowestExtent
open BitmapOps Buddy LowestPlan
open MergePlan (Region)

variable {a b : Grid} {r : Region} {p q : M1.Page} {z d n : Nat} {ts : List Turn}

theorem progress (race : Race r a z d n p b ts) : Progress a z d n p b := by
  induction race with
  | @first l i ok found =>
    have initial : Sources a z d a := fun t fit free => ⟨t, fit, free, Nat.le_refl _⟩
    have issued := (TakePlan.law _ _ _ _ _ ok).2.1.reserved _ found
    have source := taken initial ⟨rfl, Nat.le_refl d⟩ issued.1
    exact ⟨source.1, source.2, fun _ => remains ok found⟩
  | miss _ _ ok empty ih =>
    refine ⟨ih.best, ih.free, ?_⟩
    intro x available
    exact .inl ((ih.remaining x available).resolve_right (exhausted ok empty))
  | @improve n p b past l i prev _ ok found wins ih =>
    have old := ranked prev
    obtain ⟨hit, room⟩ := (TakePlan.law _ _ _ _ _ ok).2.1.reserved _ found
    have candidate : Eligible z d ⟨z, i, n+1⟩ :=
      ⟨rfl, Nat.le_succ_of_le (Nat.le_trans old.low old.high)⟩
    obtain ⟨new, sources⟩ := taken ih.free candidate hit
    have give := (MergePlan.law.1 r (TakePlan.take r b z (n+1) l).grid p old.valid.size).give
    refine ⟨new, returned sources ⟨old.region, old.low⟩ ih.best give, ?_⟩
    intro x available
    rcases ih.remaining x available with prior | rest
    · exact .inl (Nat.le_trans (Nat.le_of_lt wins) prior)
    · exact (remains ok found rest).imp id (survives give)
  | @retain n p b past l i prev _ ok found loses ih =>
    have old := ranked prev
    obtain ⟨hit, room⟩ := (TakePlan.law _ _ _ _ _ ok).2.1.reserved _ found
    have candidate : Eligible z d ⟨z, i, n+1⟩ :=
      ⟨rfl, Nat.le_succ_of_le (Nat.le_trans old.low old.high)⟩
    obtain ⟨new, sources⟩ := taken ih.free candidate hit
    have give := (back room).1
    refine ⟨ih.best, returned sources candidate new give, ?_⟩
    intro x available
    rcases ih.remaining x available with prior | rest
    · exact .inl prior
    · exact (remains ok found rest).imp (Nat.le_trans loses) (survives give)

theorem best (race : Race r a z d r.top p b ts) (x : Nat) :
    Available a z d x ↔ p.start ≤ x := by
  have state := progress race
  refine ⟨fun available => ?_, state.best.later⟩
  rcases state.remaining x available with optimal | ⟨u, eligible, free, _⟩
  · exact optimal
  · have room := (ranked race).valid.free u (eligible.1.trans (ranked race).region.symm) free
    exact False.elim (Nat.not_le_of_lt eligible.2 room.2.2.2.2.2.1)

theorem law : Law := by
  intro r a z d n p b ts race
  refine ⟨progress race, ?_⟩
  intro done
  subst n
  refine ⟨best race, ?_, ?_⟩
  · obtain ⟨q, eligible, free, le⟩ := (progress race).best
    have lowest := (best race q.start).mp ⟨q, eligible, free, Nat.le_refl _⟩
    exact ⟨q, eligible, free, Nat.le_antisymm le lowest⟩
  · intro s u c vs second
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2) (n := d))
    rw [(ranked second).scale, (ranked race).scale]
    exact Nat.le_antisymm ((best second _).mp (progress race).best)
      ((best race _).mp (progress second).best)

end MVCC.LowestExtent
