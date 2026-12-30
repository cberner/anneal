-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergePlanClient
import ReservationProof

namespace MVCC.MergePlan
open Buddy BitmapOps BitmapPool Pages

variable {r : Region} {a : Grid} {p : M1.Page} {v : Result}

theorem path {d} (budget : d + p.order = r.top) : Path r a p (run r d a p) := by
  induction d generalizing a p with
  | zero =>
    rw [Nat.zero_add] at budget
    exact .top budget
  | succ d ih =>
    rw [Nat.succ_add, ← Nat.add_succ] at budget
    have below : p.order < r.top := budget ▸ Nat.le_add_left (p.order + 1) d
    rw [run]
    split
    · exact .outside below (by assumption)
    · rename_i inside
      split
      · exact .busy below (Nat.lt_of_not_ge inside) (by assumption)
      · rename_i miss
        exact .join below (Nat.lt_of_not_ge inside) (Bool.eq_false_iff.mpr miss)
          (ih (p := parent p) budget)

theorem down (below : p.order < r.top) :
    r.top - p.order = (r.top - (parent p).order) + 1 := by
  change r.top - p.order = r.top - (p.order + 1) + 1
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt below)]

theorem determined (walk : Path r a p v) : v = free r a p := by
  induction walk with
  | top limit => rw [free, limit, Nat.sub_self, run]
  | outside below short => rw [free, down below, run, ite_eq_left short]
  | busy below inside hit =>
    rw [free, down below, run, ite_eq_right (Nat.not_le_of_lt inside), hit, ite_eq_left rfl]
  | join below inside hit _ ih =>
    rw [free, down below, run, ite_eq_right (Nat.not_le_of_lt inside), hit, ite_eq_right]
    · exact congrArg (fun u : Result => u.push _) ih
    · decide

theorem part {q} (sep : M1.separate (parent p) q) : M1.separate p q := by
  have halves := Buddy.halve.mp sep
  cases Buddy.pair p with
  | inl eq => exact eq.1.symm ▸ halves.1
  | inr eq => exact eq.1.symm ▸ halves.2

theorem returned (walk : Path r a p v) : Returned r a p v := by
  induction walk with
  | top eq =>
    exact ⟨.top eq, .clear, BitmapOps.same _ _ _, rfl, Nat.le_of_eq eq, rfl, fun _ h => h⟩
  | outside below short =>
    exact ⟨.outside below short, .clear, BitmapOps.same _ _ _, rfl, Nat.le_of_lt below,
      rfl, fun _ h => h⟩
  | busy below inside hit =>
    exact ⟨.busy below inside hit, .clear, BitmapOps.same _ _ _, rfl, Nat.le_of_lt below,
      rfl, fun _ h => h⟩
  | @join a p v below inside miss up ih =>
    refine ⟨.join below inside miss up, .merge miss ih.give, ih.available, ih.same,
      ih.max, ?_, fun q sep => part (ih.covers q sep)⟩
    change v.block.order + 1 = p.order + v.visits.length.succ
    rw [ih.steps]
    exact Nat.succ_add _ _

theorem compute (fits : Fits r p) : Returned r a p (free r a p) :=
  returned (path (Nat.sub_add_cancel fits.2.2.2.2.2.1))

theorem law : Law := by
  refine ⟨fun _ _ _ => compute, fun _ _ _ _ => determined, ?_⟩
  intro arena r a n xs fits contents
  have out := compute (a := a) fits
  exact ⟨⟨out.give.walk .nil, contents⟩, (contents.1 _).mp out.available⟩

end MVCC.MergePlan
