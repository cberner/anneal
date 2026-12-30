-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FreeTailClient
import FreeOrderProof
import RegionLimitsProof

namespace MVCC.FreeTail
open Pages BitmapOps MergePlan RollbackOps FileSpace

variable {a : Grid} {l : Region} {r n fuel : Nat} {xs ps qs : Pool} {p : M1.Page}

-- Cutting exactly at a free block boundary cannot bisect another
-- free block. Preserve that invariant when moving the upper bound.
def Boundary (xs : Pool) (r n : Nat) :=
  ∀ p : M1.Page, p ∈ xs → p.region = r → p.start < n → p.stop ≤ n

theorem moved (ok : FreeOrder.Valid a l r xs) (mem : p ∈ xs) (same : p.region = r) :
    Boundary xs r p.start := by
  intro q listed atR below
  rcases FreeOrder.apart ok.separate listed mem with eq | other
  · rw [eq] at below
    exact False.elim (Nat.lt_irrefl _ below)
  exact (other.resolve_left fun bad => bad (atR.trans same.symm)).resolve_right
    (Nat.not_le_of_lt (Nat.lt_trans below (positive p)))

theorem span (p : M1.Page) : p.stop = p.start + 2 ^ p.order := by
  rw [M1.Page.stop, M1.Page.start, Nat.add_mul, Nat.one_mul]

theorem scan (ok : FreeOrder.Valid a l r xs) (edge : Boundary xs r n) (room : n ≤ fuel) :
    Scan a l r n (collect a l r fuel n) := by
  induction fuel generalizing n with
  | zero =>
    have := Nat.eq_zero_of_le_zero room
    subst n
    exact .empty
  | succ f ih =>
    cases n with
    | zero => exact .empty
    | succ i =>
      rw [collect]
      cases eq : FreeOrder.find a l r i with
      | none => exact .stop eq
      | some p =>
        obtain ⟨mem, region, lo, hi⟩ := ((FreeOrder.law a l r xs ok i).2 p).mp eq
        have stop := Nat.le_antisymm (edge p mem region (Nat.lt_succ_of_le lo)) hi
        have size : i + 1 - 2 ^ p.order = p.start := by
          rw [← stop, span, Nat.add_sub_cancel]
        exact .next eq stop (size.symm ▸ ih (moved ok mem region)
          (Nat.le_trans lo (Nat.le_of_succ_le_succ room)))

theorem exactCount (ok : FreeOrder.Valid a l r xs) (run : Scan a l r n ps) :
    Exact xs r n (count ps) := by
  induction run with
  | empty => exact ⟨0, rfl, .inl rfl, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | @stop i miss =>
    have blocked := (FreeOrder.law _ _ _ _ ok i).1.mp miss
    exact ⟨i + 1, rfl, .inr blocked, fun _ ge lt => False.elim (Nat.not_le_of_lt lt ge)⟩
  | @next i p ps hit aligned _ ih =>
    obtain ⟨mem, atR, _, _⟩ := ((FreeOrder.law _ _ _ _ ok i).2 p).mp hit
    obtain ⟨start, eq, first, spanOf⟩ := ih
    refine ⟨start, ?_, first, ?_⟩
    · rw [← aligned, span, eq, count, Nat.add_assoc, Nat.add_comm (count ps)]
    · intro j lo hi
      rcases Nat.lt_or_ge j p.start with small | ge
      · exact spanOf _ lo small
      · exact ⟨p, mem, atR, ge, aligned.symm ▸ hi⟩

theorem unique (x : Scan a l r n ps) (y : Scan a l r n qs) : ps = qs := by
  induction x generalizing qs with
  | empty => cases y; rfl
  | stop miss =>
    cases y with
    | stop => rfl
    | next hit => cases miss.symm.trans hit
  | next hit _ _ ih =>
    cases y with
    | stop miss => cases miss.symm.trans hit
    | next found _ tail =>
      cases Option.some.inj (found.symm.trans hit)
      rw [ih tail]

theorem law : Law := by
  intro a l r xs ok
  have edge : Boundary xs r l.pages := fun p mem same _ =>
    RegionLimits.covers (ok.inside p same ((ok.listed p).mpr mem))
  have run := scan ok edge (Nat.le_refl _)
  exact ⟨run, exactCount ok run, fun _ other => unique other run⟩

end MVCC.FreeTail
