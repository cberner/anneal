-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProbeSpec
import ProfileTransfer
import Map

namespace Point
open Spec Fields Trusted.MirSemantics

theorem code : Code :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Dispatch.agree rfl⟩

theorem Window.lt {page ks offset lo hi m k}
    (w : Window page offset ks lo hi m k) : lo < hi :=
  Nat.lt_of_le_of_lt w.low w.high

theorem Window.increment {page ks offset lo hi m k}
    (w : Window page offset ks lo hi m k) (small : ks.length < 65536) :
    ¬ 2 ^ 64 ≤ m + 1 :=
  Nat.not_le_of_gt (Nat.lt_of_le_of_lt
    (Nat.le_trans w.high w.count) (Nat.lt_trans small (by decide)))

-- The closed interval contains the answer at every loop entry, including
-- after taking the greater arm, which can advance to the one-past index.
theorem Checked.inside {page offset ks cmp q lo hi probes i hit}
    (ok : Checked page offset ks cmp q lo hi probes i hit) :
    lo ≤ i ∧ i ≤ hi := by
  induction ok with
  | miss => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | hit w => exact ⟨w.low, Nat.le_of_lt w.high⟩
  | left w _ _ ih => exact ⟨ih.1, Nat.le_trans ih.2 (Nat.le_of_lt w.high)⟩
  | right w _ _ ih =>
    exact ⟨Nat.le_trans w.low (Nat.le_trans (Nat.le_succ _) ih.1), ih.2⟩

-- Replay a successful model search, exposing every key access and its
-- location in the stored image. The empty interval does no final read.
theorem probes {page width table start ks} (col : Column page width table start ks)
    {cmp : Compare} {q : Bytes} {fuel lo hi i : Nat} {hit : Bool}
    (bounds : lo ≤ hi) (limit : hi ≤ ks.length)
    (result : search cmp q ks fuel lo hi = some (i, hit)) :
    ∃ path, Checked page (boundary page width table start) ks cmp q
      lo hi path i hit := by
  induction fuel generalizing lo hi with
  | zero => cases result
  | succ fuel ih =>
    rw [search] at result
    cases Nat.eq_or_lt_of_le bounds with
    | inl same =>
      subst hi
      rw [ite_eq_right (Nat.lt_irrefl _)] at result
      cases result
      exact ⟨[], .miss limit⟩
    | inr lt =>
      let m := Nat.div (lo + hi) 2
      let ⟨low, high⟩ := MapProof.midpoint lt
      have valid : m < ks.length := Nat.lt_of_lt_of_le high limit
      have key : ks[m]? = some ks[m] := List.getElem?_eq_some_iff.mpr ⟨valid, rfl⟩
      have w : Window page (boundary page width table start) ks lo hi m ks[m] :=
        ⟨low, high, limit, rfl, key, col.field m valid⟩
      rw [ite_eq_left lt] at result
      dsimp only at result
      rw [key] at result
      dsimp only at result
      cases eq : cmp q ks[m] with
      | less =>
        rw [eq] at result
        let ⟨rest, next⟩ := ih low (Nat.le_trans (Nat.le_of_lt high) limit) result
        exact ⟨_, .left w eq next⟩
      | equal =>
        rw [eq] at result
        cases result
        exact ⟨_, .hit w eq⟩
      | greater =>
        rw [eq] at result
        let ⟨rest, next⟩ := ih high limit result
        exact ⟨_, .right w eq next⟩

end Point
