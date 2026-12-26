-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseRouteSpec
import EraseBudget
import LeafEditProofs

namespace EraseRoute
open Spec Dispatch LeafErase

theorem accessors : Accessors := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro c s p xs page h hp
  have pos : 0 < xs.length := by
    cases xs with
    | nil => exact False.elim (h.1 rfl)
    | cons x xs => exact Nat.succ_pos _
  exact .call rfl (.check rfl (Nat.not_lt_of_ge pos)
    (.call rfl (.jump rfl (.done rfl rfl))))

theorem negated {n : Nat} (fit : n < 2 ^ 63) : representable (-Int.ofNat n) :=
  ⟨Int.neg_le_neg (Int.le_of_lt (Int.ofNat_lt.mpr fit)),
    Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
      (by decide)⟩

theorem notMin (n : Nat) : Int.ofNat n ≠ -(2 ^ 63) :=
  Int.ne_of_gt (Int.lt_of_lt_of_le (by decide : -(2 ^ 63 : Int) < 0)
    (Int.natCast_nonneg _))

theorem negative (a b : Nat) :
    -(Int.ofNat a) - Int.ofNat b = -Int.ofNat (a + b) := by
  change -Int.ofNat a + -Int.ofNat b = -(Int.ofNat a + Int.ofNat b)
  rw [Int.neg_add]

end EraseRoute
