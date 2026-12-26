-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditViewsSpec
import HeaderLaws
import LeafEditProofs

namespace EditViews
open Spec Dispatch LeafEdit EditRoute Trusted.MirAst PageInput

theorem check : Law := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro c s p xs page h hp small hk hv n a k v
  have num : n = xs.length := (positions h hp).1
  have pos : 0 < n := by
    rw [num]
    cases xs with
    | nil => exact False.elim (h.1 rfl)
    | cons x xs => exact Nat.succ_pos _
  have nz := Nat.ne_of_gt pos
  have sub := Nat.not_lt_of_ge pos
  let ⟨_, bs, _, _, _, seen⟩ := Header.cached c s p xs page h hp small hk hv
  refine ⟨pos, ?_, ?_, ?_, bs, seen, ?_⟩
  · exact .call rfl (.check rfl sub (.call rfl (.jump rfl (.done rfl rfl))))
  · exact .no rfl nz (.check rfl sub (.call rfl (.jump rfl (.done rfl rfl))))
  · exact .no rfl nz (.check rfl sub (.call rfl (.jump rfl (.done rfl rfl))))
  · intro i hi
    rw [num] at hi
    have row := seen.row i hi
    dsimp only at row
    rw [← num] at row
    exact row

end EditViews
