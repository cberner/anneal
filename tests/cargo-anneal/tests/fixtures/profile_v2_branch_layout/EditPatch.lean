-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditReplace
import EditTrace

namespace EditRoute
open Spec LeafEdit

theorem shared : Shared := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem replace : EditRoute.ReplaceLaw := by
  intro c s p page l r k prev v h hp small ok room
  have hi : l.length < count page := by
    rw [(positions h hp).1, List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have n : count page < 2 ^ 64 := by
    rw [(positions h hp).1]
    exact Nat.lt_trans h.2.1 (by decide)
  let ⟨lo, stop, cap, _⟩ := replace_bounds h hp hi room
  have w := Nat.sub_le (valueAt c page (l.length + 1))
    (valueAt c page l.length)
  exact replacing false ok hi n lo stop cap small
    ((replace_guard cap (Nat.le_trans w stop)).mp room).1

theorem patch : EditRoute.PatchLaw := by
  refine ⟨shared, ?_⟩
  intro c s p page l r k prev v xs h hp small hk hv eq out
  let ⟨done, edited⟩ := patch_law c s p page l r k prev v h hp eq
  let ⟨num, _, _, cut⟩ := positions h hp
  have hi : l.length < xs.length := by
    unfold xs
    rw [List.length_append, List.length_cons]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have last : l.length < count page := by rw [num]; exact hi
  have n : count page < 2 ^ 64 := by
    rw [num]
    exact Nat.lt_trans h.2.1 (by decide)
  let ⟨_, _, lo, stop, cap⟩ := cuts_le h hp (Nat.le_succ _) last
  have size : old c page l.length = v.length := by
    unfold old
    rw [(cut _ hi).2, (cut _ (Nat.le_of_lt hi)).2, (value_stop c l r k prev).1,
      Nat.add_sub_cancel_left, eq]
  have room : total c page + v.length ≤ page.length + old c page l.length := by
    rw [size]
    exact Nat.add_le_add_right cap _
  have tag : page[0]? = some 1 := by
    let ⟨_, _, _, _, _, _, _, _, _, data, _⟩ := h
    rw [Option.some.inj (hp.symm.trans data)]
    rfl
  exact ⟨wrapper tag (replacing true (patch_width h eq) last n lo stop cap small room),
    EditTrace.replacement h hp small hk hv room done, edited⟩

end EditRoute
