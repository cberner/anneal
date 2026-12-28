-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OffsetSpec
import FieldBounds

namespace Point.Offset
open Spec Fields Dispatch

abbrev Fits (n : Nat) := ¬ 2 ^ 64 ≤ n

theorem below {x y : Nat} (h : x ≤ y) (fits : Fits y) : Fits x :=
  fun big => fits (Nat.le_trans big h)

theorem multiply {n i : Nat} (small : n < 65536) (hi : i ≤ n) :
    Fits (4 * i) :=
  Nat.not_le_of_gt (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (Nat.le_trans hi (Nat.le_of_lt small))) (by decide))

theorem increment {n i : Nat} (small : n < 65536) (hi : i < n) :
    Fits (i + 1) :=
  Nat.not_le_of_gt (Nat.lt_of_le_of_lt hi (Nat.lt_trans small (by decide)))

theorem startFits {page w table start xs} (c : Column page w table start xs)
    (len : page.length < 2 ^ 64) : Fits start :=
  below (Nat.le_trans (Nat.le_add_right _ _) c.dataBound) (Nat.not_le_of_gt len)

theorem fixed {page w table start xs i}
    (c : Column page (some w) table start xs)
    (len : page.length < 2 ^ 64) (hi : i < xs.length) :
    Fits (w * (i + 1)) ∧ Fits (start + w * (i + 1)) := by
  have bound : Fits (start + w * (i + 1)) :=
    below (c.field i hi).bound (Nat.not_le_of_gt len)
  exact ⟨below (Nat.le_add_left _ _) bound, bound⟩

-- A u32 table read must first reach Some(slice), then Ok(array).
-- Check that the usize cast of the decoded array preserves all bits.
structure Slot (page : Bytes) (pos : Nat) : Prop where
  start : Fits pos
  stop : Fits (pos + 4)
  valid : pos ≤ pos + 4 ∧ pos + 4 ≤ page.length
  four : ((page.drop pos).take (pos + 4 - pos)).length = 4
  value : Nat.mod (readNat 4 ((page.drop pos).take (pos + 4 - pos))) (2 ^ 64)
    = readNat 4 (page.drop pos)

theorem slot {page table start xs i}
    (c : Column page none table start xs)
    (len : page.length < 2 ^ 64) (hi : i < xs.length) :
    Slot page (table + 4 * i) := by
  let pos := table + 4 * i
  have h := c.offset rfl i hi
  have le := Nat.le_add_right pos 4
  have fits : Fits (pos + 4) := below h.bound (Nat.not_le_of_gt len)
  have four : pos + 4 - pos = 4 := Nat.add_sub_cancel_left _ _
  refine ⟨below le fits, fits, ⟨le, h.bound⟩, ?_, ?_⟩
  · rw [four]
    exact slice_length h.bound
  · rw [four, h.read_slice, h.read]
    exact Nat.mod_eq_of_lt (Nat.lt_trans h.fits (by decide))

theorem widths : Widths := by
  intro fixed c types b
  rw [types.1, types.2]
  cases fixed
  · exact ⟨.done rfl rfl, .done rfl rfl⟩
  · exact ⟨.jump rfl (.done rfl rfl), .jump rfl (.done rfl rfl)⟩

end Point.Offset
