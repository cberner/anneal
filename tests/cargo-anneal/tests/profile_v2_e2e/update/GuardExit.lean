-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardExitSpec
import Init.Data.List.TakeDrop

namespace Update.Guard
open Spec Dispatch TreeFlow PageLog

theorem dropCode : DropCode := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rfl

variable {fixed : Bool} {c : Config} {p : Page} {image v : Bytes} {i : Nat}

private theorem fromSlice {lo hi : Nat} (range : Fields.Slice image lo hi v) :
    extract lo (hi - lo) image = some v := by
  have fits : lo + (hi - lo) ≤ image.length := by
    rw [Nat.add_sub_of_le (range.size ▸ Nat.le_add_right lo v.length)]
    exact range.bound
  rw [extract, ite_eq_left fits, range.bytes]

theorem bytesOf (val : Returned fixed c p image i v) (kind : Kind) (s : Store)
    (held : kind = .pending → s p = some image) :
    value s (payload c p image i v kind) = some v := by
  cases kind with
  | copy =>
    change extract 0 v.length v = some v
    rw [extract, Nat.zero_add, ite_eq_left (Nat.le_refl _), List.drop_zero,
      List.take_of_length_le (Nat.le_refl _)]
  | retained | shared => exact fromSlice val.1
  | pending =>
    let lo := LeafEdit.valueAt c image i
    let hi := LeafEdit.valueAt c image (i + 1)
    change (s p).bind (extract lo (hi - lo)) = some v
    rw [held rfl]
    exact fromSlice val.1

theorem reads (val : Returned fixed c p image i v) (kind : Kind) :
    Reads fixed (payload c p image i v kind) v := by
  obtain ⟨_, _, x, _, y, _, z, _, w, decode⟩ := val
  cases kind with
  | copy => exact ⟨_, _, _, x.1, x.2, decode⟩
  | retained => exact ⟨_, _, _, y.1, y.2, decode⟩
  | shared => exact ⟨_, _, _, z.1, z.2, decode⟩
  | pending => exact ⟨_, _, _, w.1, w.2, decode⟩

theorem quiet (fixed : Bool) (c : Config) (p : Page) (image : Bytes)
    (i : Nat) (v : Bytes) (kind : Kind) (plain : kind ≠ .pending) :
    Quiet fixed (payload c p image i v kind) := by
  cases kind with
  | pending => exact False.elim (plain rfl)
  | copy | shared | retained =>
    cases fixed <;> exact .tick rfl .jump (.tick rfl .jump (.done rfl rfl))

theorem delayed (fixed : Bool) (c : Config) (p : Page) (image : Bytes)
    (i : Nat) (v : Bytes) :
    Point.Route (destructor fixed) Point.straight [payload c p image i v .pending]
      (erase fixed c p image i) unit := by
  cases fixed <;>
    exact .tick rfl .jump (.tick rfl .jump (.tick rfl .call
      (.tick rfl .call (.tick rfl .call (.tick rfl .call
        (.tick rfl .jump (.tick rfl .jump (.done rfl rfl))))))))

end Update.Guard
