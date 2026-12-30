-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionScan
import BitmapProof

namespace MVCC.RegionScan
open BitmapOps

theorem marked (bits : Plane) (z x : Nat) :
    atBit (mark bits z) x = false ↔ x ≠ z ∧ atBit bits x = false := by
  by_cases eq : x = z
  · subst x
    have set : atBit (mark bits z) z = true :=
      BitmapOps.same (fun _ _ => bits) ⟨0, z, 0⟩ true
    rw [set]
    exact ⟨(fun h => by cases h), fun h => (h.1 rfl).elim⟩
  have different : atBit (mark bits z) x = atBit bits x :=
    BitmapOps.different (fun _ _ => bits) ⟨0, z, 0⟩ ⟨0, x, 0⟩ true
      (fun h => eq (congrArg M1.Page.index h))
  rw [different]
  exact ⟨fun h => ⟨eq, h⟩, fun h => h.2⟩

theorem busy {b : Bool} (ne : b ≠ false) : b = true := by
  cases b with
  | false => exact False.elim (ne rfl)
  | true => rfl

end MVCC.RegionScan
