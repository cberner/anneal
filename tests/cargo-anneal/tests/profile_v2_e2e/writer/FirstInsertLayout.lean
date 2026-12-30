-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertValues

namespace FirstInsert
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete
open EmptyEdit (ptr)

variable (fixed : Bool)

noncomputable def load := Memory.Insertion.deref

-- The reserve starts at zero and the final value byte is nonzero
-- for both inputs. Skip the whole-page comparison while this byte
-- still rules out publication. A positive answer always requires the
-- full image, including headers, padding and any column offsets.
noncomputable def positionIn (cm : CallerMemory) :=
  match findAllocation 14 cm.allocations with
  | some a =>
    match a.bytes[required fixed - 1]? with
    | some (.init b none) => if b == 0 then 0 else (saved fixed cm).toNat
    | _ => 0
  | none => 0

noncomputable def position (s : State) := positionIn fixed (memory s)

theorem positionChecked {s} (posted : position fixed s = 1) :
    Memory.buffer (memory s) (ptr 14) 64 = some (image fixed) := by
  unfold position positionIn at posted
  split at posted
  · split at posted
    · split at posted
      · cases posted
      · cases eq : saved fixed (memory s) with
        | true => exact of_decide_eq_true eq
        | false => rw [eq] at posted; cases posted
    · cases posted
  · cases posted

noncomputable def test : EditCheck.Case State :=
  ⟨engine fixed, insertId fixed, fixed, c fixed, input fixed, resume fixed,
    FirstInsert.grantPages,
    some (position fixed, fun m => (saved fixed m).toNat), [], .installed⟩

end FirstInsert
