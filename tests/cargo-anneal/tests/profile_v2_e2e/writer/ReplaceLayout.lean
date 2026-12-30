-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplacePage
import FirstInsertLayout

namespace Replace
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete
open FirstInsert (memory)
open Hit (c key)

noncomputable def position (s : State) :=
  match findAllocation 14 s.mem.allocations with
  | some a =>
    match a.bytes[(43 : Nat)]? with
    | some (.init b none) => if b == 0 then 0 else (saved (memory s)).toNat
    | _ => 0
  | none => 0

noncomputable def test : EditCheck.Case State :=
  ⟨engine, 7, true, c, input, resume,
    { FirstInsert.grantPages with pinned := Hit.pinned },
    some (position, fun m => (saved m).toNat), [], .installed⟩

end Replace
