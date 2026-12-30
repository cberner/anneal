-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditPage
import HitLayout

namespace MergeEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open FirstInsert (memory)
open SplitEdit (phase key)
open Hit (c)

-- A grant alone does not publish the merged leaf. Its last value
-- starts at byte 44. Until that first nonzero byte arrives we can
-- rule out a completed publication without comparing the whole leaf.
noncomputable def saved (m : CallerMemory) :=
  match phase m with
  | 2 =>
    match findAllocation 18 m.allocations with
    | some a =>
      match a.bytes[(44 : Nat)]? with
      | some (.init b none) => if b != 0 && built m then 2 else 1
      | _ => 1
    | none => 1
  | n => n

-- Read the surviving pages again from the public caller's memory.
-- An earlier publication cannot justify later changes to their bytes.
noncomputable def savedOnReturn (m : CallerMemory) :=
  if built m then saved m else 0

noncomputable def test : EditCheck.Case State :=
  ⟨engine, 11, true, c, input, resume, resolve,
    some (saved ∘ memory, savedOnReturn), [], .installed⟩

def budget := 24000
def before := present (header tree.root 999 4)
noncomputable def task : EditCheck.Worker State :=
  ⟨test, 86, Direct.Calls.deleteWord, plan.q, budget, plan.edit⟩
noncomputable def method := Call.cut true c before key
noncomputable def init := Driver.initial c key true before
noncomputable def check := task.check method init

end MergeEdit
