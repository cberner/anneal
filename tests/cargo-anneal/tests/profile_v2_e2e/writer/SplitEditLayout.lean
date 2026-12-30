-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditValues

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open FirstInsert (memory)
open Hit (c)

-- Retirement commits both complete leaves and removes their
-- predecessor. Check all branch bytes before advancing again.
noncomputable def saved (m : CallerMemory) :=
  match phase m with
  | 3 => 3
  | 4 => if ready m 4 then 4 else 3
  | _ => 0

-- Read the surviving pages again from the public caller's memory.
-- An earlier publication cannot justify later changes to their bytes.
noncomputable def savedOnReturn (m : CallerMemory) :=
  if ready m 2 && ready m 3 && ready m 4 then saved m else 0

noncomputable def test : EditCheck.Case State :=
  ⟨engine, 7, true, c, input, resume, splitPages,
    some (saved ∘ memory, savedOnReturn), [], .installed⟩

def budget := 16000

noncomputable def task : EditCheck.Worker State :=
  ⟨test, 84, Direct.Calls.insertWord, plan.q, budget, plan.edit⟩

noncomputable def method := Call.put true c Hit.before key value
noncomputable def init := Grow.initial c (.bytes key) (.bytes value) Hit.before
noncomputable def check := task.check method init

-- At public block 16 both grants resolve. The final drop must use
-- the right leaf even though the branch is also a valid PageMut.
private def storage (bs : Bytes) :=
  bs.map fun b => AllocByte.init (UInt8.ofNat b.toNat) none

private def published : CallerMemory :=
  ⟨[⟨16, 3, .mut, storage (leafBytes 2 10), true⟩,
    ⟨17, 3, .mut, storage branchBytes, true⟩]⟩

private noncomputable def dropAt (i : UInt8) := do
  let r ← Memory.receiver WriteSeq.program 7 input
  let ty ← WriteSeq.body_17.locals[1]?
  r.cleanup WriteSeq.program 7 published c splitPages true true input
    plan.q.requests 16 [(ty, lease i)]

example : ready published 3 && ready published 4 := by redb_kernel_refl
example : dropAt 3 = some [.token 0] := by redb_kernel_refl
example : dropAt 4 = none := by redb_kernel_refl

end SplitEdit
