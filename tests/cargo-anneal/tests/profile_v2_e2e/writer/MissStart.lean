-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitStart
import HitTree

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)

-- Seek just beyond the last key in the same leaf as the hit case.
-- Neither a writable lease nor a new root is needed.
def key := little 8 3
noncomputable def input := Hit.query 3
noncomputable def method := Call.cut true c before key
noncomputable def init := Driver.initial c key true before
noncomputable def schedule : Schedule :=
  ⟨[Driver.loaded c page image,
    Driver.descend c page image key true false (subtree page)], [], [], none, [], []⟩
noncomputable def test := Hit.reading input
noncomputable def task : EditCheck.Worker State :=
  ⟨test, 86, body, schedule, 3600, none⟩

noncomputable def check := task.check method init
noncomputable def adapter := task.adapter (Hit.history held)

theorem ready (checked : check = true) :
    ∃ x, Memory.Start engine 11 method body init backend held schedule
      adapter resolve input x ∧
    Caller.Aligned engine 11 method body init backend held schedule
      adapter resolve resume input :=
  (EmptyEdit.checker.2 _ _ task method init backend (Hit.history held)
    ⟨rfl, rfl, rfl, rfl,
      (fun _ _ _ eq => by cases eq), rfl⟩ checked).1

end Miss
