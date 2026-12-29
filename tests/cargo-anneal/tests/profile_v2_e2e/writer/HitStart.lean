-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitLayout
import EditProof

namespace Hit
open WriterPage (page readPage fromTable)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine

noncomputable def body := Direct.Calls.deleteWord

-- The projected writer must install the new length on the
-- same page. The installed view decodes the header call.
noncomputable def task : EditCheck.Worker State :=
  ⟨test, 86, body, schedule, 3600, some (.keep page 2)⟩

noncomputable def check := task.check method init

def history {τ : Type} (store : τ) : Payment.History τ := ⟨fun _ => store, []⟩

-- This deletion owes a delayed erase. There is no publication until
-- the value guard drops. HitClient also checks the live page bytes.
noncomputable def adapter {τ : Type} (store : τ) := task.adapter (history store)

theorem ready {τ : Type} (db : Direct.Backend τ) (store : τ)
    (checked : check = true) :
    ∃ x, Memory.Start engine 11 method body init db store schedule
      (adapter store) resolve input x ∧
    Caller.Aligned engine 11 method body init db store schedule
      (adapter store) resolve resume input :=
  (EmptyEdit.checker.2 _ _ task method init db (history store)
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ eq => by cases eq), rfl⟩ checked).1

end Hit
