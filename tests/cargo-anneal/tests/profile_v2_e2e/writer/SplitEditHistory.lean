-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditFeed
import SplitEditPage
import PlanDeleteSpec

namespace SplitEdit
open Spec TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c)
open WriterPage (page)

def prior : Cache := ⟨store, fun p => Direct.mark (dir p), true⟩

def publish (previous : Cache) (p : Page) (out : Option Bytes) : Cache :=
  ⟨put previous.read p out, put previous.live p (Direct.mark out), true⟩

-- The service records public page numbers and the actual bytes.
-- No model operation determines the values of these snapshots.
def first := publish prior (target 2) (some (leafBytes 0 8))
def second := publish first (target 3) (some (leafBytes 2 10))
def gone := publish second page none
def after := publish gone (target 4) (some branchBytes)

def version : Nat → Cache
  | 0 => prior
  | 1 => first
  | 2 => second
  | 3 => gone
  | _ => after

def history : Payment.History Cache :=
  ⟨version, [(target 2, some (leafBytes 0 8)), (target 3, some (leafBytes 2 10)),
    (page, none), (target 4, some branchBytes)]⟩

theorem valid : history.Valid backend := by
  rintro (_ | _ | _ | _ | _) p out h <;> cases h <;> exact ⟨rfl, rfl⟩

noncomputable def plan := Plan.insert 3 path (grant 2)
theorem issued : history.accepts backend c plan.q = true := by rfl

end SplitEdit
