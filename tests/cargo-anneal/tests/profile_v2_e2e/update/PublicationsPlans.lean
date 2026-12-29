-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicationsSpec

namespace Update.Machine.Publications
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog Caller

variable {σ τ : Type}


theorem idle : Complete Plan.idle.q := rfl

theorem spawn (c : Config) (p : Page) (buf k v : Bytes) :
    Complete (Plan.spawn c p buf k v).q := rfl

theorem missed (c : Config) (k : Bytes) (t : Driver.Search) :
    Complete (Plan.missed c k t).q := rfl

theorem removed (fixed : Bool) (c : Config) (k : Bytes) (n : Nat)
    (j : RemovePath.Job) (w : Direct.Cuts.Path) (g : Rebuild.Grant)
    (i : Nat) (v : Bytes) :
    Complete (Plan.removed fixed c k n j w g i v).q := by
  change _ ++ _ = _ ++ (_ ++ [])
  rw [List.append_nil]
  rfl

theorem insert (n : Nat) (w : Direct.Reads.Path) (g : Rebuild.Grant) :
    Complete (Plan.insert n w g).q := by
  have same : (Call.response w (Call.slotValue w)).sibling = w.up.r.sibling := by
    cases Call.slotValue w <;> rfl
  dsimp only [Complete, Schedule.requests, Plan.insert, Direct.topCalls,
    Direct.Reads.Up.install]
  rw [same]
  cases w.up.r.sibling with
  | none => rfl
  | some x =>
    obtain ⟨k, y⟩ := x
    rfl

end Update.Machine.Publications
