-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksRead

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client
open Update.Descent

-- Demand the two local block contracts on the measured samples.
-- The event here is present in the real miss schedule.
def Agrees (xs : List Blocks.Sample) :=
  Blocks.Inspect (Blocks.rules true c key (.miss leaf)) xs [[], []]

theorem byBlocks (law : Blocks.Law true c key schedule (.miss leaf))
    (ok : Agrees [outer, inner]) :
    Audit key (.miss leaf) engine 11 method body init schedule adapter
      resolve resume input := by
  have seen := measured
  unfold measure at seen
  cases found : locate task method init with
  | none => rw [found] at seen; cases seen
  | some p =>
    obtain ⟨x, dst⟩ := p
    refine auditedAt (w := task) rfl rfl rfl found ?_
    simp only [found, Option.bind_eq_bind, Option.bind_some] at seen
    cases ran : task.t.trail (task.t.e.depth x) task.fuel x with
    | none => rw [ran] at seen; cases seen
    | some result =>
      obtain ⟨y, path⟩ := result
      rw [ran] at seen
      have eq := Option.some.inj seen
      obtain ⟨timing, replies⟩ := Prod.mk.inj eq
      obtain ⟨delivered, paid⟩ := Prod.mk.inj replies
      refine ⟨_, _, rfl, law.2 _ _ _ _ _ _ _
        Site.descendDelete (Driver.Args c page image key true) unchanged
        (.tail _ (.head _)) rfl ?_⟩
      change Blocks.Checked true c key engine (localView task method adapter)
        _ path dst y
      unfold Blocks.Checked
      rw [timing, delivered, paid]
      exact ⟨rfl, rfl, _, rfl, ok⟩

end Miss
