-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishClient
import LastVersions

namespace Last
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (engine c body pick supply)
open FirstInsert (key value image)
open Descent.Client Update.Descent

open PlanDelete

noncomputable def source : Finisher.Supply := ⟨job, Hit.root, before⟩
noncomputable def args := [helper c, gone, Data.word 0]
def sample : Finisher.Sample := ⟨1, 1, [], [], [0, 5, 62, 67], some 67, before, absent⟩

def Measured := Finisher.read task method init history args = some sample

-- The empty arm writes None. This goes through the shared store
-- and return blocks even though it needs no header constructor.
theorem valid : sample.Valid source task.t.fixed task.t.c backend history args := by
  refine ⟨_, rfl, rfl, rfl, rfl,
    ⟨[], rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩, rfl, ?_⟩
  exact .jump (.jump (.jump (.done rfl rfl)))

private theorem only : ∀ arg n, Driver.finish task.t.c arg n ∈ task.q.events →
    args = [helper task.t.c, arg, .word n] := by
  intro arg n inside
  change Driver.finish c arg n ∈ schedule.events at inside
  simp only [schedule, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with eq | eq | eq
  · cases eq
  · cases eq
  · cases eq; rfl

theorem observed (call : Measured) (time : Recorded) (slot : Checked) :
    history.Valid backend ∧
    Versioned.Aligned (key true) descent task.t.e task.t.id method task.b init
      backend history task.t.visible (history.state 0) task.q (task.adapter history)
      task.t.pages task.t.f task.t.q (some reader) (some source) :=
  Finisher.checked (w := task) (m := method) (init := init)
    (reader := some reader) (db := backend) (h := history) (k := key true)
    (d := descent) (src := source) (xs := args) (r := sample)
    prepared (aligned time slot) only call valid

end Last
