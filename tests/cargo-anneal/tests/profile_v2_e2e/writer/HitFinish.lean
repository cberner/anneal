-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitBlocks
import SlotClient
import FinishClient

namespace Hit.Deferred
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open Direct.Example (backend Cache)
open Descent.Client Update.Descent

theorem prepared : task.Prepared method backend (history held) :=
  ⟨rfl, rfl, rfl, rfl, (fun _ _ _ eq => by cases eq), rfl⟩

noncomputable def reader := Caller.ReturnSlot.plain engine.program

def Recorded := Versioned.Slot.measure task method init (history held) =
  some ([outer, middle, inner], some removed,
    [(0, 0), (0, 0), (0, 0), (0, 0)], 0, 0, true)

def Checked := Versioned.Slot.check task method init reader = true

theorem aligned (seen : Recorded) (slot : Checked) :
    (history held).Valid backend ∧
    Versioned.Aligned key descent task.t.e task.t.id method task.b init
      backend (history held) task.t.visible held task.q
      (task.adapter (history held)) task.t.pages task.t.f task.t.q (some reader) :=
  Versioned.Slot.measured (w := task) (reader := reader) (init := init)
    (k := key) (d := descent) prepared slot seen rfl intervals

noncomputable def source : Finisher.Supply := ⟨job, Hit.root, before⟩
noncomputable def args := [helper c, subtree page, Data.word 2]
def sample : Finisher.Sample :=
  ⟨0, 0, [Direct.Publish.set page 999 2], [setRoot page 999 2],
    [0, 6, 7, 62, 67], some 67, before, installed⟩

def Measured := Finisher.read task method init (history held) args = some sample

-- The finisher reuses the page with the deferred checksum and a
-- count of two. The constructor is called at block six.
theorem valid : sample.Valid source task.t.fixed task.t.c backend (history held) args := by
  refine ⟨_, rfl, rfl, rfl, rfl,
    ⟨[], rfl, Nat.le_refl _, Nat.le_refl _, rfl⟩, rfl, ?_⟩
  exact .jump (.call (.jump (.jump (.done rfl rfl))))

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
    (history held).Valid backend ∧
    Versioned.Aligned key descent task.t.e task.t.id method task.b init
      backend (history held) task.t.visible held task.q
      (task.adapter (history held)) task.t.pages task.t.f task.t.q (some reader) (some source) :=
  Finisher.checked (w := task) (m := method) (init := init)
    (reader := some reader) (db := backend) (h := history held) (k := key)
    (d := descent) (src := source) (xs := args) (r := sample)
    prepared (aligned time slot) only call valid

end Hit.Deferred
