-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastBlocks
import SlotClient
import VersionedClient

namespace Last
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (engine c body pick supply)
open FirstInsert (key value image)
open Descent.Client Update.Descent

noncomputable def reader := Caller.ReturnSlot.plain engine.program

def Recorded := Versioned.Slot.measure task method init history =
  some ([outer, middle, inner], some removed,
    [(1, 1), (1, 1), (1, 1), (0, 1)], 0, 1, true)

def Checked := Versioned.Slot.check task method init reader = true

theorem aligned (seen : Recorded) (slot : Checked) :
    history.Valid backend ∧
    Versioned.Aligned (key true) descent task.t.e task.t.id method task.b init
      backend history task.t.visible (history.state 0) task.q (task.adapter history)
      task.t.pages task.t.f task.t.q (some reader) :=
  Versioned.Slot.measured (w := task) (reader := reader) (init := init)
    (k := key true) (d := descent) prepared slot seen rfl intervals

end Last
