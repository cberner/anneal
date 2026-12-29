-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceMiss
import FrameDelete
import EntryPath

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client

open TreeFlow.Driver

def leaf := Search.stop page image Hit.rows 3 page false

theorem replayed : Descent.Subcall.Runs true c key [unchanged, unchanged] []
    (.miss leaf) := by
  have down : Direct.Path.Walk false c key true false leaf :=
    ⟨Direct.Path.forward false true rfl, Direct.Path.lookup false _ false⟩
  exact ⟨⟨rfl, executed (Frame.run down.2), executed (Frame.run down.1)⟩, rfl⟩

theorem witnessed : Descent.Client.Audit key (.miss leaf)
    engine 11 method body init schedule adapter resolve resume input := by
  apply audited (w := task) rfl rfl rfl read
  obtain ⟨path, _⟩ := replayed
  exact ⟨[unchanged, unchanged], [[], []], ⟨rfl, rfl⟩, rfl, rfl, path, rfl⟩

end Miss
