-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MissStart
import RedbKernel
import TraceRun

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client

def unchanged := Driver.answer (subtree page) false

-- Both erase_leaf and its caller return the original page.
def returns : Row := [(143, some unchanged), (180, some unchanged)]

noncomputable def observed : Sample := ⟨returns, some unchanged, [[], [], []]⟩

theorem read : inspect task method init adapter = some observed := by
  redb_kernel_refl

end Miss
