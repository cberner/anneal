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
import RedbKernel
import TraceRun

namespace Hit
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open Direct.Example (backend)
open Descent.Client

noncomputable def removed := Guard.reply (subtree page) saved
noncomputable def single := success (.fields [subtree page, absent, saved])
noncomputable def values := [removed, removed, single]

-- The innermost return carries the value guard directly. The leaf
-- wraps it in Some before returning through the recursive worker.
noncomputable def returns : Row :=
  [(143, some removed), (180, some removed), (197, some single)]

noncomputable def observed : Sample := ⟨returns, some removed, [[], [], [], []]⟩

theorem read : inspect task method init (adapter held) = some observed := by
  redb_kernel_refl

end Hit
