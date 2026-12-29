-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceLeaf
import BlocksRuleSpec

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client
open Update.Descent

-- The two helpers return identical data at different stack
-- depths after executing different blocks. Include block zero
-- and the block containing the return in both observations.
def outer : Blocks.Sample := ⟨143, [0, 1, 2, 5, 6, 8], some 8, some unchanged⟩

def inner : Blocks.Sample :=
  ⟨180, [0, 1, 2, 3, 4, 5, 6, 7, 19, 23, 20], some 20, some unchanged⟩

noncomputable def measure :
    Option (List Blocks.Sample × Option Data × List (List Request)) := do
  let (x, dst) ← locate task method init
  let (y, path) ← task.t.trail (task.t.e.depth x) task.fuel x
  let a := localView task method adapter
  some (Blocks.samples true engine a.abi path,
    a.abi.reg y dst, (Charges.groups true engine a path).reverse)

theorem measured : measure =
    some ([outer, inner], some unchanged, [[], [], []]) := by
  redb_kernel_refl

-- Use the issued rules and the actual nonempty replay.
example (law : Blocks.Law true c key schedule (.miss leaf)) :
    Blocks.Prepared (Blocks.rules true c key (.miss leaf))
      [unchanged, unchanged] [[], []] :=
  law.1 _ _ ⟨replayed.1, rfl⟩

end Miss
