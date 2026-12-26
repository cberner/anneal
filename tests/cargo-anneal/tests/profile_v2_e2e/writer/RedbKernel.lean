-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.AppBuilder

namespace RedbWriters

open Lean Meta Elab Tactic

/--
Strictly for this test. Check a closed `∀ ..., lhs = rhs` by presenting
`fun ... => Eq.refl rhs` directly to the kernel. No reflection or native
execution. As with `decide +kernel`, `mkAuxLemma` avoids running the
reduction twice, first during elaboration and then again in the kernel.
In contrast to a Boolean comparison this can leave the input bytes as
variables. A different value for even one output byte rejects the proof.
-/
elab "redb_kernel_refl" : tactic => do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  if t.hasFVar || t.hasMVar then throwError "Expected a closed proposition"
  let pf ← forallTelescope t fun xs e => do
    let some (_, _, rhs) := e.eq? | throwError "Expected an equality"
    mkLambdaFVars xs (← mkEqRefl rhs)
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] t pf
  goal.assign (mkConst name)
  replaceMainGoal []

end RedbWriters
