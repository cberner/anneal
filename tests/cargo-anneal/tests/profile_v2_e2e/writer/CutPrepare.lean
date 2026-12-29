-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CutDecode
import RedbKernel
import Lean.Elab.SyntheticMVars

namespace CutState
open Lean Elab Term

def atCode (id pc : Nat) (s : Trusted.MirSemantics.State) :=
  match s.frames with
  | f :: _ => f.defId == id && f.blockIdx == pc && f.stmtIdx == 0
  | _ => false

-- The final unit of fuel checks the boundary. For long copy loops
-- cut after a fixed number of transitions, regardless of location.
def onBudget (remaining : Nat) (_ : Trusted.MirSemantics.State) :=
  remaining == 0

-- At least one transition must precede a block checkpoint, even
-- if the caller chooses a location that matches the current state.
def checkpoint (id pc budget remaining : Nat) (s : Trusted.MirSemantics.State) :=
  onBudget remaining s || (remaining + 1 < budget && atCode id pc s)

-- Compute only a hint. The next proof compares the original run
-- with the decoded state using kernel reduction, so the hint cannot
-- certify itself. No generated values enter the verified library.
elab "redb_checkpoint " arg:term : term => do
  let value ← elabTermEnsuringType arg (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let closed ← instantiateMVars value
  if closed.hasFVar || closed.hasMVar then throwError "expected closed checkpoint"
  match Kernel.whnf (← getEnv) {} closed with
  | .ok (.lit (.natVal n)) =>
    if n == 0 then throwError "checkpoint missing or unsupported"
    return mkRawNatLit n
  | .ok _ => throwError "checkpoint did not reduce to a natural number"
  | .error e => throwKernelException e

end CutState
