-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RedbKernel
import Init.NotationExtra
import MutatorTypes
import Trusted.Framework.Instances

namespace AdapterRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩
def bytes (ns : List UInt8) := ns.map fun n => AllocByte.init n none
noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | _ => []

private noncomputable def run (p : Program) : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 p s with
    | .step t => run p n t
    | other => other

private noncomputable def runTb (p : Program) : Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepTbWith p progMeta 0 s with
    | .step t => runTb p n t
    | other => other

private def result {σ : Type} : StepResult σ TerminalOut → Option TerminalOut
  | .done out => some out
  | _ => none

noncomputable def invoke (id : Nat) (q : Query) (fuel : Nat := 100) :=
  let p := { Captured.program with entryDefId := id }
  if Nat.beq p.mirProfileVersion 2 then
    match initStateV2 p q with
    | .ok s => result (run p fuel s)
    | .error _ => none
  else
    match initStateTbWith p progMeta q with
    | .ok s => result (runTb p fuel s)
    | .error _ => none

end AdapterRun
