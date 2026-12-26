-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary

/-!
Concrete executions of a selected Tree Borrows unit. Fuel exhaustion
is a nonterminal step and never counts as a successful result. Compare
all returned allocations, including padding and provenance.
-/

namespace RedbTb

open Trusted.MirAst Trusted.MirSemantics

def ptr (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

noncomputable def encode (t : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian t v with
  | .ok bs => bs
  | _ => []

private noncomputable def steps (prog : Program) : Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepTbWith prog Captured.tbProgramMeta 0 s with
    | .step s1 => steps prog n s1
    | other => other

noncomputable def run (id : DefId) (query : Query) (fuel : Nat) : StepResult StateTb TerminalOut :=
  let prog := { Captured.program with entryDefId := id }
  match initStateTbWith prog Captured.tbProgramMeta query with
  | .error k => .fault k
  | .ok s => steps prog fuel s

private def sameBytes : List AllocByte → List AllocByte → Bool
  | [], [] => true
  | .uninit :: xs, .uninit :: ys => sameBytes xs ys
  | .init a p :: xs, .init b q :: ys => a == b && p == q && sameBytes xs ys
  | _, _ => false

noncomputable def same (a b : Allocation) : Bool :=
  a.allocId == b.allocId && a.alignLog2 == b.alignLog2 &&
    Mutability.beq a.mutability b.mutability && a.live == b.live && sameBytes a.bytes b.bytes

noncomputable def sameAllocations : List Allocation → List Allocation → Bool
  | [], [] => true
  | a :: xs, b :: ys => same a b && sameAllocations xs ys
  | _, _ => false

theorem admitted : Captured.program.bodies.all (MirBodyAdmittedTb Captured.program) = true :=
  by decide +kernel

end RedbTb
