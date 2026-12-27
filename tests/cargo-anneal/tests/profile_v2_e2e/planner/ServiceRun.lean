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
import Trusted.Framework.Instances
import RedbKernel

namespace ServiceRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Captured

def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩

noncomputable def encode (t : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian t v with
  | .ok bs => bs
  | .error _ => []

-- Test one service outcome at the actual direct call. The sole
-- external body is get_page_size. Require its argument to identify
-- the expected allocator. Resume at the recorded successor with the
-- supplied size, leaving the caller's memory unchanged.
noncomputable def step (p : Program) (size : Nat) (s : State) :
    StepResult State TerminalOut :=
  match startStubCallV2 p s with
  | none => evalStepV2 p s
  | some (b, .step next) =>
    match next.frames with
    | f :: caller :: rest =>
      match extractImmediateArgs ((f.locals.drop 1).take b.argumentCount) with
      | some [.ptr ⟨some 7, 0, .isize⟩] =>
        evalReturnToCallerV2 p b ⟨[], .return_, false⟩
          { f with locals := [.immediate (some (usizeScalarVal size))] }
          caller rest next.mem s.callerMem
      | _ => .fault .unsupported
    | _ => .fault .unsupported
  | some _ => .fault .unsupported

noncomputable def run (p : Program) (size : Nat) :
    Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match step p size s with
    | .step next => run p size n next
    | result => result

noncomputable def call (i : Nat) (q : Query) (size : Nat) :
    StepResult State TerminalOut :=
  let p := entryProgForBody program i
  match initStateV2 p q with
  | .ok s => run p size 2200 s
  | .error k => .fault k

def service : Allocation :=
  ⟨7, 3, .shared, List.replicate 24 (.init 0 none), true⟩

noncomputable def result (q : Query) (v : Val) :
    StepResult State TerminalOut :=
  .done (.returned ⟨v, q.callerMem⟩)

end ServiceRun
