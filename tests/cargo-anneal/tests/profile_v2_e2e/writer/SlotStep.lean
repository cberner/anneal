-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotCall
import WriterCut

namespace SlotScan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

-- Only inspect direct call terminators after a frame push. The
-- ordinary step remains the source of the entire successor state.
noncomputable def push (p : Program) (s out : State) : State :=
  if Nat.blt s.frames.length out.frames.length then
    match s.frames with
    | [] => out
    | f :: _ =>
      match activeFrameBody p f with
      | none => out
      | some b =>
        match Trusted.MirSemantics.getElem? b.basicBlocks f.blockIdx with
        | none => out
        | some bb =>
          match Trusted.MirSemantics.getElem? bb.statements f.stmtIdx with
          | some _ => out
          | none =>
            if Nat.beq f.stmtIdx bb.statements.length then
              match bb.terminator with
              | .call id args _ _ _ => rebuilt p b f s.mem id args out
              | _ => out
            else out
  else out

private theorem pushEq {p : Program} {s out : State} (h : evalStepV2 p s = .step out) :
    push p s out = out := by
  unfold push
  split
  · split
    · rfl
    rename_i f tail frames
    split
    · rfl
    rename_i b body
    split
    · rfl
    rename_i bb block
    split
    · rfl
    rename_i index
    split
    · rename_i here
      split
      · rename_i id args dst pc unwind term
        simp only [evalStepV2, frames, body, block, index, here, term, ite_true] at h
        exact call h
      · rfl
    · rfl
  · rfl

noncomputable def step (p : Program) (s : State) : StepResult State TerminalOut :=
  match evalStepV2 p s with
  | .step out => .step (push p s out)
  | x => x

theorem steps (p : Program) (s : State) : step p s = evalStepV2 p s := by
  unfold step
  cases run : evalStepV2 p s with
  | step out => exact congrArg StepResult.step (pushEq run)
  | done _ | fault _ => rfl

noncomputable def run (id : Nat) : Engine State :=
  let e := sequential id
  { e with tick := step e.program }

variable (id : Nat) (reply : EmptyEdit.Stub State)

private theorem tick (x : State) :
    (run id).tick x = (sequential id).tick x := steps _ x

-- Lift the pointwise step equality to the entire engine, so that
-- the public checker can use the same slot scan as the raw runner.
theorem engine (i : Nat) : run i = sequential i :=
  congrArg (fun f => { sequential i with tick := f }) (funext (tick i))

theorem first (n : Nat) (ids : List Nat) (x : State) :
    EmptyEdit.first (run id) reply n ids x =
    EmptyEdit.first (sequential id) reply n ids x := by
  induction n generalizing ids x with
  | zero => rfl
  | succ n ih =>
    simp only [EmptyEdit.first, tick, ih]
    rfl

theorem execute (n : Nat) (ids : List Nat) (x : State) :
    EmptyEdit.execute (run id) reply n ids x =
    EmptyEdit.execute (sequential id) reply n ids x := by
  induction n generalizing ids x with
  | zero => rfl
  | succ n ih =>
    simp only [EmptyEdit.execute, tick, ih]
    rfl

end SlotScan
