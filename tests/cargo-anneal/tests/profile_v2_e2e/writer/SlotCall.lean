-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotScan

namespace SlotScan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

-- On a successful direct call, replace just the local list of the
-- new frame. All callee, destination, move and borrow checks come
-- from the ordinary interpreter.
noncomputable def rebuilt (p : Program) (b : Body) (f : FrameState)
    (mem : MemoryState) (id : Nat) (args : List Operand) (out : State) :=
  match Trusted.MirSemantics.getElem? p.bodies id,
      evalArgOperandsV2 b.locals f.locals mem args, out.frames with
  | some target, .ok (vs, _, _), callee :: rest =>
    let g := { callee with locals := start target (argValues vs) }
    { out with frames := g :: rest }
  | _, _, _ => out

theorem call {p : Program} {b : Body} {f : FrameState} {tail : List FrameState}
    {mem : MemoryState} {cm : CallerMemory} {id : Nat} {args : List Operand}
    {dst : Place} {pc : Option Nat} {unwind : UnwindAction} {out : State}
    (h : evalCallV2 p b f tail mem cm id args dst pc unwind = .step out) :
    rebuilt p b f mem id args out = out := by
  unfold evalCallV2 evalCallWithV2 at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i ty target dstTy body
    split at h
    · cases h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i vs _ _ argsOk
    split at h
    · cases h
    · cases h
    split at h
    · cases h
    split at h <;> split at h <;> cases h <;>
      simp only [rebuilt, body, argsOk, exactStart]
  · cases h

end SlotScan
