-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackCall

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

section
-- These adapters run with the caller as their only initial
-- frame. The enclosing transition restores the rest using attach.
variable {body cb a : Body} {frame : FrameState} {m : MemoryState}
    {cm : CallerMemory} {dst : Place} {exit : BasicBlockId}
    {ty dstTy : MirTy} {v : Val}
    {callee kept inserted : DefId} {args : List Operand} {p : Program}

theorem keepPutAdapterResultV2 :
    Plain 1 (putAdapterResultV2 body frame m cm dst exit ty v) := by
  unfold putAdapterResultV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepStartMapNextV2 :
    Plain 1 (startMapNextV2 body frame m cm callee cb args dst exit) := by
  unfold startMapNextV2
  -- Inspect the iterator receiver before taking the next element.
  rcases evalArgOperandsV2 body.locals frame.locals m args with
    _ | ⟨typed, ls, _⟩ <;> try exact .fault
  rcases typed with _ | ⟨⟨recv, ptr⟩, tail⟩ <;> try exact .fault
  cases recv <;> try exact .fault
  rename_i mu target
  cases mu <;> try exact .fault
  cases ptr <;> try exact .fault
  cases tail <;> try exact .fault
  rcases cb.locals with _ | ⟨hd, ts⟩ <;> try exact .fault
  cases hd <;> try exact .fault
  rename_i width sign
  cases width <;> try exact .fault
  cases sign <;> try exact .fault
  rcases ts with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  dsimp only
  repeat' first
    | exact .fault
    | exact keepEnterCalleeV2 (callers := [])
    | exact keepPutAdapterResultV2
    | apply branch
    | dsimp only
    | split

theorem keepStartChildChainV2 :
    Plain 1 (startChildChainV2 p body frame m cm kept inserted a args dst
      dstTy exit) := by
  unfold startChildChainV2
  repeat' first
    | exact .fault
    | exact keepEnterCalleeV2 (callers := [])
    | exact keepPutAdapterResultV2
    | apply branch
    | dsimp only
    | split

end

section
-- A reservation can fail or a collection can be empty. A step
-- after either decision must keep the caller.
variable {body cb : Body} {frame : FrameState} {m : MemoryState}
    {cm : CallerMemory} {callee : DefId} {dst : Place} {exit : BasicBlockId}
    {slot : MemPlace} {i stop : Nat} {program : Program}
    {unwind : UnwindAction} {args : List Operand} {ret cursor vec value : Val}
    {elem : MirTy}

theorem keepAdvanceExtendV2 {p : PtrVal} :
    Plain 1 (advanceExtendV2 body frame m cm callee cb dst exit p slot i stop) := by
  unfold advanceExtendV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | exact keepEnterCalleeV2 (callers := [])
    | apply branch
    | dsimp only
    | split

theorem keepStartExtendV2 :
    Plain 1 (startExtendV2 program unwind body frame m cm callee cb args dst
      exit) := by
  -- Handle mismatched argument shapes by reduction before splitting
  -- the branches of the extension. This keeps the proof export small.
  unfold startExtendV2
  rcases evalArgOperandsV2 body.locals frame.locals m args with
    _ | ⟨typed, ls, mem⟩ <;> try exact .fault
  rcases typed with _ | ⟨⟨recv, ptr⟩, tail⟩ <;> try exact .fault
  cases recv <;> try exact .fault
  rename_i mu target
  cases mu <;> try exact .fault
  cases target <;> try exact .fault
  cases ptr <;> try exact .fault
  rcases tail with _ | ⟨⟨ty, map⟩, tail⟩ <;> try exact .fault
  cases map <;> try exact .fault
  rename_i fields
  rcases fields with _ | ⟨bounds, rest⟩ <;> try exact .fault
  cases bounds <;> try exact .fault
  rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  rcases cb.locals with _ | ⟨_, _ | ⟨arg, _⟩⟩ <;> try exact .fault
  cases arg <;> try exact .fault
  dsimp only
  repeat' first
    | exact .fault
    | exact keepEvalSingleFrameUnwindPanicV2
    | exact keepAdvanceExtendV2
    | apply branch
    | dsimp only
    | split

theorem keepResumeExtendV2 :
    Plain 1 (resumeExtendV2 body frame m cm callee cb dst exit ret) := by
  unfold resumeExtendV2
  cases cb.locals <;> try exact .fault
  rcases frame.locals.drop body.locals.length with
    _ | ⟨_ | (_ | first) | _ | _ | _, tail⟩ <;> try exact .fault
  cases first <;> try exact .fault
  rcases tail with _ | ⟨_ | (_ | value) | _ | _ | _, tail⟩ <;> try exact .fault
  cases value <;> try exact .fault
  rcases tail with _ | ⟨last, tail⟩ <;> try exact .fault
  cases last <;> try exact .fault
  cases tail <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepAdvanceExtendV2
    | apply branch
    | dsimp only
    | split

theorem keepAdvanceCollectV2 :
    Plain 1 (advanceCollectV2 body frame m cm callee cb dst exit cursor slot
      elem vec) := by
  unfold advanceCollectV2
  repeat' first
    | exact .fault
    | exact keepEnterCalleeV2 (callers := [])
    | exact keepPutAdapterResultV2
    | apply branch
    | dsimp only
    | split

theorem keepStartCollectV2 {p : Program} :
    Plain 1 (startCollectV2 p unwind body frame m cm callee cb args dst elem
      exit) := by
  unfold startCollectV2
  repeat' first
    | exact .fault
    | exact keepEvalSingleFrameUnwindPanicV2
    | exact keepAdvanceCollectV2
    | apply branch
    | dsimp only
    | split

theorem keepResumeCollectV2 :
    Plain 1 (resumeCollectV2 body frame m cm callee cb dst exit value) := by
  unfold resumeCollectV2
  -- Only the cursor, vector and indirect slot may remain on return.
  rcases frame.locals.drop body.locals.length with
    _ | ⟨_ | (_ | first) | _ | _ | _, tail⟩ <;> try exact .fault
  rcases tail with _ | ⟨_ | (_ | value) | _ | _ | _, tail⟩ <;> try exact .fault
  cases value <;> try exact .fault
  rcases tail with _ | ⟨last, tail⟩ <;> try exact .fault
  cases last <;> try exact .fault
  cases tail <;> try exact .fault
  rcases Trusted.MirSemantics.getElem? body.locals dst.localId with
    _ | ty <;> try exact .fault
  cases ty <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepAdvanceCollectV2
    | apply branch
    | dsimp only
    | split

end

end Update.Machine.Caller.Stack
