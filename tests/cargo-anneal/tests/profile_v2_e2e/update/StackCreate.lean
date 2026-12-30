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
    {ty dstTy ret elem : MirTy} {v vec value : Val}
    {callee kept inserted : DefId} {args : List Operand} {p : Program}
    {ps : PanicStrategy} {via : CallVia} {i mapper : Nat} {name : String}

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
  cases p.panicStrategy <;> try exact .fault
  rcases args with _ | ⟨op, tail⟩ <;> try exact .fault
  cases op <;> try exact .fault
  rename_i place
  rcases place with ⟨id, _ | _⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  cases Trusted.MirSemantics.getElem? p.bodies inserted <;> try exact .fault
  apply branch
  · exact .fault
  rcases evalArgOperandsV2 body.locals frame.locals m [.move ⟨id, []⟩] with
    _ | ⟨vals, _, _⟩ <;> try exact .fault
  rcases vals with _ | ⟨⟨ty, val⟩, rest⟩ <;> try exact .fault
  cases ty <;> try exact .fault
  rename_i kind target
  cases kind <;> try exact .fault
  cases val <;> try exact .fault
  cases rest <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepEnterCalleeV2 (callers := [])
    | exact keepPutAdapterResultV2
    | apply branch
    | dsimp only
    | split

theorem keepStartEditV2 :
    Plain 1 (startEditV2 ps via body frame m cm callee cb args dst dstTy exit) := by
  -- The adapter accepts exactly two moves from whole locals.
  unfold startEditV2
  cases ps <;> try exact .fault
  rcases args with _ | ⟨a, tail⟩ <;> try exact .fault
  cases a <;> try exact .fault
  rename_i pos
  rcases pos with ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  rcases tail with _ | ⟨b, tail⟩ <;> try exact .fault
  cases b <;> try exact .fault
  rename_i pos
  rcases pos with ⟨_, _ | ⟨_, _⟩⟩ <;> try exact .fault
  cases tail <;> try exact .fault
  -- Separate the callbacks before inspecting their payloads.
  -- This avoids splitting the product of every type and value form.
  dsimp only
  split
  · exact .fault
  · rename_i src v env f ls mem inputs
    clear inputs
    apply branch
    · exact .fault
    apply branch
    · exact .fault
    split
    · exact .fault
    · exact .fault
    · cases via <;> try exact .fault
      case boundMap =>
        cases v <;> try exact .fault
        rename_i i payload
        rcases i with _ | _ | _ | _ <;>
          cases payload <;> try exact .fault
        all_goals
          rename_i fields
          rcases fields with _ | ⟨_, _ | _⟩ <;> try exact .fault
          all_goals try exact keepPutAdapterResultV2
          all_goals rcases boundEncoderV2 cb src env dstTy with _ | ⟨_, _⟩ <;>
            try exact .fault
          all_goals exact keepEnterCalleeV2 (callers := [])
      · cases v <;> try exact .fault
        rename_i tag val
        rcases tag with _ | _ | _ <;> try exact .fault
        · cases val <;> try exact .fault
          rename_i fields
          rcases fields with _ | ⟨u, _ | _⟩ <;> try exact .fault
          all_goals cases u <;> first
            | exact .fault
            | exact keepEnterCalleeV2 (callers := [])
        · cases val <;> try exact .fault
          rename_i fields
          rcases fields with _ | ⟨_, _ | _⟩ <;>
            first | exact .fault | exact keepPutAdapterResultV2
      · cases v <;> try exact .fault
        rename_i tag val
        rcases tag with _ | _ | _ <;> try exact .fault
        · cases val <;> try exact .fault
          rename_i fields
          rcases fields with _ | ⟨_, _ | _⟩ <;>
            first | exact .fault | exact keepPutAdapterResultV2
        · cases src <;> try exact .fault
          rename_i _ variants
          rcases variants with _ | ⟨_, _ | ⟨err, rest⟩⟩ <;> try exact .fault
          cases err <;> try exact .fault
          rename_i _ fields
          rcases fields with _ | ⟨_, _ | _⟩ <;> try exact .fault
          cases rest <;> try exact .fault
          change Plain 1 (match (_ : Except FaultKind (Val × List LocalSlot × MemoryState)) with
            | .error fault => .fault fault
            | .ok (arg, [.indirect slot], m1) =>
              enterCalleeV2 frame [] cm callee cb [(env, f), (_, arg)]
                (ls ++ [.indirect slot]) m1 dst (some exit)
            | .ok _ => .fault .unsupported)
          split <;> first | exact .fault | exact keepEnterCalleeV2 (callers := [])
      · cases src <;> try exact .fault
        rename_i mu _
        cases mu <;> try exact .fault
        cases v <;> try exact .fault
        cases dstTy <;> try exact .fault
        rename_i mu _
        cases mu <;> try exact .fault
        dsimp only
        split <;> first
          | exact .fault
          | exact keepEnterCalleeV2 (callers := [])
          | exact keepPutAdapterResultV2
  · exact .fault

theorem keepResumeEditV2 :
    Plain 1 (resumeEditV2 body frame m cm via args dst exit ret v) := by
  unfold resumeEditV2
  -- Only four adapters can consume a saved edit. Identify the
  -- adapter first so that each branch checks its own saved slots.
  dsimp only
  cases Trusted.MirSemantics.getElem? body.locals dst.localId <;> try exact .fault
  rename_i ty
  cases via <;> try exact .fault
  case boundMap =>
    rcases frame.locals.drop body.locals.length with
      _ | ⟨_ | (_ | flag) | _ | _ | _, tail⟩ <;> try exact .fault
    cases flag <;> try exact .fault
    cases tail <;> try exact .fault
    repeat' first
      | exact .fault
      | exact keepPutAdapterResultV2
      | apply branch
      | dsimp only
      | split
  case resultAndThen =>
    cases frame.locals.drop body.locals.length <;> try exact .fault
    exact branch .fault keepPutAdapterResultV2
  case resultInspectErr =>
    rcases frame.locals.drop body.locals.length with
      _ | ⟨_ | _ | _ | _ | _, _ | _⟩ <;> try exact .fault
    cases v <;> try exact .fault
    repeat' first
      | exact .fault
      | exact keepPutAdapterResultV2
      | dsimp only
      | split
  case optionInsertWith =>
    cases ty <;> try exact .fault
    rename_i kind inner
    cases kind <;> try exact .fault
    rcases frame.locals.drop body.locals.length with
      _ | ⟨_ | (_ | raw) | _ | _ | _, tail⟩ <;> try exact .fault
    cases raw <;> try exact .fault
    cases tail <;> try exact .fault
    repeat' first
      | exact .fault
      | exact keepPutAdapterResultV2
      | apply branch
      | dsimp only
      | split

theorem keepAdvancePathV2 :
    Plain 1 (advancePathV2 body frame m cm callee cb dst exit vec i) := by
  unfold advancePathV2
  repeat' first
    | exact .fault
    | exact keepEnterCalleeV2 (callers := [])
    | exact keepPutAdapterResultV2
    | apply branch
    | dsimp only
    | split

theorem keepStartPathV2 :
    Plain 1 (startPathV2 mapper name body frame m cm callee cb args dst elem
      exit) := by
  unfold startPathV2
  repeat' first
    | exact .fault
    | exact keepAdvancePathV2
    | apply branch
    | dsimp only
    | split

theorem keepResumePathV2 :
    Plain 1 (resumePathV2 body frame m cm callee cb dst exit value) := by
  unfold resumePathV2
  repeat' first
    | exact .fault
    | exact keepAdvancePathV2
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
