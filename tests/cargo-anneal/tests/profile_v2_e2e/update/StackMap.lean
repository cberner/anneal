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

-- A mapper or predicate may run the same callback again. Each
-- iteration keeps the calling frame even after the final item.
variable {body cb : Body} {frame : FrameState} {rest : List FrameState}
    {m : MemoryState} {cm : CallerMemory} {callee : DefId} {dst : Place}
    {exit : BasicBlockId} {ty env : MirTy} {i total : Nat}
    {keep checks handler : Bool} {slot : MemPlace} {src : LocalId} {ret : Val}
    {uw : UnwindAction} {args : List Operand}

theorem keepAdvancePrefixCountV2 {cursor : Val} :
    Plain (rest.length + 1) (advancePrefixCountV2 body frame rest m cm callee
      cb dst exit ty cursor i keep) := by
  unfold advancePrefixCountV2
  -- Discard malformed cursors before entering the callback.
  cases ty <;> try exact .fault
  rename_i _ fs
  rcases fs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact .fault
  cases cursor <;> try exact .fault
  rename_i vs
  rcases vs with _ | ⟨a, vs⟩ <;> try exact .fault
  cases a <;> try exact .fault
  rcases vs with _ | ⟨b, vs⟩ <;> try exact .fault
  cases b <;> try exact .fault
  rcases vs with _ | ⟨c, vs⟩ <;> try exact .fault
  cases c <;> try exact .fault
  rename_i ys
  cases ys <;> try exact .fault
  cases vs <;> try exact .fault
  rcases cb.locals with _ | ⟨ret, ts⟩ <;> try exact .fault
  cases ret <;> try exact .fault
  rcases ts with _ | ⟨_, _ | ⟨ref, _⟩⟩ <;> try exact .fault
  cases ref <;> try exact .fault
  rename_i loan _
  cases loan <;> try exact .fault
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | exact keepEnterCalleeV2
    | apply branch
    | dsimp only
    | split

theorem keepAdvanceIndexSumV2 {cursor : Val} :
    Plain (rest.length + 1) (advanceIndexSumV2 body frame rest m cm callee cb
      dst exit ty cursor slot i total) := by
  unfold advanceIndexSumV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | exact keepEnterCalleeV2
    | apply branch
    | dsimp only
    | split

theorem keepResumePrefixCountV2 :
    Plain (rest.length + 1) (resumePrefixCountV2 body frame rest m cm callee
      cb dst exit src ret) := by
  unfold resumePrefixCountV2
  -- Check the Boolean result and saved cursor, index and loan.
  cases ret <;> try exact .fault
  cases Trusted.MirSemantics.getElem? body.locals src <;> try exact .fault
  rcases frame.locals.drop body.locals.length with
    _ | ⟨_ | (_ | first) | _ | _ | _, tail⟩ <;> try exact .fault
  rcases tail with _ | ⟨_ | (_ | value) | _ | _ | _, tail⟩ <;> try exact .fault
  cases value <;> try exact .fault
  rename_i word
  rcases word with ⟨w, sign, _⟩
  cases w <;> try exact .fault
  cases sign <;> try exact .fault
  rcases tail with _ | ⟨last, tail⟩ <;> try exact .fault
  cases last <;> try exact .fault
  cases tail <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepAdvancePrefixCountV2
    | apply branch
    | dsimp only
    | split

-- An overflowing sum releases the mapper's closure slot first.
-- Panic-abort has no cleanup edge into an earlier stack frame.
private theorem overflow {n : Nat} :
    Plain n (evalSingleFrameUnwindPanicV2 body frame m cm .abort uw handler) := by
  cases uw <;> unfold evalSingleFrameUnwindPanicV2 <;> split <;>
    first | exact .fault | exact .done True.intro

theorem keepResumeIndexSumV2 :
    Plain (rest.length + 1) (resumeIndexSumV2 checks handler body frame rest m
      cm callee cb dst exit src ret uw) := by
  unfold resumeIndexSumV2
  -- A resumable sum keeps exactly four saved locals. Eliminate
  -- malformed continuations before analyzing overflow.
  cases ret <;> try exact .fault
  cases Trusted.MirSemantics.getElem? body.locals src <;> try exact .fault
  rcases frame.locals.drop body.locals.length with
    _ | ⟨_ | (_ | cursor) | _ | _ | _, slots⟩ <;> try exact .fault
  rcases slots with _ | ⟨_ | (_ | a) | _ | _ | _, slots⟩ <;> try exact .fault
  cases a <;> try exact .fault
  rename_i word
  rcases word with ⟨w, sign, _⟩
  cases w <;> try exact .fault
  cases sign <;> try exact .fault
  rcases slots with _ | ⟨_ | (_ | b) | _ | _ | _, slots⟩ <;> try exact .fault
  cases b <;> try exact .fault
  rename_i word
  rcases word with ⟨w, sign, _⟩
  cases w <;> try exact .fault
  cases sign <;> try exact .fault
  rcases slots with _ | ⟨last, rest⟩ <;> try exact .fault
  cases last <;> try exact .fault
  cases rest <;> try exact .fault
  repeat' first
    | exact .fault
    | exact overflow
    | exact keepAdvanceIndexSumV2
    | apply branch
    | dsimp only
    | split

theorem keepAdvanceWindowsV2 {cursor : PtrVal} :
    Plain 1 (advanceWindowsV2 body frame m cm callee cb dst exit ty cursor env
      keep) := by
  unfold advanceWindowsV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | exact keepEnterCalleeV2
    | apply branch
    | dsimp only
    | split

theorem keepResumeWindowsV2 :
    Plain 1 (resumeWindowsV2 body frame m cm callee cb dst exit args ret) := by
  unfold resumeWindowsV2
  -- Only a single extra local holding the cursor can resume
  -- the predicate. Invalid call shapes fault immediately.
  rcases args with _ | ⟨op, rest⟩ <;> try exact .fault
  cases op <;> try exact .fault
  rename_i first
  rcases first with ⟨_, _ | _⟩ <;> try exact .fault
  rcases rest with _ | ⟨_, _ | _⟩ <;> try exact .fault
  cases ret <;> try exact .fault
  rcases frame.locals.drop body.locals.length with
    _ | ⟨_ | (_ | ptr) | _ | _ | _, rest⟩ <;> try exact .fault
  cases ptr <;> try exact .fault
  cases rest <;> try exact .fault
  rcases cb.locals with _ | ⟨hd, rest⟩ <;> try exact .fault
  cases hd <;> try exact .fault
  rcases rest with _ | ⟨arg, _⟩ <;> try exact .fault
  cases arg <;> try exact .fault
  repeat' first
    | exact .fault
    | exact keepAdvanceWindowsV2
    | apply branch
    | dsimp only
    | split

end Update.Machine.Caller.Stack
