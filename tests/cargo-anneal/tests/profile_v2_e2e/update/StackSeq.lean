-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StackMap
import StackCreate

namespace Update.Machine.Caller.Stack
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

section
-- Reattach the saved frames after dispatching a mapped call.
variable {p : Program} {unwind : UnwindAction} {via : CallVia}
    {body cb : Body} {frame : FrameState} {mem : MemoryState}
    {cm callerMem : CallerMemory} {callee : DefId} {args : List Operand}
    {dst : Place} {dstTy : MirTy} {exit : BasicBlockId}
    {callers : List FrameState} {target : Option BasicBlockId}

private theorem foldOne {i : Nat} :
    Plain 1 (startSliceFoldV2 p unwind via body frame mem cm callee cb
      [.move ⟨i, []⟩] dst dstTy exit) := by
  unfold startSliceFoldV2
  cases p.panicStrategy <;> try exact .fault
  cases dstTy <;> try exact .fault
  case int w signed =>
    cases w <;> try exact .fault
    cases signed <;> try exact .fault
    dsimp only
    split
    · exact .fault
    · rename_i ty v ls m args
      clear args
      rcases Trusted.MirSemantics.getElem? ls dst.localId with _ | slot <;>
        try exact .fault
      split <;> try exact .fault
      apply branch
      · exact .fault
      cases via <;> first
        | exact .fault
        | exact keepAdvancePrefixCountV2 (rest := [])
        | skip
      -- A mapped sum stores its closure in the last field of a
      -- two- or three-field tuple. Match the type and value arities.
      cases ty <;> try exact .fault
      rename_i _ types
      rcases types with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try exact .fault
      all_goals cases v <;> try exact .fault
      all_goals rename_i values
      all_goals rcases values with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;>
        try exact .fault
      all_goals apply branch
      all_goals try exact .fault
      all_goals split <;> first
        | exact .fault
        | exact keepAdvanceIndexSumV2 (rest := [])
    · exact .fault
  case option ty =>
    cases ty <;> try exact .fault
    rename_i w signed
    cases w <;> try exact .fault
    cases signed <;> try exact .fault
    cases via <;> first | exact .fault | exact keepStartMapNextV2
  cases via <;> first
    | exact .fault
    | exact keepStartPathV2
    | exact keepStartCollectV2

-- The window adapter needs a mutable cursor and an empty
-- environment. Once constructed it advances in the current frame
-- or enters a callback above it.
private theorem windows {r : Except FaultKind
    (List (MirTy × Val) × List LocalSlot × MemoryState)} :
    Plain 1 (match via, r with
    | .windowsAll, .error k => .fault k
    | .windowsAll, .ok ([(.ref .mut ty, .ptr ptr), (env, .tuple [])], ls, m) =>
      match Trusted.MirSemantics.getElem? ls dst.localId with
      | none => .fault .unsupported
      | some .dead => .fault .undefined
      | some _ =>
        advanceWindowsV2 body { frame with locals := ls } m cm callee cb
          dst exit ty ptr env true
    | _, _ => .fault .unsupported) := by
  cases via <;> try exact .fault
  rcases r with _ | ⟨args, ls, m⟩ <;> try exact .fault
  rcases args with _ | ⟨⟨ty, ptr⟩, tail⟩ <;> try exact .fault
  cases ty <;> try exact .fault
  rename_i mu _
  cases mu <;> try exact .fault
  cases ptr <;> try exact .fault
  rcases tail with _ | ⟨⟨_, env⟩, more⟩ <;> try exact .fault
  cases env <;> try exact .fault
  rename_i fields
  cases fields <;> try exact .fault
  cases more <;> try exact .fault
  dsimp only
  split <;> first | exact .fault | exact keepAdvanceWindowsV2

private theorem foldTwo {i : Nat} {second : Operand} :
    Plain 1 (startSliceFoldV2 p unwind via body frame mem cm callee cb
      [.move ⟨i, []⟩, second] dst dstTy exit) := by
  unfold startSliceFoldV2
  cases p.panicStrategy <;> try exact .fault
  rcases second with _ | ⟨_, _ | _⟩ | _
  all_goals cases dstTy <;> try exact .fault
  all_goals try exact windows
  cases via <;> first | exact .fault | exact keepStartExtendV2

theorem keepStartSliceFoldV2 :
    Plain 1 (startSliceFoldV2 p unwind via body frame mem cm callee cb args
      dst dstTy exit) := by
  -- A fold accepts one or two operands starting with a local move.
  -- Distinguish these cases before dispatching on the result type.
  rcases args with _ | ⟨a, rest⟩
  · unfold startSliceFoldV2
    cases p.panicStrategy <;> exact .fault
  cases a <;> try (unfold startSliceFoldV2; cases p.panicStrategy <;> exact .fault)
  rename_i first
  rcases first with ⟨i, proj⟩
  cases proj with
  | cons =>
    unfold startSliceFoldV2
    cases p.panicStrategy <;> exact .fault
  | nil =>
    rcases rest with _ | ⟨second, _ | _⟩
    · exact foldOne
    · exact foldTwo
    · unfold startSliceFoldV2
      cases p.panicStrategy <;> try exact .fault
      cases second <;> try exact .fault
      rename_i next
      rcases next with ⟨_, proj⟩
      cases proj <;> exact .fault

theorem keepEvalCallViaV2 :
    Plain (callers.length + 1) (evalCallViaV2 p body frame callers mem
      callerMem via callee args dst target unwind) := by
  unfold evalCallViaV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply attach
    | exact keepEnterCalleeV2
    | exact keepStartChildChainV2
    | exact keepStartEditV2
    | exact keepStartSliceFoldV2
    | apply branch
    | dsimp only
    | split

end

section
-- The returning callee has already been removed from the count.
-- A callback can reenter its callee, but cannot pop its caller.
variable {callerBb bb : BasicBlock} {caller frame : FrameState}
    {rest : List FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {dst : Place} {t : BasicBlockId} {pointee : MirTy} {retVal : Val}
    {p : Program} {body : Body}

theorem keepStoreBoxCloneResultV2 :
    Plain (rest.length + 1) (storeBoxCloneResultV2 callerBb caller rest mem
      callerMem dst t pointee retVal) := by
  unfold storeBoxCloneResultV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply branch
    | dsimp only
    | split

theorem keepEvalReturnToCallerV2 :
    Plain (rest.length + 1) (evalReturnToCallerV2 p body bb frame caller rest
      mem callerMem) := by
  unfold evalReturnToCallerV2
  repeat' first
    | exact .fault
    | exact .step (Nat.le_refl _)
    | exact .step (Nat.le_succ _)
    | apply attach
    | exact keepResumePrefixCountV2 (rest := [])
    | exact keepResumeWindowsV2
    | exact keepResumeExtendV2
    | exact keepPutAdapterResultV2
    | exact keepResumeEditV2
    | exact keepResumePathV2
    | exact keepResumeCollectV2
    | exact keepStoreBoxCloneResultV2
    | exact keepResumeIndexSumV2 (rest := [])
    | apply branch
    | dsimp only
    | split

end

section
variable {p : Program} {b : Body} {f : FrameState} {rest : List FrameState}
    {mem : MemoryState} {cm : CallerMemory} {op : StatementKind}

private theorem statement : Plain (rest.length + 1)
    (attachCallers rest (evalStatementV2 b f mem cm op)) := by
  apply attach
  have motion := sequentialMotion b f mem cm op
  generalize (evalStatementV2 b f mem cm op) = res at motion ⊢
  cases motion with
  | failed => exact .fault
  | advanced slots _ => exact .step (by rw [slots]; exact Nat.le_refl _)

-- Unwinding can skip callers in a program built for a different
-- panic strategy. The installed programs both use abort.
theorem ordinary (aborts : p.panicStrategy = .abort) (s : State) :
    Step (fun a : State => a.frames.length) (fun t => t)
      s.frames.length (evalStepV2 p s) := by
  unfold evalStepV2
  cases s.frames with
  | nil => exact True.intro
  | cons frame callers =>
    dsimp only
    split
    · exact True.intro
    split
    · exact True.intro
    split
    · exact pushed statement
    split
    · split
      · exact pushed keepEvalCallV2
      · exact pushed keepEvalCallV2
      · exact pushed keepEvalCallViaV2
      · exact pushed keepEvalVtableCallV2
      · exact pushed keepEvalCallIndirectV2
      · cases callers with
        | nil => exact single
        | cons caller tail => exact popped keepEvalReturnToCallerV2
      · cases callers with
        | nil => exact single
        | cons caller tail =>
          dsimp only
          unfold evalUnwindResumeV2
          rw [aborts]
          split <;> exact True.intro
      all_goals try rw [aborts]
      all_goals
        repeat' first
          | exact single
          | contradiction
          | apply pushed
          | apply attach
          | apply keepEvalTerminatorV2
          | intro bad; contradiction
          | split
      all_goals
        intro bad
        simp only [bad] at *
        contradiction
    · exact True.intro

theorem sequential (id : Nat) : Sound (Machine.sequential id) :=
  ordinary (p := { WriteSeq.program with entryDefId := id }) rfl

end

end Update.Machine.Caller.Stack
