-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadResult

@[expose] public section

namespace Search.Caller
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Captured

/-- Both accessor constructors return a shared borrow inside a struct.
The final reborrow runs after releasing the entry protectors. -/
noncomputable def leaveAccessor (s : StateTb) (ty : MirTy) (v : Val) (tag : TbTagVal)
    (slots : List LocalSlot) : StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 slots with
  | .error k => .fault k
  | .ok u =>
    if hasEscapingRodataPtr u.callerMem u.mem ty v then .fault .unsupported
    else if !refsStayInCallerMem u.callerMem ty v ||
        !entryRefsValidTb {} u.mem 0 [ty] [v] [] ||
        !spansPairwiseDisjoint (tbEntryValueSpans {} u.mem 0 [ty] [v] []) ||
        !tbReturnOwnedTreeOk [] u.mem ty v then .fault .undefined
    else match tbReborrowVal u none .default_ false ty v tag {} none [] [] with
      | .error k => .fault k
      | .ok (z,_) => .done (.returned ⟨v,extractReturnMemoryV2 u.callerMem u.mem
          slots⟩,{z with frames := []})

theorem finishAccessor {s : StateTb} {prog : Program} {cm : CallerMemory}
    {ty : MirTy} {v : Val} {tag : TbTagVal} {slots : List LocalSlot}
    (exit : evalStepTbWithState prog {} 0 s = leaveAccessor s ty v tag slots)
    (plain : ∀ st, tbRetireSlots st slots = .ok st)
    (valid : validCallerMemory cm = true)
    (mem : s.mem = entryMemoryWithCaller cm) (caller : s.callerMem = cm) (top : Top s 1 [])
    (resident : refsStayInCallerMem cm ty v = true)
    (checks : ∀ u, Preserve s u → entryRefsValidTb {} u.mem 0 [ty] [v] [] = true ∧
       spansPairwiseDisjoint (tbEntryValueSpans {} u.mem 0 [ty] [v] []) = true ∧
       tbReturnOwnedTreeOk [] u.mem ty v = true ∧
       ∃ z t, tbReborrowVal u none .default_ false ty v tag {} none [] [] = .ok (z,t)) :
    evalStepTbWith prog tbProgramMeta 0 s = .done (.returned ⟨v,cm⟩) := by
  let ⟨u,done,keep,_⟩ := clean top plain
  have same := keep.mem.trans mem
  have returned := keep.caller.trans caller
  let ⟨ok,safe,owned,z,t,pass⟩ := checks u keep
  have privateOk : hasEscapingRodataPtr cm u.mem ty v = false :=
    hasEscapingRodataPtr_false_of_allocations_eq (by rw [same]; rfl) _ _
  change evalStepTbWith prog {} 0 s = _
  unfold evalStepTbWith
  rw [exit]
  unfold leaveAccessor
  rw [done]
  dsimp only
  rw [returned,privateOk,resident,ok,safe,owned,pass]
  dsimp only
  rw [same,extractReturnMemoryV2_entryMemory,extractCallerMemory_entry _ valid]
  rfl

end Search.Caller
