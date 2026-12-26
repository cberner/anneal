-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanFinish
public import Anneal.MirSymExec.V2.Program.Reclaim

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.MirSymExec.V2.ProgramExec (Restored)

private noncomputable def leave (s : StateTb) (v : Val) (ls : List LocalSlot) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 ls with
  | .error k => .fault k
  | .ok z => .done (.returned ⟨v,extractReturnMemoryV2 z.callerMem z.mem ls⟩,
      {z with frames := []})

namespace Frame

/-- Returning the root planner does not export either the dead closure or
the two temporary Option slots used by the size calculation. -/
theorem rootReturn (f : Frame) {s : StateTb} {slot : LocalSlot} (n i : Nat) (tag : TbTagVal)
    (root : f.k = ⟨1,none,none,[]⟩)
    (top : Top s 1 []) (restored : Restored s.callerMem s.mem)
    (localSlot : ∀ u, deallocateLocalTb u slot = .ok u) :
    evalStepTbWith f.prog {} 0 (f.finished s n i slot tag) =
      .done (.returned ⟨result n i,s.callerMem⟩) := by
  let st := f.finished s n i slot tag
  let slots := f.resultSlots n i slot
  have frame : Stable s st := overlay _ _
  have plain : ∀ u : StateTb, tbRetireSlots u slots = .ok u := by
    intro u
    change (match deallocateLocalTb u slot with
      | .error k => Except.error k
      | .ok v => tbRetireSlots v []) = _
    rw [localSlot]
    rfl
  let ⟨z,done,keep,_⟩ := clean (frame.top top) plain
  have exit : evalStepTbWithState f.prog {} 0 st = leave st (result n i) slots := by
    cases f with
    | mk kind k _ _ _ _ _ _ _ =>
      change k = _ at root
      subst k
      cases kind <;> rfl
  change evalStepTbWith f.prog {} 0 st = _
  unfold evalStepTbWith
  rw [exit]
  unfold leave
  rw [done]
  dsimp only
  rw [keep.mem,keep.caller,frame.mem,frame.caller,restored.extract]

end Frame
end Removals.Plan
