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
public import ReadLoan

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace U64
open Caller

variable {u : StateTb} {val : Val} {input : Query}

/-- Exit through the actual caller-memory projection. The two dead stack
slots per comparison are absent from the observable result. -/
theorem returns {prog : Program} {initial : StateTb}
    (start : initStateTbWith prog tbProgramMeta input = .ok initial)
    (steps : Steps prog initial u)
    (top : Top u 1 []) (safe : Safe u) (caller : u.callerMem = input.callerMem)
    (ls : List LocalSlot) (plain : ∀ st, tbRetireSlots st ls = .ok st)
    (exit : evalStepTbWithState prog tbProgramMeta 0 u = leave u val ls) :
    Returns prog input val := by
  let ⟨z,done,keep,_⟩ := clean top plain
  have last : evalStepTbWith prog tbProgramMeta 0 u =
      .done (.returned ⟨val,input.callerMem⟩) := by
    unfold evalStepTbWith
    rw [exit]
    unfold leave
    rw [done]
    dsimp only
    rw [keep.mem,keep.caller,safe.restored.extract,caller]
  let ⟨_,run⟩ := Steps.follow steps ⟨1,.done last⟩
  exact SharedBorrow.Run.exact_result start run

end U64
end Search
