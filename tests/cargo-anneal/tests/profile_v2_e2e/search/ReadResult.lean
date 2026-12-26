-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase
public import Anneal.MirWp.V2StepShield

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

/-- A terminal exact result. The method cannot fault, panic or diverge,
and every possible return exposes precisely the input caller memory. -/
def Returns (prog : Program) (input : Query) (v : Val) : Prop :=
  WellFormedTbWith prog tbProgramMeta input ∧
    ¬ DivergesTbWith prog tbProgramMeta input ∧
    ∀ out, BehaviorTbWith prog tbProgramMeta input out ↔ out = .returned ⟨v,input.callerMem⟩

noncomputable def leave (s : StateTb) (v : Val) (ls : List LocalSlot) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 ls with
  | .error k => .fault k
  | .ok u => .done (.returned ⟨v,extractReturnMemoryV2 u.callerMem u.mem ls⟩,{u with frames := []})

end Caller
end Search
