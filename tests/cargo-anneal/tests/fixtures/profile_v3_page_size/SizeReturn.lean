-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SizeDispatch
public import Anneal.MirWp.V2StepShield

@[expose] public section

namespace SizeQuery

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState Anneal.MirWp.Queries Captured

noncomputable def leave (s : StateTb) (ls : List LocalSlot) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 ls with
  | .error k => .fault k
  | .ok u => .done (.returned ⟨value,extractReturnMemoryV2 u.callerMem u.mem ls⟩,{u with frames := []})

theorem finish {cm : CallerMemory} {s : StateTb} {p : PtrVal} {tag : TbTagVal}
    (valid : validCallerMemory cm = true) (mem : s.mem = entryMemoryWithCaller cm)
    (caller : s.callerMem = cm) (top : Top s 1 []) :
    Queries.Run contracts prog (.returned ⟨value,cm⟩) (completed s p tag) := by
  let ls := results p ++ [dead]
  let u := root.atPc s 0 1 1 ls (tags tag .none)
  have last : ordinary prog (completed s p tag) = .step u := rfl
  have ret : evalStepTbWithState prog tbProgramMeta 0 u = leave u ls := rfl
  let ⟨z,done,keep,_⟩ := clean (slots := ls) (s := u) top (fun _ => rfl)
  refine .step (.step last) (.done (.done ?_))
  change evalStepTbWith prog tbProgramMeta 0 u = _
  unfold evalStepTbWith
  rw [ret]
  unfold leave
  rw [done]
  dsimp only
  have same : u.mem = entryMemoryWithCaller cm := mem
  have old : u.callerMem = cm := caller
  rw [keep.mem,keep.caller,same,old,extractReturnMemoryV2_entryMemory,
    extractCallerMemory_entry _ valid]

theorem caller (q : Query) (h : ValidEntryArgsTb body_0 q) :
    WellFormedWithQueriesTb contracts prog q ∧ ¬ DivergesWithQueriesTb contracts prog q ∧
    ∀ out, ReachesQueryResultTb contracts prog q (.done out) →
      out = .returned ⟨value,q.callerMem⟩ := by
  cases q with
  | mk args cm =>
    let ⟨p,eq⟩ := shape h.2.1
    change args = [key p] at eq
    subst args
    let ⟨s,t,init,mem,old,top,ref⟩ := begin h
    let ⟨u,c,steps,stable,key⟩ := prepare ref
    let ⟨z,post,edge⟩ := invoke h (stable.mem.trans mem) key (stable.top top) t
    let all := stable.trans post
    have result := finish (p := p) (tag := t) h.1 (all.mem.trans mem)
      (all.caller.trans old) (all.top top)
    let ⟨safe,term,_,done⟩ := ((Path.lift steps).run (.step edge result)).complete init
    exact ⟨safe,term,done⟩

end SizeQuery
