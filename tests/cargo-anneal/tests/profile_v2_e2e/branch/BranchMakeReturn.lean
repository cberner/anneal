-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakeEntry
public import ReadAccessor

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Constructor

variable {d : Placement} {cm : CallerMemory} {raw : Bytes} {w : Option Nat}
  {s : StateTb} {t y : TbTagVal} {n : Nat}

theorem stays (h : PageBacking (entryMemoryWithCaller cm) d raw) (n : Nat) (w : Option Nat) :
    refsStayInCallerMem cm ty_4 (d.contents w n) = true := by
  let ⟨a,base,_⟩ := h.object
  have eq : refAllocIds ty_4 (d.contents w n) = [d.pid] := by cases w <;> rfl
  have here : findAllocation d.pid cm.allocations = some a := base.find
  unfold refsStayInCallerMem
  rw [eq]
  change (Option.isSome (findAllocation d.pid cm.allocations) && true) = true
  rw [here]
  rfl

theorem allowed (h : PageBacking s.mem d raw) (n : Nat) (w : Option Nat) :
    entryRefsValidTb {} s.mem 0 [ty_4] [d.contents w n] [] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [ty_4] [d.contents w n] []) = true ∧
    tbReturnOwnedTreeOk [] s.mem ty_4 (d.contents w n) = true := by
  refine ⟨?_,?_,?_⟩
  · have ok : refsValidInMemTb s.mem ty_4 (d.contents w n) (lookupLocalFacts 0 [])
        (lookupPointeeSize 0 []) [] [] = .ok () :=
      (source d w .none).validRefs (s := s) n h.page_valid
    dsimp only [entryRefsValidTb,tbRefsValidList]
    rw [ok]
    cases w <;> rfl
  all_goals cases w <;> rfl

private theorem leave_eq (d : Placement) (w : Option Nat) (t : TbTagVal)
    (s : StateTb) (n : Nat) (y : TbTagVal) :
    let a := source d w t
    evalStepTbWithState prog {} 0 (a.finished s n y) =
      Caller.leaveAccessor (a.finished s n y) ty_4 (a.value n) (a.resultTag y) (a.finalSlots n) := rfl

theorem final (h : PageBacking (entryMemoryWithCaller cm) d raw)
    (valid : validCallerMemory cm = true) (mem : s.mem = entryMemoryWithCaller cm)
    (caller : s.callerMem = cm) (top : Top s 1 []) (live : Shared s ty_2 d.page y)
    (w : Option Nat) (t : TbTagVal) (n : Nat) :
    evalStepTbWith prog tbProgramMeta 0 ((source d w t).finished s n y) =
      .done (.returned ⟨d.contents w n,cm⟩) := by
  let a := source d w t
  let st := a.finished s n y
  have over : Stable s st := overlay _ _
  refine Caller.finishAccessor (leave_eq d w t s n y) (fun _ => rfl) valid
    mem caller (over.top top) (stays h n w) ?_
  intro u keep
  have same : u.mem = entryMemoryWithCaller cm := keep.mem.trans mem
  have image : PageBacking u.mem d raw := by rw [same]; exact h
  let ⟨ok,safe,owned⟩ := allowed (s := u) image n w
  let ⟨z,r,share,_⟩ := (live.keep (over.toPreserve.trans keep)).share
  exact ⟨ok,safe,owned,z,_,a.resultShare n share⟩

end Constructor
end Branch
