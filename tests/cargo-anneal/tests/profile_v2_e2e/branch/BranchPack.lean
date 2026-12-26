-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSlice

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Separator
variable {s : StateTb} {xs : Bytes} {v : Val} {t : TbTagVal}

theorem valid (view : View s v t xs) :
    refsValidInMemTb s.mem ty_11 (packedSlice false v) {} none [] [] = .ok () := by
  let ⟨p,n,eq,_⟩ := view.data
  subst v
  change (match refValidInMemTb s.mem .shared bytes (.slicePtr p n) {} none [] with
    | Except.error k => Except.error k
    | Except.ok () => .ok ()) = _
  rw [view.ref.valid]

/-- Packing a borrowed subslice into Option has its own validation and
aggregate reborrow before the function return reborrow. -/
theorem lend_result (view : View s v t xs) :
    ∃ u q, tbValidateAndRetagAggregate s ty_11 (packedSlice false v) (packedTag t)
      {} none [] [] = .ok (packedTag q,u) ∧ Stable s u ∧ View u v q xs := by
  let ⟨u,q,loan,keep,fresh⟩ := view.live.share
  have packed : tbReborrowVal s none .default_ false ty_11 (packedSlice false v)
      (packedTag t) {} none [] [] = .ok (u,packedTag q) := packed_retag false loan
  refine ⟨u,q,?_,keep,view.retag keep.mem fresh⟩
  unfold tbValidateAndRetagAggregate
  rw [valid view,packed]
  rfl

theorem pack {ls ls' : List LocalSlot} {ts ts' : List TbTagVal} (view : View s v t xs)
    (eval : evalArgOperandsTb body_5.locals ls ts s [.move (localPlace 22)] =
      .ok ([(slice,v)],[t],ls',ts',s)) :
    ∃ u q, evalRvalueTb {} (some 0) body_5.locals ls ts s ty_11
      (.aggregateAdtEnum ty_11 1 [.move (localPlace 22)]) [] =
        .ok (packedSlice false v,packedTag q,ls',ts',u) ∧ Stable s u ∧ View u v q xs := by
  let ⟨u,q,loan,keep,fresh⟩ := lend_result view
  refine ⟨u,q,?_,keep,fresh⟩
  dsimp only [evalRvalueTb]
  rw [eval]
  dsimp only [argValues]
  have ok : tbValidateAndRetagAggregate s ty_11 (.adtVal 1 (.tuple [v])) (.some (.seq [t]))
      (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = .ok (packedTag q,u) := loan
  rw [ok]
  change (if !true || !(checkValV2 v slice && true) then Except.error FaultKind.unsupported
    else Except.ok (packedSlice false v,packedTag q,ls',ts',u)) = _
  rw [view.check]
  rfl

end Separator
end Branch
