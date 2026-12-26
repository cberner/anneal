-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchProbe
public import BranchSeparator
public import BranchExtract

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Probe

abbrev response (c : Probe) (s : StateTb) (q : TbTagVal) (v : Val) (t : TbTagVal) :=
  c.a.link.atPc s c.a.id 5 0
    (c.slots (live c.a.args.query) [unset,unset,live (packedSlice false v),unset,unset])
    (c.tags q (packedTag t) .none)

abbrev before (c : Probe) (s : StateTb) (q : TbTagVal) (v : Val) (t : TbTagVal) :=
  c.a.link.atPc s c.a.id 5 2
    (c.slots (live c.a.args.query) [unset,unset,live (packedSlice false v),dead,dead])
    (c.tags q (packedTag t) .none)

abbrev compare (c : Probe) (q : TbTagVal) (v : Val) (t : TbTagVal) : Comparison :=
  ⟨c.a,c.lo,c.hi,c.mid,v,q,t⟩

variable {c : Probe} {s z : StateTb} {v : Val} {t : TbTagVal} {xs : Bytes}

theorem pop (c : Probe) (q arg : TbTagVal) (obj : Val) (tag : TbTagVal)
    (keep : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames) (view : View z v t xs) :
    ∃ u r, Steps c.a.prog (Separator.done ((c.site q).callee s c.a.args.accessor arg c.mid)
        z v obj t tag) (c.response u q v r) ∧ Stable s u ∧ View u v r xs := by
  let a := c.site q
  let b := a.callee s c.a.args.accessor arg c.mid
  let st := Separator.done b z v obj t tag
  have eq : Stable z st := overlay _ _
  let ls := a.slots unset unset unset
  let ts := a.tags .none .none
  let clean := Separator.returnSlots b v obj
  have ret : evalStepTbWithState c.a.prog tbProgramMeta 0 st =
      Separator.retPacked st s.nextFrameId clean c.a.link c.a.id c.a.body.locals ls ts v t := by
    unfold st clean b IndexCall.callee IndexCall.next IndexCall.saved ls ts a site Frame.id Frame.body
    cases c.a.fixed <;> rfl
  let ⟨u,exitOk,stable,pres⟩ := restore (eq.top top) (slots := clean)
    (fun _ => rfl) (keep.trans eq.toPreserve) rfl
  have validView := view.keep (eq.toPreserve.trans pres)
  let ⟨ok,disjoint,valid⟩ := Separator.returnValid validView
  let ⟨w,r,run,after,fresh⟩ := validView.live.share
  have packed : tbReborrowVal u none .default_ false ty_11 (packedSlice false v)
      (packedTag t) {} none [] [] = .ok (w,packedTag r) := packed_retag false run
  have write : writePlaceTb c.a.body.locals ls ts w (localPlace 18) ty_11 (packedSlice false v)
      (packedTag r) = .ok (a.slots (live (packedSlice false v)) unset unset,
        a.tags (packedTag r) .none,w) := by
    apply write_at (packed_valid view false)
    · unfold Frame.body
      cases c.a.fixed <;> rfl
    all_goals rfl
  refine ⟨w,r,Steps.one ?_,stable.trans after,validView.retag after.mem fresh⟩
  unfold evalStepTbWith
  change (match evalStepTbWithState c.a.prog tbProgramMeta 0 st with
    | .step u => StepResult.step u
    | .done (out,_) => .done out
    | .fault k => .fault k) = _
  rw [ret]
  unfold Separator.retPacked
  rw [exitOk]
  dsimp only
  rw [ok,disjoint,valid,packed]
  dsimp only
  rw [write]
  rfl

theorem unwrap (c : Probe) (q : TbTagVal) (view : View s v t xs)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u r, Steps c.a.prog (c.response s q v t) ((c.compare q v r).first u) ∧
      Stable s u ∧ View u v r xs := by
  let st := c.before s q v t
  have prep : Steps c.a.prog (c.response s q v t) st := by
    unfold st before response Frame.id
    cases c.a.fixed <;> exact Steps.move rfl (Steps.one rfl)
  have ready : Stable s st := overlay _ _
  let ⟨u,r,call,pres,loan⟩ := Separator.extract (view.keep ready.toPreserve) below
  refine ⟨u,r,Steps.thenDo prep (Steps.one ?_),ready.trans pres,loan⟩
  unfold st before Frame.id at call ⊢
  unfold Comparison.first compare Frame.id
  revert call
  cases c.a.fixed <;> intro call <;>
    exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      call (write_at loan.check rfl rfl rfl rfl)

/-- One exact separator probe, without replacing the query by a decoded
constant. Both comparators run on the loans produced by these MIR calls. -/
theorem probe {n : Nat} {width : Option Nat} {raw query : Bytes}
    (h : Receiver s c.a.args.accessor c.a.args.accessorTag n)
    (widths : Widths s.mem c.a.args.accessor width)
    (table : Table s c.a.args.accessor raw) (clear : Clear c.a.link)
    (left : View s c.a.args.query c.a.args.queryTag query)
    (safe : U64.Safe s) (hi : c.mid < n)
    (interval : KeyInterval raw (branchPositions width raw n) c.mid xs)
    (sizes : c.a.fixed = true → query.length = 8 ∧ xs.length = 8) :
    ∃ u v r, Steps c.a.prog (c.start s)
      (c.a.compared u c.lo c.hi c.mid v r (order c.a.ordering query xs)) ∧ U64.Progress s u := by
  have fit := Nat.le_trans (Nat.le_of_lt hi) h.header.fit
  let ⟨a,q,loan,ka,borrowed⟩ := first (c := c) left
  let ⟨b,_,loan',kb,argument⟩ := second (c := c) q (h.keep ka) (fit_count fit)
  let ⟨_,arg,push_,entered,top,self⟩ := push (c := c) q argument clear fit
  have before := (ka.trans kb).toPreserve.trans entered
  let p := (c.site q).callee b c.a.args.accessor arg c.mid
  let ⟨_,value,object,_,tag,load,loaded,view⟩ := Separator.key (b := p) self
    (widths.keep before) (table.keep before) (c.next_clear q b clear) hi interval
  let ⟨_,_,resume,returned,key⟩ := c.pop q arg object tag
    (entered.trans loaded.toPreserve) (loaded.top top) view
  have seen := (ka.trans kb).trans returned
  let ⟨_,r,unpack,more,right⟩ := c.unwrap q key (h.keep seen).below
  have ready := U64.Progress.stable (seen.trans more)
  have queryLoan := borrowed.keep ((kb.trans returned).trans more).toPreserve
  let ⟨u,invoke,result⟩ := Comparison.run (c := c.compare q value r)
    queryLoan right sizes (ready.safe safe) (ready.below h.below)
  refine ⟨u,value,r,?_,ready.trans result⟩
  exact Steps.thenDo loan (Steps.thenDo loan' (Steps.thenDo push_
    (Steps.thenDo load (Steps.thenDo resume (Steps.thenDo unpack invoke)))))

end Probe
end Branch
