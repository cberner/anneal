-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSelect

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Stop

variable {s z : StateTb} {xs : Bytes} {a : Frame} {raw : Bytes} {n : Nat}

theorem pop (stop : Stop) (a : Frame) (arg : TbTagVal) (obj : Val) (tag : TbTagVal)
    (keep : Preserve s z) (top : Top z s.nextFrameId s.tbState.frames)
    (size : xs.length = 8) :
    ∃ u, Steps a.prog
      (Child.done ((stop.site a).callee s a.args.accessor arg stop.index) z xs obj tag)
      ((stop.site a).after u (Child.somePage xs) Child.someTag) ∧ Stable s u := by
  let d := stop.site a
  let b := d.callee s a.args.accessor arg stop.index
  let st := Child.done b z xs obj tag
  have eq : Stable z st := overlay _ _
  let ls := d.slots unset unset unset
  let ts := d.tags .none .none
  let clean := Child.returnSlots b xs obj
  have ret : evalStepTbWithState a.prog tbProgramMeta 0 st =
      retDirect st s.nextFrameId clean a.link a.id stop.target stop.dst a.body.locals ls ts
        ty_14 (Child.somePage xs) Child.someTag := by
    unfold st clean b IndexCall.callee IndexCall.next IndexCall.saved ls ts d site Frame.id Frame.body
    cases stop <;> cases a.fixed <;> rfl
  refine Anneal.MirWp.Borrowed.pop (keep.trans eq.toPreserve) (eq.top top)
    (slots := clean) (old := none) (tag := Child.someTag) (tys := a.body.locals) (ls := ls) (ts := ts)
    (dst := stop.dst) (fun _ => rfl) (Child.someValid size) ?_ ?_ ?_ ?_ ret
  · unfold Frame.body
    cases stop <;> cases a.fixed <;> exact fun _ => rfl
  all_goals cases stop <;> rfl

theorem selected (stop : Stop) (h : Receiver s a.args.accessor a.args.accessorTag n)
    (table : Table s a.args.accessor raw) (ok : Clear a.link) (hi : stop.index ≤ n)
    (bound : childOffset n stop.index + 8 ≤ raw.length) :
    ∃ u, Steps a.prog (stop.atExit a s)
      ((stop.site a).after u (Child.somePage (childBytes raw n stop.index)) Child.someTag) ∧
      Stable s u := by
  have small := Nat.le_trans hi h.header.fit
  let ⟨v,_,loan,kv,arg⟩ := stop.lend (a := a) h (fit_count small)
  let ⟨_,r,call,enter,top,h'⟩ := stop.push (a := a) arg ok small
  let b := (stop.site a).callee v a.args.accessor r stop.index
  let ⟨_,obj,tag,run,pres⟩ := Child.child_page (b := b) h'
    (table.keep (kv.toPreserve.trans enter)) (stop.clear a v ok) hi bound
  let ⟨u,resume,keep⟩ := stop.pop a r obj tag (enter.trans pres.toPreserve) (pres.top top)
    (Child.page_size bound)
  exact ⟨u,Steps.thenDo loan (Steps.thenDo call (Steps.thenDo run resume)),kv.trans keep⟩

abbrev unwrapAt (stop : Stop) (a : Frame) (s : StateTb) (xs : Bytes) :=
  a.link.atPc s a.id stop.target 2
    (stop.slots a unset (live (Child.somePage xs)) dead dead)
    (stop.tags a .none Child.someTag .none)

abbrev packing (stop : Stop) (a : Frame) (s : StateTb) (xs : Bytes) :=
  a.link.atPc s a.id (stop.target+1) 0
    (stop.slots a (live (number xs)) unset dead dead)
    (stop.tags a numberTag .none .none)

theorem unwrap_core (s : StateTb) (dst : Nat) (size : xs.length = 8) :
    execCoreCallTb {} dst {} s (.optionUnwrap pageTy)
      [(ty_14,Child.somePage xs)] [Child.someTag] pageTy [] = (.ok (number xs) s.mem,numberTag,s) := by
  change tbUnwrapSome {} dst [] s pageTy (number xs) numberTag = _
  unfold tbUnwrapSome
  dsimp only
  rw [valid size]
  rfl

theorem unwrap (stop : Stop) (a : Frame) (s : StateTb) (size : xs.length = 8) :
    Steps a.prog ((stop.site a).after s (Child.somePage xs) Child.someTag)
      (stop.packing a s xs) := by
  let st := stop.unwrapAt a s xs
  have prep : Steps a.prog ((stop.site a).after s (Child.somePage xs) Child.someTag) st := by
    unfold IndexCall.after site st unwrapAt Frame.id
    cases stop <;> cases a.fixed <;> exact Steps.move rfl (Steps.one rfl)
  refine Steps.thenDo prep (Steps.one ?_)
  change evalStepTbWith a.prog tbProgramMeta 0 st = .step (stop.packing a st xs)
  unfold packing st unwrapAt Frame.id
  cases stop <;> cases a.fixed <;>
    exact eval_core (s'' := _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap_core _ _ size) (write_at (valid size) rfl rfl rfl rfl)

end Stop
end Branch
