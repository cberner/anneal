-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchLoad
public import BranchCall

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Load

variable {s z : StateTb} {raw : Bytes} {p : PtrVal} {id : Nat} {pos n : UInt64}
  {b : Indexed} {tag t : TbTagVal} {v : Val}

/-- At each page read the shared reference is loaded, reborrowed, passed
to the real method and returned as a loan on the Arc's frozen data. -/
theorem run (a : Load) {count : Nat} (self : Receiver s b.ac b.t count)
    (table : Table s b.ac raw) (clear : Clear b.k) :
    ∃ u page tag p n t, Steps b.prog (a.before b s)
        (a.done b u page (.slicePtr p n) tag t) ∧
      Stable s u ∧ View u (.slicePtr p n) t raw ∧ LimitedAt u.mem p := by
  let ⟨x,id,pos,p,n,tag,load,kx,ref,page⟩ := a.fetch (b := b) table self.shared
  let ⟨y,t,prep,ky,loan⟩ := a.lend b page ref
  have before := kx.trans ky
  let st := a.invoking b y (argument id pos) tag t
  have ready : Stable y st := overlay _ _
  have eq : evalStepTbWith b.prog tbProgramMeta 0 st =
      guarded b.k memoryBody
      (enterCalleeTb tbProgramMeta b.prog (a.saved b (argument id pos) tag) b.k.rest st
        memoryId memoryBody [(pageRef,argument id pos)] [t] (localPlace a.dst) (some a.resume)) := by
    unfold st
    cases a <;> rfl
  let here := page.keep (ky.trans ready).toPreserve
  let ⟨u,ret,call,stable,out⟩ := here.buffer.memory_call (entry := b.entry) (outer := b.k)
    (owner := a.caller) (b := a.block) (i := a.pc+2) (dst := a.dst) (target := a.resume)
    (tys := a.body.locals)
    (ls := a.slots b unset unset (live (argument id pos))) (ts := a.tags b .none .none tag)
    (ls' := a.slots b (live (data p n)) unset (live (argument id pos)))
    (ts' := fun r => a.tags b r .none tag)
    (loan.live.keep ready.toPreserve) here.call (self.keep before).below
    (eq.trans (clear.run _)) (fun _ => by cases a <;> rfl)
    (by cases a <;> rfl) (by cases a <;> rfl) (fun _ => by cases a <;> rfl)
    (fun _ _ _ => by cases a <;> rfl)
  exact ⟨u,argument id pos,tag,advance p 16,n,ret,load.thenDo (prep.thenDo call),
    (before.trans ready).trans stable,out,(here.buffer.keep stable.toPreserve).limit⟩

end Load
end Branch
