-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchCheck

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

/-- The indexed calls in the branch traversal all pass a shared receiver
and a usize. Record the caller's exact slots before and after each move. -/
structure IndexCall where
  entry : Nat
  k : Link
  caller : Nat
  tys : List MirTy
  block : Nat
  target : Nat
  pc : Nat
  dst : Nat
  slots : LocalSlot → LocalSlot → LocalSlot → List LocalSlot
  tags : TbTagVal → TbTagVal → List TbTagVal

namespace IndexCall

noncomputable abbrev prog (a : IndexCall) := entryProgForBody program a.entry

abbrev submit (a : IndexCall) (s : StateTb) (v : Val) (t : TbTagVal) (i : Nat) :=
  a.k.atPc s a.caller a.block a.pc (a.slots unset (live v) (word i)) (a.tags .none t)

abbrev saved (a : IndexCall) :=
  a.k.frame a.caller a.block a.pc (a.slots unset unset unset) (a.tags .none .none)

abbrev next (a : IndexCall) (s : StateTb) :=
  nextLink s a.saved a.k.rest a.dst a.target

abbrev callee (a : IndexCall) (s : StateTb) (v : Val) (t : TbTagVal) (i : Nat) : Indexed :=
  ⟨a.entry,a.next s,v,t,i⟩

abbrev after (a : IndexCall) (s : StateTb) (v : Val) (t : TbTagVal) :=
  a.k.atPc s a.caller a.target 0 (a.slots (live v) unset unset) (a.tags t .none)

noncomputable abbrev start (id : Nat) (body : Body) (b : Indexed) (s : StateTb) :=
  b.k.atPc s id 0 0 (initLocalsLoop body [b.ac,usize b.i] 0 body.locals)
    (tbInitCallLocalTags body.argumentCount [b.t,.none] 0 body.locals)

variable {s : StateTb} {v : Val} {t : TbTagVal} {n i : Nat}

theorem enter (a : IndexCall) (id : Nat) (body : Body)
    (self : Receiver s v t n) (fit : i ≤ 65535) (clear : Clear a.k)
    (tm : lookupBodyTbMeta id body.tbMeta [] = {})
    (args : (body.locals.drop 1).take body.argumentCount = [receiver,uint])
    (push : evalStepTbWith a.prog tbProgramMeta 0 (a.submit s v t i) =
      guarded a.k body
      (enterCalleeTb tbProgramMeta a.prog a.saved a.k.rest (a.submit s v t i) id body
        [(receiver,v),(uint,usize i)] [t,.none] (localPlace a.dst) (some a.target))) :
    ∃ u r, Steps a.prog (a.submit s v t i) (start id body (a.callee s v r i) u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Receiver u v r n := by
  let st := a.submit s v t i
  have ready : Stable s st := overlay _ _
  have params : Params st [receiver,uint] [v,usize i] [t,.none] :=
    .shared (self.shared.keep ready.toPreserve) (.plain rfl .nil)
  let ⟨u,_,step,pres,top,live⟩ := direct (s := st) (self.header.indexed fit)
    self.below params rfl tm args (push.trans (clear.run _))
  have keep := ready.toPreserve.trans pres
  cases live with
  | plain bad _ => cases bad
  | @shared _ _ r _ _ _ inner more =>
    cases more with
    | plain _ rest =>
      cases rest
      exact ⟨u,r,step,keep,top,self.header.keep keep,inner,top.below⟩

end IndexCall
end Branch
