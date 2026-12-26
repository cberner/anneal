-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsDecision
public import InsLength

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy data)
variable {s : StateTb} {f : Inspect} {id : Nat} {p : PtrVal} {len : UInt64} {raw : Bytes}

abbrev idle (f : Inspect) (id : Nat) :=
  f.first unset (slot id) ++
    [dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,unset,
     dead,dead,dead,dead,dead,dead,dead,dead,dead,unset]

abbrev costs (f : Inspect) (id : Nat) (left capacity loan buf ptr used ac : LocalSlot) :=
  f.idle id ++ [left,capacity,loan,buf,ptr,used,ac] ++ tail29.drop 7

abbrev costTags (f : Inspect) (loan buf ptr ac : TbTagVal) :=
  f.entryTags ++ List.replicate 23 .none ++ [loan,buf,ptr,.none,ac] ++ List.replicate 30 .none

abbrev beforePage (f : Inspect) (s : StateTb) (id : Nat) :=
  outer.atPc s 2 13 9 (f.costs id unset unset unset unset unset dead dead) f.clean

abbrev askPage (f : Inspect) (s : StateTb) (id : Nat) (t : TbTagVal) :=
  outer.atPc s 2 13 10 (f.costs id unset unset unset unset (live f.d.page) dead dead)
    (f.costTags .none .none t .none)

abbrev readPage (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t : TbTagVal) :=
  outer.atPc s 2 14 0 (f.costs id unset unset unset (live v) unset dead dead)
    (f.costTags .none t .none .none)

theorem roomStart (f : Inspect) (s : StateTb) (id : Nat) (cmp : LocalSlot)
    (which : cmp = dead ∨ cmp = unset) :
    Steps prog (f.more s id cmp) (f.beforePage s id) := by
  let mid := outer.atPc s 2 13 4 (f.idle id ++ tail29) f.clean
  let tmp := outer.atPc s 2 13 7 (f.costs id unset unset unset dead dead dead dead) f.clean
  refine Steps.thenDo (t := mid) ?_ (Steps.thenDo (t := tmp) ?_ ?_)
  · cases which <;> subst cmp <;>
      exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · exact Steps.move rfl (Steps.one rfl)

theorem roomPage (h : PageRef s f.d f.pt p len raw)
    (below : Below s.nextFrameId s.tbState.frames) (id : Nat) :
    ∃ u t, Steps prog (f.beforePage s id) (f.readPage u id (data p len) t) ∧
      Stable s u ∧ View u (data p len) t raw := by
  have lent : ∃ u t, Steps prog (f.beforePage s id) (f.askPage u id t) ∧
      Stable s u ∧ Ref u pageImplTy f.d.page t := by
    exact borrow (src := 1) (dst := 33)
      (ts' := fun t => f.costTags .none .none t .none)
      h.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,child⟩ := lent
  let st := f.askPage u id t
  have eq : Stable u st := overlay _ _
  let prior := keep.trans eq
  let row := h.keep prior.toPreserve
  have held : PageRef st f.d t p len raw := ⟨row.buffer,child.keep eq.toPreserve,row.nested⟩
  have call : ∃ z y, Steps prog st (f.readPage z id (data p len) y) ∧
      Stable st z ∧ View z (data p len) y raw := by
    exact held.memory (b := 13) (i := 10) (dst := 32) (target := 14)
      (ls := f.costs id unset unset unset unset unset dead dead) (ts := f.clean)
      (ts' := fun y => f.costTags .none y .none .none)
      (Make.limitBelow prior below) rfl (fun _ => rfl) rfl rfl (fun _ => rfl)
      (fun _ _ _ => rfl)
  let ⟨z,y,obtainedPage,last,result⟩ := call
  exact ⟨z,y,step.thenDo obtainedPage,prior.trans last,result⟩

end Insert.Inspect
