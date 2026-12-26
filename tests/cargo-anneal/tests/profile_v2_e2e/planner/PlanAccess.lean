-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanLoans
public import Anneal.Redb.LeafField
public import PlanValid

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField

abbrev tokenLayout : StructLayout := ⟨705760176,24,3,[]⟩
abbrev token := MirTy.opaqueHandle tokenLayout
abbrev tokenRef := MirTy.ref .shared token
abbrev sourcePlace : Place := ⟨1,[.deref,.field 1 tokenRef]⟩

namespace Frame

abbrev accessSlots (f : Frame) (n b : Nat) (service : LocalSlot) :=
  f.serviceSlots n b unset unset service

abbrev accessing (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 5 2 (f.accessSlots n b unset) (f.serviceTags .none .none)

abbrev fetched (f : Frame) (s : StateTb) (n b : Nat) (ptr : PtrVal) (tag : TbTagVal) :=
  f.k.atPc s f.id 5 3 (f.accessSlots n b (live (.ptr ptr))) (f.serviceTags .none tag)

abbrev calling (f : Frame) (s : StateTb) (n b : Nat) (ptr : PtrVal) (tag loan : TbTagVal) :=
  f.k.atPc s f.id 5 4 (f.serviceSlots n b unset (live (.ptr ptr)) (live (.ptr ptr)))
    (f.serviceTags loan tag)

/-- A resident helper has a shared reference to the page allocator in
its second field. No byte of the referenced allocator is inspected. -/
structure Source (f : Frame) (s : StateTb) (ptr : PtrVal) (tag : TbTagVal) : Prop where
  key : Ref s token (.ptr ptr) tag
  resident : ∃ aid off, f.helper = ⟨some aid,off,.isize⟩ ∧
    Range s ⟨some aid,off,.isize⟩ f.helperTag 32 ∧
    Field s.mem aid off 1 8 tokenRef (.ptr ptr) 32 ∧
    tbReadValTags aid (startByte off 1) tokenRef (.ptr ptr) s.memTags = tag

variable {s : StateTb} {ptr : PtrVal} {tag : TbTagVal}

theorem sourceRead (f : Frame) (n b : Nat) (src : Source f s ptr tag) :
    let ls := f.accessSlots n b unset
    let ts := f.serviceTags .none .none
    ∃ z, evalOperandToSlotTb f.method.locals ls ts s (.copy sourcePlace) =
        .ok (tokenRef,some (.ptr ptr),tag,ls,ts,z) ∧ Stable s z := by
  let ⟨aid,off,shape,range,field,tagOk⟩ := src.resident
  let ⟨z,h,st⟩ := field.copyRange range (f.accessSlots n b unset) (f.serviceTags .none .none)
  rw [tagOk] at h
  refine ⟨z,?_,st⟩
  cases f with
  | mk kind link self p q len x y t =>
    change self = _ at shape
    subst self
    cases kind <;> exact h

theorem sourceCopy (f : Frame) (n b : Nat) (src : Source f s ptr tag) :
    ∃ z, Steps f.prog (f.atService s n b) (f.fetched z n b ptr tag) ∧ Stable s z := by
  have first : Steps f.prog (f.atService s n b) (f.accessing s n b) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact Steps.move rfl (.one rfl)
  let a := f.accessing s n b
  have stable : Stable s a := overlay _ _
  have next : Source f a ptr tag := by
    let ⟨aid,off,shape,range,field,t⟩ := src.resident
    exact ⟨src.key.keep stable.toPreserve,aid,off,shape,range.keep stable.toPreserve,field,t⟩
  let ⟨z,picked,after⟩ := f.sourceRead n b next
  have rhs : evalRvalueTb { localFacts := [] } (some 21) f.method.locals
      (f.accessSlots n b unset) (f.serviceTags .none .none) a tokenRef
      (.use (.copy sourcePlace)) f.method.vtables =
        .ok (.ptr ptr,tag,f.accessSlots n b unset,f.serviceTags .none .none,z) := by
    unfold evalRvalueTb
    dsimp only
    rw [picked]
    dsimp only
    have ok : refsValidInMemTb z.mem tokenRef (.ptr ptr) (lookupLocalFacts 21 [])
        (lookupPointeeSize 21 []) f.method.vtables = .ok () := by
      rw [show f.method.vtables = [] from by
        cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl]
      exact (next.key.keep after.toPreserve).valid
    rw [ok]
    rfl
  refine ⟨z,first.thenDo (.one ?_),stable.trans after⟩
  cases f with
  | mk kind _ _ _ _ _ _ _ _ =>
    cases kind <;>
      exact statement rfl rfl rfl rfl (assign (s' := z) rfl rfl rhs
        (write_local src.key.check rfl rfl rfl) rfl)

theorem sourceBorrow (f : Frame) (n b : Nat) (src : Source f s ptr tag) :
    ∃ z t, Steps f.prog (f.atService s n b) (f.calling z n b ptr tag t) ∧
      Stable s z ∧ Ref z token (.ptr ptr) t := by
  let ⟨u,start,stable⟩ := f.sourceCopy n b src
  let tags := fun t => f.serviceTags t tag
  have later : ∃ z t, Steps f.prog (f.fetched u n b ptr tag) (f.calling z n b ptr tag t) ∧
      Stable u z ∧ Ref z token (.ptr ptr) t := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact borrow (src := 21) (dst := 18) (ts' := tags)
        (src.key.keep stable.toPreserve) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,t,rest,after,tokenOk⟩ := later
  exact ⟨z,t,start.thenDo rest,stable.trans after,tokenOk⟩

end Frame
end Removals.Plan
