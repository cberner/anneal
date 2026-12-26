-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSite
public import PlanInvoke

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

open Anneal.Redb.LeafField
namespace Site

variable {a : Site} {cm : CallerMemory} {fmt : Layout} {raw : Bytes} {xs : List Entry}
    {ids : List Nat} {p ptr : PtrVal} {len : UInt64} {s : StateTb} {x y z : TbTagVal}

noncomputable abbrev roots (cm : CallerMemory) := (SharedBorrow.rooted cm).allocRootTags

private theorem positive (i j : Nat) (h : 0 < i) : 0 < Nat.max i j := by
  dsimp only [Nat.max,max]
  cases Nat.decLe i j with
  | isTrue le => exact Nat.lt_of_lt_of_le h le
  | isFalse _ => exact h

theorem both (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len)
    {id rid v w : Nat} (left : ptr.allocId = some id)
    (root : tbLookupRootTag id (roots cm) = some v) (right : p.allocId = some rid)
    (page : tbLookupRootTag rid (roots cm) = some w) :
    a.tags cm = [⟨a.aid,a.off.toNat+32,w⟩,tokenStamp a.owner a.atOwner v] := by
  have seed (fuel : Nat) (pos : 0 < fuel) :
      tbSeedEntryMemTagsList [] (roots cm) (entryMemoryWithCaller cm)
        fuel a.values a.types [] =
          [⟨a.aid,a.off.toNat+32,w⟩,tokenStamp a.owner a.atOwner v] := by
    cases fuel with
    | zero => cases pos
    | succ n =>
      change tbSeedEntryMemTagsList [] (roots cm) (entryMemoryWithCaller cm)
        (n+1) (Search.Caller.args a.aid a.off a.q a.l) Search.Caller.Kind.indices.types
        (tbSeedEntryValMemTags [] (roots cm) (entryMemoryWithCaller cm) (n+1)
          (argument a.owner a.atOwner) (.ref .shared (helperTy a.fixed)) []) = _
      rw [tailSeed pg.image _ _ n _ _ right page,
        receiverSeed a.fixed st.field st.located _ _ left root]
  unfold tags tbSeedEntryMemTags
  exact seed _ (positive _ _ (Nat.zero_lt_succ _))

theorem pageTag (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len)
    (id r : Nat) (alloc : p.allocId = some id)
    (ok : tbLookupRootTag id (roots cm) = some r) :
    tbLookupMemTag a.aid (a.off.toNat+32) (a.tags cm) = some r := by
  cases st.resident with
  | inl empty => cases empty.2
  | inr backed =>
    let ⟨t,b,tid,find,live,_⟩ := backed
    let ⟨v,root,_⟩ := Search.Caller.root_tag (cm := cm) find live []
    rw [both st pg tid root alloc ok,tbLookupMemTag]
    dsimp only
    rw [nat_beq_refl,nat_beq_refl]
    rfl

theorem tokenTag (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len)
    (id r : Nat) (alloc : ptr.allocId = some id)
    (ok : tbLookupRootTag id (roots cm) = some r) :
    tbLookupMemTag a.owner (a.atOwner.toNat+8) (a.tags cm) = some r := by
  cases Search.Caller.resident_byte pg.image.data with
  | inl empty =>
    have lenZero := empty.2
    rw [Nat.mul_one] at lenZero
    have emptyBytes := pg.image.data.size.symm.trans lenZero
    have dec := pg.decoded
    cases raw with
    | nil => cases dec
    | cons _ _ => cases emptyBytes
  | inr backed =>
    let ⟨t,b,tid,find,live,_⟩ := backed
    let ⟨v,root,_⟩ := Search.Caller.root_tag (cm := cm) find live []
    rw [both st pg alloc ok tid root,tbLookupMemTag]
    dsimp only
    rw [Anneal.Generic.nat_beq_false_of_ne st.separate]
    change tbLookupMemTag a.owner (a.atOwner.toNat+8) [tokenStamp a.owner a.atOwner r] = _
    rw [tbLookupMemTag]
    dsimp only [tokenStamp]
    rw [nat_beq_refl,nat_beq_refl]
    rfl

theorem ready (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len)
    (pres : Preserve (a.opened cm) s) (self : Shared s (helperTy a.fixed) (.ptr a.self) x) :
    ∃ tag, Frame.Source (a.frame x y z) s ptr tag ∧ Located s.mem ptr := by
  have mem : s.mem = entryMemoryWithCaller cm :=
    pres.mem.trans (SharedBorrow.rooted_preserves cm).1
  cases st.resident with
  | inl empty => cases empty.2
  | inr backed =>
    let ⟨id,b,alloc,find,live,bound⟩ := backed
    let ⟨r,root,tag⟩ := Search.Caller.root_tag (cm := cm) find live (a.tags cm)
    refine ⟨.ptrTag (some r),⟨⟨?_,?_,st.check⟩,a.owner,a.atOwner,rfl,?_,?_,?_⟩,?_⟩
    · refine Shared.ptr (n := 24) rfl (.backed alloc rfl (pres.tags tag) ?_ bound)
      rw [mem]
      exact find
    · rw [mem]
      exact st.tokenOk
    · cases self with
      | ptr sz range =>
        have width : tbPointeeSize (helperTy a.fixed) none none = some 32 := by
          cases a.fixed <;> rfl
        rw [width] at sz
        cases sz
        exact range
    · rw [mem]
      exact st.field
    · rw [pres.stored]
      exact congrArg TbTagVal.ptrTag (tokenTag st pg id r alloc root)
    · rw [mem]
      exact st.located

end Site
end Removals.Plan
