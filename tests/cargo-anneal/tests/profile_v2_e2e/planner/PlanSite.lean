-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanTokenTags
public import PlanReady

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

open Anneal.Redb.LeafField

/-- The three original MIR arguments to a deletion plan. Distinct
receiver and accessor allocations are a sufficient separation condition.
The leaf data and the index buffer may overlap. -/
structure Site where
  fixed : Bool
  owner : Nat
  atOwner : UInt64
  aid : Nat
  off : UInt64
  q : PtrVal
  l : UInt64

namespace Site

abbrev self (a : Site) : PtrVal := ⟨some a.owner,a.atOwner,.isize⟩
abbrev acc (a : Site) : PtrVal := ⟨some a.aid,a.off,.isize⟩
abbrev frame (a : Site) (x y z : TbTagVal) : Frame :=
  ⟨a.fixed,⟨1,none,none,[]⟩,a.self,a.acc,a.q,a.l,x,y,z⟩

abbrev id (a : Site) := if a.fixed then 2 else 1
abbrev method (a : Site) := if a.fixed then body_2 else body_1
abbrev prog (a : Site) := { program with entryDefId := a.id }
abbrev values (a : Site) := Val.ptr a.self :: Search.Caller.args a.aid a.off a.q a.l
abbrev types (a : Site) :=
  MirTy.ref .shared (helperTy a.fixed) :: Search.Caller.Kind.indices.types
abbrev request (a : Site) (cm : CallerMemory) : Query := ⟨a.values,cm⟩

noncomputable abbrev tags (a : Site) (cm : CallerMemory) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    a.types a.values [] []

noncomputable abbrev opened (a : Site) (cm : CallerMemory) :=
  Search.Caller.start cm (a.tags cm)

noncomputable abbrev stamped (a : Site) (cm : CallerMemory) :=
  a.values.map (tbStampValFromRoots (a.opened cm).allocRootTags)

/-- The leaf image and all selected indices are original caller data,
not assertions about the execution of the deletion planner. -/
structure Pages (a : Site) (cm : CallerMemory) (fmt : Layout)
    (raw : Bytes) (xs : List Entry) (ids : List Nat) (p : PtrVal) (len : UInt64) : Prop where
  image : Search.Caller.Image (entryMemoryWithCaller cm) a.aid a.off fmt raw xs.length p len
  decoded : decodePage fmt raw = some (.leaf xs)
  buffer : Buffer (entryMemoryWithCaller cm) a.q 0 ids
  size : ids.length = a.l.toNat

structure Store (a : Site) (cm : CallerMemory) (ptr : PtrVal) : Prop where
  separate : a.aid ≠ a.owner
  field : Field (entryMemoryWithCaller cm) a.owner a.atOwner 1 8 tokenRef (.ptr ptr) 32
  resident : Search.Caller.Resident (entryMemoryWithCaller cm) ptr 24
  located : Located (entryMemoryWithCaller cm) ptr
  tokenOk : refValidInMemTb (entryMemoryWithCaller cm) .shared token (.ptr ptr)
    { isFreeze := true } none [] = .ok ()
  check : checkValV2 (.ptr ptr) tokenRef = true

variable {a : Site} {cm : CallerMemory} {fmt : Layout} {raw : Bytes} {xs : List Entry}
    {ids : List Nat} {p ptr : PtrVal} {len : UInt64}

theorem Store.helper (st : Store a cm ptr) :
    Shared (a.opened cm) (helperTy a.fixed) (.ptr a.self)
      (tbStampValFromRoots (a.opened cm).allocRootTags (.ptr a.self)) := by
  let ⟨alloc,base,_⟩ := st.field.backing
  have loc : Search.Caller.Resident (entryMemoryWithCaller cm) a.self 32 :=
    .inr ⟨a.owner,alloc,rfl,base.find,base.live,base.bound⟩
  have sz : tbPointeeSize (helperTy a.fixed) none none = some 32 := by
    cases eq : a.fixed <;> rfl
  exact .ptr sz (Search.Caller.range loc (a.tags cm))

theorem retag (st : Store a cm ptr) (pg : Pages a cm fmt raw xs ids p len) :
    ∃ s x y z, tbRetagParamsLoop { localFacts := [] } (a.opened cm) (some 1) 1 a.types a.values
        (a.stamped cm) [] = .ok (s,[x,y,z]) ∧ Preserve (a.opened cm) s ∧ Top s 1 [] ∧
      Shared s (helperTy a.fixed) (.ptr a.self) x ∧ Shared s accessorStruct (.ptr a.acc) y ∧
      Shared s indicesTy (.slicePtr a.q a.l) z := by
  have top : Top (a.opened cm) 1 [] :=
    ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  have params : Params (a.opened cm) a.types a.values (a.stamped cm) :=
    .shared st.helper (tailParams pg.image pg.buffer pg.size (a.tags cm))
  let ⟨s,ts,step,pres,frame,ready⟩ := Params.retag top params 1
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ x _ _ _ helper tail =>
    cases tail with
    | plain bad _ => cases bad
    | @shared _ _ y _ _ _ leaf last =>
      cases last with
      | plain bad _ => cases bad
      | @shared _ _ z _ _ _ query rest =>
        cases rest
        exact ⟨s,x,y,z,step,pres,frame,helper,leaf,query⟩

end Site
end Removals.Plan
