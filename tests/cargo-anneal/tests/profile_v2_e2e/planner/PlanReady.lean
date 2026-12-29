-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSeed
public import PlanParams

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.Redb.LeafField Search.Caller

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {p q : PtrVal} {len l : UInt64}
  {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat} {n : Nat}

variable {s : StateTb} {tags : List MemPtrTag} {t w : TbTagVal}

theorem tailReady (h : Image (entryMemoryWithCaller cm) aid off fmt raw xs.length p len)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (buffer : Buffer (entryMemoryWithCaller cm) q 0 ids)
    (check : checkValV2 (.slicePtr q l) Retained.indexSlice = true)
    (refs : tbRefsValidList {} (entryMemoryWithCaller cm) 2 Kind.indices.types (args aid off q l)
      [] = true)
    (pres : Preserve (Search.Caller.start cm tags) s)
    (self : Shared s accessorStruct (argument aid off) t)
    (query : Shared s indicesTy (.slicePtr q l) w)
    (seeded : ∀ id r, p.allocId = some id →
      tbLookupRootTag id (SharedBorrow.rooted cm).allocRootTags = some r →
      tbLookupMemTag aid (off.toNat+32) tags = some r) :
    Ref s accessorStruct (argument aid off) t ∧ Ref s indicesTy (.slicePtr q l) w ∧
    Source s (argument aid off) fmt raw xs.length ∧ Buffer s.mem q 0 ids := by
  have mem : s.mem = entryMemoryWithCaller cm :=
    pres.mem.trans (SharedBorrow.rooted_preserves cm).1
  have right := bool_and_left (bool_and_left (bool_and_right refs))
  change (match refValidInMemTb (entryMemoryWithCaller cm) .shared indicesTy
      (.slicePtr q l) {} none [] with
    | .ok () => true | .error _ => false) = true at right
  have valid : refValidInMemTb s.mem .shared indicesTy (.slicePtr q l) {} none [] = .ok () := by
    rw [mem]
    cases eq : refValidInMemTb (entryMemoryWithCaller cm) .shared indicesTy
        (.slicePtr q l) {} none [] with
    | error k => rw [eq] at right; cases right
    | ok => rfl
  have source : Source s (argument aid off) fmt raw xs.length := by
    refine ⟨aid,off,p,len,rfl,by rw [mem]; exact h,?_,?_⟩
    · refine ⟨⟨p,len,rfl,by rw [mem]; exact h.data⟩,?_,h.check⟩
      have resident := resident_byte h.data
      refine Shared.slice (n := len.toNat * 1) rfl ?_
      cases resident with
      | inl empty =>
        rw [empty.2]
        exact .empty empty.1
      | inr backed =>
        let ⟨target,a,alloc,find,live,bound⟩ := backed
        let ⟨r,ok,tag⟩ := root_tag (cm := cm) find live tags
        refine .backed alloc ?_ (pres.tags tag) ?_ bound
        · unfold Search.pageTag
          rw [pres.stored]
          change tbExtractPtrTag? (.ptrTag (tbLookupMemTag aid (off.toNat+32) tags)) = _
          rw [seeded target r alloc ok]
          rfl
        · rw [mem]
          exact find
    · intro empty
      subst raw
      cases decoded
  exact ⟨source.ref self rfl,⟨query,valid,check⟩,source,by rw [mem]; exact buffer⟩

end Removals.Plan
