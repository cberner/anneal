-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetIndex

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.Redb.LeafField Search.Caller

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {p q : PtrVal} {len l : UInt64}
  {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat} {n : Nat}

theorem tailParams (h : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (buffer : Buffer (entryMemoryWithCaller cm) q 0 ids) (size : ids.length = l.toNat)
    (tags : List MemPtrTag) :
    Params (Search.Caller.start cm tags) Kind.indices.types (args aid off q l)
      ((args aid off q l).map (tbStampValFromRoots (Search.Caller.start cm tags).allocRootTags)) := by
  let ⟨a,count⟩ := h.count
  have base : Resident (entryMemoryWithCaller cm) ⟨some aid,off,.isize⟩ 56 :=
    .inr ⟨aid,a,rfl,count.baseOk.find,count.baseOk.live,count.baseOk.bound⟩
  have resident := buffer.resident
  rw [size] at resident
  exact .shared (.ptr rfl (range base tags))
    (.shared (reference (n := l) (elem := unsigned) (lay := ⟨8,3⟩) rfl resident tags) .nil)

end Removals.Plan
