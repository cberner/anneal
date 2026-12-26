-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanAccess
public import Anneal.MirWp.TbQueries

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

/-- A page allocator lives in a real allocation. The bytes of the
model token are opaque, with no nested reference or heap buffer. -/
def Located (m : MemoryState) (ptr : PtrVal) : Prop :=
  ∃ id a data, ptr.allocId = some id ∧ findAllocation id m.allocations = some a ∧
    decodeValV2 profileV2TargetEndian token ((a.bytes.drop ptr.offsetBytes.toNat).take 24) =
      .ok (some (.bytes data)) ∧ checkValV2 (.bytes data) token = true

namespace Located

variable {m : MemoryState} {ptr : PtrVal}

theorem borrow (h : Located m ptr) :
    tbOwnerBorrowSpans m tokenRef (.ptr ptr) = .ok [] := by
  let ⟨id,a,data,aid,found,bytes,_⟩ := h
  have loaded : tbLoadRefPointee m token (.ptr ptr) = .ok (some (.bytes data)) := by
    unfold tbLoadRefPointee
    rw [show layoutOfTyV2 token = some ⟨24,3⟩ from rfl]
    dsimp only
    rw [aid]
    dsimp only
    rw [found]
    dsimp only
    rw [bytes]
  dsimp only [tokenRef,tbOwnerBorrowSpans]
  rw [loaded]
  rfl

theorem root (h : Located m ptr) :
    ∃ id, ownedRootsV2 m tokenRef (.ptr ptr) = some [(false,some id,[])] := by
  let ⟨id,a,data,aid,found,bytes,ok⟩ := h
  have foot : ownedFootprintV2 m false [] token (.bytes data) = some [] := by
    change (match (if checkValV2 (.bytes data) token then
          Except.ok ([] : List AllocId) else Except.error FaultKind.undefined) with
      | .ok fp => some fp
      | .error _ => none) = _
    rw [ok]
    rfl
  refine ⟨id,?_⟩
  unfold ownedRootsV2
  dsimp only [tokenRef]
  rw [show layoutOfTyV2 token = some ⟨24,3⟩ from rfl]
  rw [aid]
  dsimp only
  rw [found]
  dsimp only
  rw [bytes]
  dsimp only
  rw [show Mutability.beq .shared .mut = false from rfl, foot]
  rfl

theorem nested (h : Located m ptr) :
    nestedOwnedAccessSpans m tokenRef (.ptr ptr) = [] := by
  let ⟨id,a,data,aid,found,bytes,_⟩ := h
  unfold nestedOwnedAccessSpans
  dsimp only [nestedOwnedSpansAtV2,nestedOwnedWalkSpansV2,tokenRef,nestedOwnedRefSpansV2]
  rw [show layoutOfTyV2 token = some ⟨24,3⟩ from rfl, aid]
  dsimp only
  rw [found]
  dsimp only
  rw [bytes]
  rfl

theorem spans (h : Located m ptr) :
    spansPairwiseDisjoint
      (tbEntryValueSpans { localFacts := [] } m 1 [tokenRef] [.ptr ptr] []) = true := by
  let ⟨id,_,_,aid,_⟩ := h
  have access : valueAccessSpansWithVTables [] m tokenRef (.ptr ptr) =
      refAccessSpans tokenRef (.ptr ptr) := by
    change nestedOwnedAccessSpans m tokenRef (.ptr ptr) ++ _ = _
    rw [h.nested]
    rfl
  dsimp only [tbEntryValueSpans]
  rw [h.borrow,access]
  dsimp only [refAccessSpans,tokenRef]
  rw [aid]
  rfl

end Located
end Removals.Plan
