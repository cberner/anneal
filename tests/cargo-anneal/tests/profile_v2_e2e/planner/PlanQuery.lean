-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanLocation

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

/-- A fixed page size for this store instance. -/
abbrev pageAnswer (size : Nat) (_ : Query) := usize size
abbrev service (size : Nat) := observation body_7.identity tokenLayout (pageAnswer size)
abbrev contracts (size : Nat) := [service size]
abbrev frameMemory (s : StateTb) : CallerMemory := ⟨s.mem.allocations⟩

theorem select (size : Nat) : stubForV2 body_7 (contracts size) = some (service size) := by
  rfl

variable {s : StateTb} {ptr : PtrVal} {tag : TbTagVal} {size : Nat}

theorem refArgs (resident : Located s.mem ptr) (key : Ref s token (.ptr ptr) tag) :
    Valid s.mem [(tokenRef,.ptr ptr)] [tokenRef] [.ptr ptr] := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (checkValV2 (.ptr ptr) tokenRef && true) = true
    rw [key.check]
    rfl
  · have ref : refsValidInMemTb s.mem tokenRef (.ptr ptr) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := key.valid
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [ref]
    dsimp only [tbOwnerBorrowSpanList]
    rw [resident.borrow]
    rfl
  · let ⟨id,roots⟩ := resident.root
    have one : ownedRootsWithVTablesV2 [] s.mem tokenRef (.ptr ptr) =
        some [(false,some id,[])] := roots
    dsimp only [ownedTreeOkWithVTablesV2,ownedRootsListWithVTablesV2]
    rw [one]
    rfl
  · exact resident.spans

theorem input (resident : Located s.mem ptr) (key : Ref s token (.ptr ptr) tag)
    (mem : validCallerMemory (frameMemory s) = true) :
    ValidEntryArgsTb body_7 ⟨[.ptr ptr],frameMemory s⟩ := by
  have v := refArgs resident key
  let m := entryMemoryWithCaller (frameMemory s)
  have h : Located m ptr := resident
  refine ⟨mem,v.matching,v.refs,fun _ => h.spans,?_⟩
  change ownedTreeOkV2 m [tokenRef] [.ptr ptr] = true
  let ⟨id,roots⟩ := h.root
  dsimp only [ownedTreeOkV2,ownedRootsListV2]
  rw [roots]
  rfl

theorem output (mem : validCallerMemory (frameMemory s) = true) (small : size < Retained.limit) :
    ValidMirReturnValTb body_7 (usize size) (frameMemory s) := by
  exact ⟨valid small,mem,rfl,rfl,rfl,rfl⟩

end Removals.Plan
