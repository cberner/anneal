-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Captured
public import Anneal.MirWp.TbQueries
public import Anneal.MirWp.TbCalls
public import Anneal.MirWp.TbGetter

@[expose] public section

namespace SizeQuery

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState Anneal.MirWp.Queries Captured

abbrev tokenLayout : StructLayout := ⟨2961469070,16,3,[]⟩
abbrev token := MirTy.opaqueHandle tokenLayout
abbrev tokenRef := MirTy.ref .shared token
abbrev key (ptr : PtrVal) := Val.ptr ptr
abbrev sig := [tokenRef]
abbrev root : Link := ⟨1,none,none,[]⟩
abbrev answer (_ : Query) : Val := .scalar ⟨.isize,false,BitVec.ofNat 128 4096⟩
abbrev contracts := [observation body_1.identity tokenLayout answer]
noncomputable abbrev prog := entryProgForBody program 0

/-- Backing memory for a shared argument. An empty slice may dangle. -/
def Resident (m : MemoryState) (p : PtrVal) (size : Nat) : Prop :=
  (p.allocId = none ∧ size = 0) ∨
  ∃ aid a, p.allocId = some aid ∧ findAllocation aid m.allocations = some a ∧
    a.live = true ∧ p.offsetBytes.toNat + size ≤ a.bytes.length

noncomputable abbrev start (cm : CallerMemory) (tags : List MemPtrTag) :=
  { SharedBorrow.rooted cm with
    nextFrameId := 2
    tbState := SharedBorrow.entered (SharedBorrow.rooted cm).tbState.allocTrees
    memTags := tags }

variable {cm : CallerMemory} {tags : List MemPtrTag} {p : PtrVal} {aid : Nat} {a : Allocation}

theorem root_tag (find : findAllocation aid cm.allocations = some a) (live : a.live = true)
    (tags : List MemPtrTag) :
    ∃ r, tbLookupRootTag aid (start cm tags).allocRootTags = some r ∧ Tag (start cm tags) aid r := by
  let ⟨r,init⟩ := SharedBorrow.register (st := SharedBorrow.base cm) rfl find
  refine ⟨r,init.tagFound,a,r,[⟨r,none,[]⟩],?_,live,?_,.head _,?_,fun h => by cases h⟩
  · rw [show (start cm tags).mem = entryMemoryWithCaller cm from (SharedBorrow.rooted_preserves cm).1]
    exact find
  · exact ReadTree.initial init.treeFound
  · intro t h
    change t ∈ [r] at h
    cases h with
    | head => exact init.older
    | tail _ bad => cases bad

noncomputable abbrev stamped (s : StateTb) (p : PtrVal) :=
  tbStampValFromRoots s.allocRootTags (.ptr p)

theorem range {size : Nat} (h : Resident (entryMemoryWithCaller cm) p size)
    (tags : List MemPtrTag) :
    Range (start cm tags) p (stamped (start cm tags) p) size := by
  cases h with
  | inl h =>
    rw [h.2]
    exact .empty h.1
  | inr h =>
    let ⟨id,a,alloc,find,live,bound⟩ := h
    let ⟨r,ok,tag⟩ := root_tag (cm := cm) find live tags
    refine .backed alloc ?_ tag ?_ bound
    · unfold stamped
      rw [tbStampValFromRoots,alloc]
      dsimp only
      rw [ok]
      rfl
    · rw [show (start cm tags).mem = entryMemoryWithCaller cm from (SharedBorrow.rooted_preserves cm).1]
      exact find


theorem shape {args : List Val} (h : checkArgsMatchV2 args sig = true) :
    ∃ ptr, args = [key ptr] := by
  cases args with
  | nil => cases h
  | cons x xs =>
    have ok := bool_and_left h
    have tail := bool_and_right h
    cases xs with
    | cons _ _ => cases tail
    | nil =>
      cases x with
      | ptr ptr => exact ⟨ptr,rfl⟩
      | boxPtr _ l => cases l <;> cases ok
      | optionVal o => cases o <;> cases ok
      | _ => cases ok

theorem pointer {m : MemoryState}
    (ok : entryRefsValidTb {} m 1 sig [key p] [] = true) :
    refValidInMemTb m .shared token (key p) {} none [] = .ok () := by
  have main := bool_and_left (bool_and_left (bool_and_left ok))
  change (match refValidInMemTb m .shared token (key p) {} none [] with
    | .ok () => match tbEntryNestedRefsValid m tokenRef (key p) with
      | .ok () => true | .error _ => false
    | .error _ => false) = true at main
  cases eq : refValidInMemTb m .shared token (key p) {} none [] with
  | error _ => rw [eq] at main; cases main
  | ok _ => rfl

theorem backed {m : MemoryState}
    (ok : refValidInMemTb m .shared token (key p) {} none [] = .ok ()) :
    Resident m p 16 := by
  change refValidInMem m .shared token (.ptr p) = .ok () at ok
  dsimp only [refValidInMem, token] at ok
  rw [show layoutOfTyV2 (.opaqueHandle tokenLayout) = some ⟨16,3⟩ from rfl] at ok
  dsimp only at ok
  cases alloc : p.allocId with
  | none =>
    rw [alloc] at ok
    dsimp only at ok
    cases z : Nat.beq p.offsetBytes.toNat 0 <;> rw [z] at ok <;> cases ok
  | some id =>
    rw [alloc] at ok
    dsimp only at ok
    cases f : findAllocation id m.allocations with
    | none => rw [f] at ok; cases ok
    | some a =>
      rw [f] at ok
      dsimp only at ok
      cases live : a.live with
      | false => rw [live] at ok; cases ok
      | true =>
        cases bound : isInBounds a p.offsetBytes.toNat 16 with
        | false => rw [live,bound] at ok; cases ok
        | true => exact .inr ⟨id,a,alloc,f,live,Nat.le_of_ble_eq_true bound⟩

end SizeQuery
