-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanImage
public import PlanLocation

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

open Anneal.Redb.LeafField

variable {m : MemoryState} {aid target r : Nat} {off : UInt64} {ptr : PtrVal}

/-- A token has no visible pointers, regardless of the remaining
recursion depth or whether the enclosing reference was visited. -/
private theorem opaqueSeed (h : Located m ptr) (alloc : ptr.allocId = some target)
    (roots : List (AllocId × Nat)) (fuel : Nat) (visited : List (AllocId × Nat))
    (acc : List MemPtrTag) :
    tbSeedDecodedPointeeAt roots m fuel visited target ptr.offsetBytes.toNat token acc = acc := by
  let ⟨id,a,data,aid,find,decoded,_⟩ := h
  have eq := Option.some.inj (aid.symm.trans alloc)
  subst id
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [tbSeedDecodedPointeeAt,show layoutOfTyV2 token = some ⟨24,3⟩ from rfl,find]
    dsimp only
    rw [decoded]
    cases visited.any (fun x => Nat.beq x.1 target && Nat.beq x.2 ptr.offsetBytes.toNat) <;> rfl

abbrev tokenStamp (aid : Nat) (off : UInt64) (r : Nat) : MemPtrTag :=
  ⟨aid,off.toNat + 8,r⟩

theorem receiverSeed (fixed : Bool)
    (field : Field m aid off 1 8 tokenRef (.ptr ptr) 32) (h : Located m ptr)
    (roots : List (AllocId × Nat)) (fuel : Nat)
    (alloc : ptr.allocId = some target) (found : tbLookupRootTag target roots = some r) :
    tbSeedEntryValMemTags [] roots m (fuel+1) (argument aid off)
      (.ref .shared (helperTy fixed)) [] = [tokenStamp aid off r] := by
  let ⟨a,base,dec⟩ := helperDecode fixed field
  have setup : tbSeedEntryValMemTags [] roots m (fuel+1) (argument aid off)
      (.ref .shared (helperTy fixed)) [] =
      tbSeedDecodedPointeeAt roots m (fuel+1) [] aid off.toNat (helperTy fixed) [] := by
    cases fixed <;> rfl
  rw [setup,tbSeedDecodedPointeeAt,base.find]
  have lay : layoutOfTyV2 (helperTy fixed) = some ⟨32,3⟩ := by cases fixed <;> rfl
  rw [lay]
  dsimp only
  rw [dec]
  let nest := tbSeedDecodedPointeeAt roots m fuel [(aid,off.toNat)]
  have one : tbSeedPointeePtrTags roots nest aid (off.toNat+8) (.ptr ptr) tokenRef [] =
      [tokenStamp aid off r] := by
    rw [tbSeedPointeePtrTags,alloc]
    dsimp only
    rw [found]
    exact opaqueSeed h alloc roots fuel [(aid,off.toNat)] [tokenStamp aid off r]
  cases fixed <;> exact one

end Removals.Plan
