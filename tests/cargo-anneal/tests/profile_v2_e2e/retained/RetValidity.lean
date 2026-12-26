-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetEnvironment

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

open Anneal.MirSymExec.V2
open Anneal.MirWp.SharedBorrow (ifFalse)
open Anneal.MirSymExec.V2.ProgramExec (stackAlloc)

variable {a : Arguments} {base s : StateTb} {m : MemoryState} {child : TbTagVal}
  {bs : List AllocByte} {origin : StateTb} {fmt : Layout} {raw : Bytes} {n : Nat}
  {item : PtrVal} {j id : Nat}

abbrev mutEnv := MirTy.ref .mut closureTy
abbrev itemTy := MirTy.ref .shared unsigned
abbrev envArg (id : Nat) := Val.ptr (Exclusive.ptr id)

private theorem item_valid (alloc : item.allocId = some id)
    (h : Stored m id item.offsetBytes.toNat unsigned (usize j)) :
    refValidInMemTb m .shared unsigned (.ptr item) {} none [] = .ok () := by
  let ⟨b,base,decoded,_⟩ := h
  change refValidInMem m .shared unsigned (.ptr item) = _
  unfold refValidInMem
  dsimp only
  rw [ifFalse (show isKeyEnumReceiverV2 unsigned = false from rfl)]
  rw [ifFalse (show (!isSupportedV2PointeeTy unsigned &&
      !(isIteratorReceiverV2 unsigned || isOwnedDataTyV2 unsigned)) = false from rfl),
    show layoutOfTyV2 unsigned = some ⟨8,3⟩ from rfl]
  dsimp only
  rw [alloc]
  dsimp only
  rw [base.find]
  dsimp only
  rw [base.live,show isInBounds b item.offsetBytes.toNat 8 = true from nat_ble_true base.bound,
    base.aligned,ifFalse (show tyContainsUnsafeCellOrAtomic unsigned = false from rfl)]
  rw [show decodeValV2 profileV2TargetEndian unsigned
      ((b.bytes.drop item.offsetBytes.toNat).take 8) = _ from decoded]
  rfl

private theorem decode_env (size : bs.length = 8)
    (ptr : decodeValV2 .little accessor bs = .ok (some a.handle)) :
    decodeValV2 .little closureTy bs = .ok (some a.closure) := by
  have field : decodeStructFieldsV2 .little bs [0] [accessor] = .ok (some [a.handle]) := by
    rw [decodeStructFieldsV2,show layoutOfTyV2 accessor = some ⟨8,3⟩ from rfl]
    dsimp only
    rw [List.drop_zero,← size,ProgramExec.take_all,ptr]
    rfl
  change (if !Nat.beq bs.length 8 then Except.error FaultKind.unsupported else
    match decodeStructFieldsV2 .little bs [0] [accessor] with
    | .error k => .error k
    | .ok none => .ok none
    | .ok (some vs) => .ok (some (Val.tuple vs))) = _
  rw [size,field]
  rfl

theorem Snapshot.decode (h : Snapshot a base child bs s) (safe : Restorable a origin base)
    (size : bs.length = 8) :
    decodeValV2 .little closureTy bs = .ok (some a.closure) := by
  let ⟨b,mem,ok,_⟩ := h.word.1
  have got := mem.find
  rw [h.find safe] at got
  cases got
  change decodeValV2 .little accessor ((bs.drop 0).take 8) = _ at ok
  rw [List.drop_zero,← size,ProgramExec.take_all] at ok
  exact decode_env size ok

theorem Snapshot.valid (h : Snapshot a base child bs s) (safe : Restorable a origin base)
    (size : bs.length = 8) :
    refValidInMemTb s.mem .mut closureTy (envArg base.mem.nextAllocId) {} none [] = .ok () := by
  let id := base.mem.nextAllocId
  let b := stackAlloc base.mem envLayout bs true
  have checked : checkRefAllocTb s.mem id 0 8 (some 3) .mut = .ok b := by
    unfold checkRefAllocTb
    rw [h.find safe]
    dsimp only
    rw [show isInBounds b 0 8 = true from ProgramExec.stack_bounds base.mem envLayout bs size]
    rfl
  change (match checkRefAllocTb s.mem id 0 8 (some 3) .mut with
    | .error k => Except.error k
    | .ok x => tbDecodeOwnedValid s.mem true [id] closureTy ((x.bytes.drop 0).take 8)) = _
  rw [checked]
  change tbDecodeOwnedValid s.mem true [id] closureTy ((bs.drop 0).take 8) = _
  rw [List.drop_zero,← size,ProgramExec.take_all]
  unfold tbDecodeOwnedValid
  rw [show decodeValV2 profileV2TargetEndian closureTy bs = _ from h.decode safe size]
  rfl

theorem Snapshot.nested (h : Snapshot a base child bs s) (safe : Restorable a origin base)
    (size : bs.length = 8) (leafOk : Header s.mem a.handle n) :
    tbEntryNestedRefsValid s.mem mutEnv (envArg base.mem.nextAllocId) = .ok () := by
  let id := base.mem.nextAllocId
  have load : tbLoadRefPointee s.mem closureTy (envArg id) = .ok (some a.closure) := by
    change (match findAllocation id s.mem.allocations with
      | none => Except.error FaultKind.undefined
      | some x =>
        match decodeValV2 .little closureTy ((x.bytes.drop 0).take 8) with
        | .ok (some dv) => .ok (some dv)
        | .ok none => .error .undefined
        | .error k => .error k) = _
    rw [h.find safe]
    dsimp only [stackAlloc]
    rw [List.drop_zero,← size,ProgramExec.take_all,h.decode safe size]
  have inside : tbNestedRefsWalk s.mem true (tbNestedRefsValidAt s.mem 2)
      accessor a.handle = .ok () := by
    change (match refValidInMemTb s.mem .shared leaf a.handle {} none [] with
      | .error k => Except.error k
      | .ok () => tbEntryNestedRefsValid s.mem accessor a.handle) = _
    rw [leafOk.valid]
    exact leafOk.nested
  change (match tbLoadRefPointee s.mem closureTy (envArg id) with
    | .error k => Except.error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt s.mem 3 closureTy dv) = _
  rw [load]
  change (match tbNestedRefsWalk s.mem true (tbNestedRefsValidAt s.mem 2) accessor a.handle with
    | .error k => Except.error k | .ok () => .ok ()) = _
  rw [inside]

abbrev callbackArgs (env : Nat) (item : PtrVal) :=
  [(mutEnv,envArg env),(itemTy,Val.ptr item)]

abbrev callbackValues (env : Nat) (item : PtrVal) := [envArg env,Val.ptr item]

theorem Snapshot.args (h : Snapshot a base child bs s) (safe : Restorable a origin base)
    (size : bs.length = 8) (leafOk : Header s.mem a.handle n)
    (alloc : item.allocId = some id) (width : item.width = a.q.width)
    (different : base.mem.nextAllocId ≠ id)
    (data : Stored s.mem id item.offsetBytes.toNat unsigned (usize j)) :
    Valid s.mem (callbackArgs base.mem.nextAllocId item) [mutEnv,itemTy]
      (callbackValues base.mem.nextAllocId item) := by
  let env := base.mem.nextAllocId
  have first : refsValidInMemTb s.mem mutEnv (envArg env) (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] = .ok () := h.valid safe size
  have second : refsValidInMemTb s.mem itemTy (.ptr item) (lookupLocalFacts (1+1) [])
      (lookupPointeeSize (1+1) []) [] [] = .ok () := item_valid alloc data
  have nested := h.nested safe size leafOk
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · change (true && (IntWidth.beq item.width .isize && true)) = true
    rw [width,show IntWidth.beq a.q.width .isize = true from safe.ids.check]
    rfl
  · dsimp only [entryRefsValidTb,tbRefsValidList,callbackValues]
    rw [first,nested,second]
    rfl
  · cases item with
    | mk x off w =>
      change x = some id at alloc
      subst x
      rfl
  · cases item with
    | mk x off w =>
      change x = some id at alloc
      subst x
      change spansPairwiseDisjoint [(true,env,0,8),(false,id,off.toNat,8)] = true
      dsimp only [spansPairwiseDisjoint,spanDisjointWith,spanDisjoint]
      rw [no_beq different]
      rfl

end Removals
