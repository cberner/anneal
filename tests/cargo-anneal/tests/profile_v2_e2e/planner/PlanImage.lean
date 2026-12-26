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

open Anneal.MirWp.V2Memory.Internal Anneal.Redb.LeafField

abbrev helperTy (fixed : Bool) := if fixed then ty_17 else ty_9
abbrev lanes (fixed : Bool) : List MirTy :=
  if fixed then [ty_11,tokenRef,ty_12,ty_13,ty_14,ty_15,ty_16]
  else [ty_3,tokenRef,ty_4,ty_5,ty_6,ty_7,ty_8]

abbrev helperResult (ptr : PtrVal) : List Val :=
  [.tuple [], .ptr ptr, .tuple [], .tuple [], .tuple [], .tuple [], .tuple []]

abbrev helperOffsets := [0,8,16,24,32,32,32]

private theorem prepend {bs : List AllocByte} {os : List Nat} {tys : List MirTy}
    {vs : List Val} {d size align : Nat} {ty : MirTy} {v : Val}
    (lay : layoutOfTyV2 ty = some ⟨size,align⟩)
    (dec : decodeValV2 .little ty ((bs.drop d).take size) = .ok (some v))
    (tail : decodeStructFieldsV2 .little bs os tys = .ok (some vs)) :
    decodeStructFieldsV2 .little bs (d::os) (ty::tys) = .ok (some (v::vs)) := by
  rw [decodeStructFieldsV2,lay]
  dsimp only
  rw [dec,tail]

private theorem skip {bs : List AllocByte} {os : List Nat} {tys : List MirTy}
    {vs : List Val} {d width align id : Nat}
    (lay : layoutOfTyV2 (.struct_ ⟨id,width,align,[]⟩ []) = some ⟨width,align⟩)
    (limit : d + width ≤ 32) (sz : bs.length = 32)
    (tail : decodeStructFieldsV2 .little bs os tys = .ok (some vs)) :
    decodeStructFieldsV2 .little bs (d::os) (.struct_ ⟨id,width,align,[]⟩ []::tys) =
      .ok (some (.tuple []::vs)) := by
  refine prepend lay ?_ tail
  have len := list_drop_take_len d width bs (by rw [sz]; exact limit)
  rw [decodeValV2,lay]
  dsimp only
  rw [len,nat_beq_refl]
  rfl

private theorem unpack {bs : List AllocByte} {ptr : PtrVal} (fixed : Bool)
    (sz : bs.length = 32)
    (tokenOk : decodeValV2 .little tokenRef ((bs.drop 8).take 8) = .ok (some (.ptr ptr))) :
    decodeStructFieldsV2 .little bs helperOffsets (lanes fixed) = .ok (some (helperResult ptr)) := by
  cases fixed <;>
    exact skip rfl (by decide) sz (prepend rfl tokenOk (skip rfl (by decide) sz
      (skip rfl (by decide) sz (skip rfl (by decide) sz (skip rfl (by decide) sz
        (skip rfl (by decide) sz rfl))))))

variable {m : MemoryState} {aid : Nat} {off : UInt64} {ptr : PtrVal}

/-- Decoding the receiver needs the single live reference and no
assumptions about the contents of its unobservable fields. -/
theorem helperDecode (fixed : Bool)
    (field : Field m aid off 1 8 tokenRef (.ptr ptr) 32) :
    ∃ a, SharedBorrow.InMemory m aid off.toNat 32 3 a ∧
      decodeValV2 profileV2TargetEndian (helperTy fixed) ((a.bytes.drop off.toNat).take 32) =
        .ok (some (.tuple (helperResult ptr))) := by
  let ⟨a,base,_,decoded,_⟩ := field.backing
  let bs := (a.bytes.drop off.toNat).take 32
  have sz : bs.length = 32 := list_drop_take_len off.toNat 32 a.bytes base.bound
  have tokenOk : decodeValV2 .little tokenRef ((bs.drop 8).take 8) =
      .ok (some (.ptr ptr)) := by
    unfold bs
    rw [SharedBorrow.subfield (show 8 + 8 ≤ 32 from by decide)]
    exact decoded
  have dec := unpack fixed sz tokenOk
  refine ⟨a,base,?_⟩
  have eq : decodeValV2 profileV2TargetEndian (helperTy fixed) bs =
      (if !Nat.beq bs.length 32 then Except.error FaultKind.unsupported
       else match decodeStructFieldsV2 .little bs helperOffsets (lanes fixed) with
       | .error k => .error k
       | .ok none => .ok none
       | .ok (some vs) => .ok (some (Val.tuple vs))) := by
    cases fixed <;> rfl
  rw [eq,sz,dec]
  rfl

end Removals.Plan
