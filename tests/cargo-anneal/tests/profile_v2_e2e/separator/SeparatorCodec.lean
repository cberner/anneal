-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorItem
import Anneal.MirSymExec.V2.MemLawsCodec

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (one two)
open Anneal.MirSymExec.V2 (decodeValV2_encodeValV2_ptr)

-- Both fields of Zip's pair and each borrowed local are thin pointers.
-- Their bytes store the offset and carry the allocation as provenance.
noncomputable abbrev Address.raw (a : Address) :=
  (encodeUInt .little 8 a.off.toNat).map (fun x => AllocByte.init x (some a.id))

theorem Address.decode (a : Address) {ty : MirTy} (kind : ty = one ∨ ty = two) :
    decodeValV2 .little ty a.raw = .ok (some a.val) := by
  have round (pt : MirTy) (sized : isUnsizedTy pt = false)
      (format : MirTy.beq pt .fmtFormatter = false)
      (written : encodeValV2 .little (.ref .shared pt) a.val = .ok a.raw) :
      decodeValV2 .little (.ref .shared pt) a.raw = .ok (some a.val) := by
    let ⟨bs, enc, _, dec⟩ := decodeValV2_encodeValV2_ptr (p := a.ptr)
      (isRef := true) (mutab := .shared) sized rfl format
    have eq : Except.ok (ε := FaultKind) bs = .ok a.raw := enc.symm.trans written
    cases eq
    exact dec
  cases kind with
  | inl eq => subst ty; exact round byte rfl rfl rfl
  | inr eq => subst ty; exact round one rfl rfl rfl

inductive Local where
  | pair (left right : Address)
  | field (ptr : Address)

namespace Local

abbrev ty : Local → MirTy
  | .pair _ _ => ByteMir.ty_7
  | .field _ => two

abbrev val : Local → Val
  | .pair x y => .tuple [x.val, y.val]
  | .field p => p.val

abbrev tags : Local → TbTagVal
  | .pair x y => .seq [x.tag, y.tag]
  | .field p => p.tag

abbrev layout : Local → LayoutData
  | .pair _ _ => ⟨16, 3⟩
  | .field _ => ⟨8, 3⟩

noncomputable abbrev raw : Local → List AllocByte
  | .pair x y => x.raw ++ y.raw
  | .field p => p.raw

theorem size (v : Local) : v.raw.length = v.layout.size := by cases v <;> rfl
theorem shape (v : Local) : layoutOfTyV2 v.ty = some v.layout := by cases v <;> rfl
theorem positive (v : Local) : 0 < v.layout.size := by cases v <;> exact Nat.zero_lt_succ _

theorem encode (v : Local) : encodeValV2 .little v.ty v.val = .ok v.raw := by
  cases v <;> rfl

theorem decode (v : Local) : decodeValV2 .little v.ty v.raw = .ok (some v.val) := by
  cases v with
  | field p => exact p.decode (.inr rfl)
  | pair x y =>
    let bs := x.raw ++ y.raw
    have fields : decodeStructFieldsV2 .little bs [0, 8] [one, one] =
        .ok (some [x.val, y.val]) :=
      Caller.prepend rfl (x.decode (.inl rfl))
        (Caller.prepend rfl (y.decode (.inl rfl)) rfl)
    change (match decodeStructFieldsV2 .little bs [0, 8] [one, one] with
      | .error k => Except.error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
    rw [fields]

abbrev pointer (id : Nat) := Val.ptr ⟨some id, 0, .isize⟩

theorem valid (v : Local) {m : MemoryState} {id : Nat} {a : Allocation}
    (find : findAllocation id m.allocations = some a) (live : a.live = true)
    (data : a.bytes = v.raw) (align : a.alignLog2 = 3) :
    refValidInMemTb m .shared v.ty (pointer id) {} none [] = .ok () := by
  have ok : checkRefAllocTb m id 0 v.layout.size (some 3) .shared = .ok a := by
    unfold checkRefAllocTb
    rw [find]
    have bounds : isInBounds a 0 v.layout.size = true := by
      unfold isInBounds
      rw [data]
      cases v <;> rfl
    have aligned : isAligned a 0 3 = true := by
      unfold isAligned
      rw [align]
      rfl
    dsimp only
    rw [live, bounds, aligned]
    cases v <;> rfl
  have test : refValidInMemTb m .shared v.ty (pointer id) {} none [] =
      (match checkRefAllocTb m id 0 v.layout.size (some 3) .shared with
      | .error k => Except.error k
      | .ok obj => tbDecodeOwnedValid m false [id] v.ty
          ((obj.bytes.drop 0).take v.layout.size)) := by
    cases v <;> rfl
  rw [test, ok]
  dsimp only
  rw [data, show (v.raw.drop 0).take v.layout.size = v.raw from by cases v <;> rfl]
  unfold tbDecodeOwnedValid
  rw [show profileV2TargetEndian = .little from rfl, v.decode]
  cases v <;> rfl

end Local

end Separator
