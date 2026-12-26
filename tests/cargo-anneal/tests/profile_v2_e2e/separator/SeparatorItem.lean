-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorStack
import RedbPredicate

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder (byteValue)
open Anneal.Redb.KeyOrder.Prefix (Cell one two three)

-- A thin reference and its borrow tag. At each level of &&&u8, a load
-- must recover the next reference's exact allocation, offset and tag.
structure Address where
  id : Nat
  off : UInt64
  loan : Nat

abbrev Address.ptr (a : Address) : PtrVal := ⟨some a.id, a.off, .isize⟩
abbrev Address.val (a : Address) := Val.ptr a.ptr
abbrev Address.tag (a : Address) := TbTagVal.ptrTag (some a.loan)

structure Address.Holds (a : Address) (s : StateTb) (ty : MirTy)
    (v : Val) (t : TbTagVal) : Prop where
  live : Shared s ty a.val a.tag
  cell : ∀ {u}, Grows s u → Cell u ty a.val v t

abbrev Address.Data (a : Address) (s : StateTb) (x : UInt8) :=
  a.Holds s byte (byteValue x) .none

variable {s u : StateTb} {ty : MirTy} {v : Val} {t : TbTagVal} {a : Address}

theorem Address.Holds.grow (h : a.Holds s ty v t) (g : Grows s u) : a.Holds u ty v t :=
  ⟨g.shared h.live, fun k => h.cell (g.trans k)⟩

theorem address_tag {id size : Nat} {off : UInt64}
    (live : Shared s ty (.ptr ⟨some id, off, .isize⟩) t)
    (len : tbPointeeSize ty none none = some (size + 1)) :
    ∃ tag, t = .ptrTag (some tag) := by
  cases live with
  | ptr eq range =>
    rw [len] at eq
    cases eq
    cases range with
    | backed _ parent =>
      cases t <;> cases parent
      exact ⟨_, rfl⟩

private theorem byte_at {a : Allocation} {id : Nat} {off : UInt64} {x : UInt8}
    (found : findAllocation id s.mem.allocations = some a)
    (live : a.live = true) (bound : off.toNat + 1 ≤ a.bytes.length)
    (data : (a.bytes.drop off.toNat).take 1 = [.init x none]) :
    Cell s byte (.ptr ⟨some id, off, .isize⟩) (byteValue x) .none := by
  refine .atPtr (size := 1) (align := 0) rfl rfl ?_ ?_ rfl
  · have load := readBytes_ok_of_alloc (m := s.mem) (place := ⟨id, off.toNat⟩)
      (size := 1) found live (nat_ble_true bound) (isAligned_zero a _)
    dsimp only at load
    rw [loadIndirectV2, show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
    dsimp only
    rw [load, data]
    exact (decodeByte x).1
  · rw [tbCheckMemProvOk, found]
    dsimp only
    rw [data]
    rfl

-- Take one byte of the *original* slice at i. Never perform arithmetic on
-- a dangling empty slice. The iterator adds i only after checking both ends.
theorem Key.At.item {k : Key} {i : Nat} {x : UInt8} {raw tail : List UInt8}
    (h : k.At s t raw) (next : raw.drop i = x :: tail) :
    ∃ u a, prefixItemTb s k.ptr t i = .ok (u, a.val, a.tag) ∧
      Stable s u ∧ Address.Data a u x := by
  have inside : i + 1 ≤ k.len.toNat := by
    rw [h.plain.size]
    cases Nat.lt_or_ge i raw.length with
    | inl lt => exact lt
    | inr le =>
      rw [List.drop_eq_nil_of_le le] at next
      cases next
  let ⟨_, size, _, backed⟩ :=
    sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem h.plain.valid)
  have existsId : ∃ id, k.ptr.allocId = some id := by
    have range := byte_range h.view.live
    generalize eq : k.len.toNat = n at range inside
    cases range with
    | empty => exact False.elim (Nat.not_succ_le_zero i inside)
    | backed alloc => exact ⟨_, alloc⟩
  let ⟨id, alloc⟩ := existsId
  let ⟨a, found, live, bound, _⟩ := backed id alloc
  let pos := k.ptr.offsetBytes.toNat + i
  let off := UInt64.ofNat pos
  have end_ : pos + 1 ≤ a.bytes.length := by
    unfold pos
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left inside _) bound
  have edge := Nat.le_trans (Nat.le_succ pos) end_
  have fit : off.toNat = pos :=
    toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt edge (h.limit id a alloc found))
  have width : k.ptr.width = .isize := by
    have ok : IntWidth.beq k.ptr.width .isize = true := h.view.check
    cases he : k.ptr.width <;> rw [he] at ok <;> first | rfl | cases ok
  let ptr : PtrVal := ⟨some id, off, .isize⟩
  have addr : ptrAdvanceElem s.mem 1 k.ptr i = .ok ptr := by
    change ptrAddInMem s.mem 1 k.ptr i = _
    dsimp only [ptrAddInMem]
    rw [Nat.mul_one, nat_blt_true (Nat.lt_trans inside size), alloc]
    dsimp only
    rw [found]
    dsimp only
    rw [live, nat_ble_true edge]
    change Except.ok (PtrVal.mk (some id) off k.ptr.width) = _
    rw [width]
  have oneByte : Range s ptr t 1 := by
    have range := byte_range h.view.live
    generalize eq : k.len.toNat = n at range inside
    cases range with
    | empty => exact False.elim (Nat.not_succ_le_zero i inside)
    | backed atId parent tag =>
      rw [alloc] at atId
      cases atId
      exact .backed rfl parent tag found (by change off.toNat + 1 ≤ _; rw [fit]; exact end_)
  have data : (a.bytes.drop off.toNat).take 1 = [.init x none] := by
    rw [fit, ← SharedBorrow.subfield (base := k.ptr.offsetBytes.toNat) inside,
      h.plain.contents id a alloc found, ← List.map_drop, next]
    rfl
  have access : Shared s byte (.ptr ptr) t := .ptr rfl oneByte
  let ⟨u, r, step, keep, loan⟩ := access.share
  let ⟨tag, same⟩ := address_tag (size := 0) loan rfl
  subst r
  refine ⟨u, ⟨id, off, tag⟩, ?_, keep, loan, ?_⟩
  · unfold prefixItemTb
    rw [addr]
    dsimp only
    rw [step]
  · intro z g
    have full := (Grows.ofPreserve keep.toPreserve).trans g
    exact byte_at (full.find found) live (by rw [fit]; exact end_) data

end Separator
