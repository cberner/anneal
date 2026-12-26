-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetSource

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {s u : StateTb} {m : MemoryState} {id pos i j : Nat} {q : PtrVal} {ids : List Nat}
  {ty : MirTy} {v : Val} {tv : TbTagVal}

/-- A single aligned word in caller or stack memory. Loading also
checks provenance. This matters for untyped caller allocations where
the bytes happen to decode but still carry a pointer tag. -/
def Stored (m : MemoryState) (id pos : Nat) (ty : MirTy) (v : Val) :=
  ∃ a, SharedBorrow.InMemory m id pos 8 3 a ∧
    decodeValV2 .little ty ((a.bytes.drop pos).take 8) = .ok (some v) ∧
    tbValBytesProvOk ((a.bytes.drop pos).take 8) v ty = true

def Words (bs : List AllocByte) : Nat → List Nat → Prop
  | _, [] => True
  | off, k :: rest =>
    decodeValV2 .little unsigned ((bs.drop off).take 8) = .ok (some (usize k)) ∧
    tbValBytesProvOk ((bs.drop off).take 8) (usize k) unsigned = true ∧ Words bs (off+8) rest

/-- The removal list is a contiguous slice of little-endian `usize`
values on this 64-bit target, within Rust's signed allocation size limit.
The cursor counts consumed elements. -/
def Buffer (m : MemoryState) (q : PtrVal) (i : Nat) (ids : List Nat) :=
  (q.allocId = none ∧ ids = []) ∨
    ∃ id a, q.allocId = some id ∧
      SharedBorrow.InMemory m id (q.offsetBytes.toNat + i * 8) (ids.length * 8) 3 a ∧
      a.bytes.length < isizeMaxBytes ∧ Words a.bytes (q.offsetBytes.toNat + i * 8) ids

theorem Buffer.resident (buf : Buffer m q 0 ids) :
    Search.Caller.Resident m q (ids.length * 8) := by
  cases buf with
  | inl no => exact .inl ⟨no.1,by rw [no.2]; rfl⟩
  | inr some =>
    let ⟨id,a,alloc,base,_⟩ := some
    exact .inr ⟨id,a,alloc,base.find,base.live,base.bound⟩

theorem Buffer.grow (buf : Buffer s.mem q i ids) (g : Grows s u) : Buffer u.mem q i ids := by
  cases buf with
  | inl no => exact .inl no
  | inr some =>
    let ⟨id,a,alloc,base,data⟩ := some
    exact .inr ⟨id,a,alloc,g.inMemory base,data⟩

theorem Stored.grow (h : Stored s.mem id pos ty v) (g : Grows s u) :
    Stored u.mem id pos ty v := by
  let ⟨a,base,data⟩ := h
  exact ⟨a,g.inMemory base,data⟩

theorem Stored.load (h : Stored m id pos ty v) (layout : layoutOfTyV2 ty = some ⟨8,3⟩) :
    loadIndirectV2 m ty ⟨id,pos⟩ = .ok (some v) := by
  let ⟨a,base,data,_⟩ := h
  have read := readBytes_ok_of_alloc (place := ⟨id,pos⟩) (size := 8) base.find base.live
    (nat_ble_true base.bound) base.aligned
  unfold loadIndirectV2
  rw [layout]
  dsimp only
  rw [read]
  exact data

theorem Stored.prov (h : Stored m id pos ty v) :
    tbCheckMemProvOk m id pos 8 ty v = true := by
  let ⟨a,base,_,plain⟩ := h
  unfold tbCheckMemProvOk
  rw [base.find]
  exact plain

theorem Buffer.next (buf : Buffer m q i (j :: ids)) :
    ∃ ptr id, ptrAdvanceElem m 8 q i = .ok ptr ∧ q.allocId = some id ∧
      ptr.allocId = some id ∧ ptr.width = q.width ∧ Stored m id ptr.offsetBytes.toNat unsigned (usize j) ∧
      Buffer m q (i+1) ids := by
  cases buf with
  | inl no => cases no.2
  | inr some =>
    let ⟨id,a,alloc,base,small,words⟩ := some
    let start := q.offsetBytes.toNat + i * 8
    have bound : start + 8 + ids.length * 8 ≤ a.bytes.length := by
      have b : start + (ids.length+1) * 8 ≤ _ := base.bound
      rw [Nat.succ_mul,Nat.add_comm (ids.length * 8),← Nat.add_assoc] at b
      exact b
    have first : start + 8 ≤ a.bytes.length := Nat.le_trans (Nat.le_add_right _ _) bound
    have edge : start ≤ a.bytes.length := Nat.le_trans (Nat.le_add_right _ _) first
    have delta : i * 8 < isizeMaxBytes :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) edge) small
    have offset : start < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt edge (Nat.lt_trans small (by decide))
    have aligned : isAligned a (start + 8) 3 = true := by
      unfold isAligned
      rw [show Nat.mod (start + 8) (Nat.pow 2 3) = Nat.mod start (Nat.pow 2 3) from
        Nat.add_mul_mod_self_left start 8 1]
      exact base.aligned
    rw [Words] at words
    refine ⟨{q with offsetBytes := UInt64.ofNat start},id,?_,alloc,alloc,rfl,?_,?_⟩
    · change ptrAddInMem m 8 q i = _
      dsimp only [ptrAddInMem]
      rw [nat_blt_true delta]
      rw [alloc]
      dsimp only
      rw [base.find]
      dsimp only
      unfold start at edge
      rw [base.live,nat_ble_true edge]
      rfl
    · dsimp only
      rw [u64_toNat_ofNat_of_lt offset]
      exact ⟨a,⟨base.find,base.live,first,base.aligned⟩,words.1,words.2.1⟩
    · have shifted : q.offsetBytes.toNat + (i+1) * 8 = start + 8 := by
        rw [Nat.succ_mul,← Nat.add_assoc]
      refine .inr ⟨id,a,alloc,?_,small,?_⟩
      · rw [shifted]
        exact ⟨base.find,base.live,bound,aligned⟩
      · rw [shifted]
        exact words.2.2

end Removals
