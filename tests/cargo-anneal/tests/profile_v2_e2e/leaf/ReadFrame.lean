-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase
public import Anneal.MirWp.TbPromoteFrame

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

namespace Caller

/-- Backing memory for a shared argument. An empty slice may dangle. -/
def Resident (m : MemoryState) (p : PtrVal) (size : Nat) : Prop :=
  (p.allocId = none ∧ size = 0) ∨
  ∃ aid a, p.allocId = some aid ∧ findAllocation aid m.allocations = some a ∧
    a.live = true ∧ p.offsetBytes.toNat + size ≤ a.bytes.length

theorem resident_byte {m : MemoryState} {p : PtrVal} {n : UInt64} {raw : Bytes}
    (plain : PlainSlice m (p,n) raw) : Resident m p (n.toNat * 1) := by
  rw [Nat.mul_one]
  let ⟨_,_,empty,backed⟩ := sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem plain.valid)
  cases eq : p.allocId with
  | none => exact .inl ⟨eq,(empty eq).2⟩
  | some aid =>
    let ⟨a,found,live,bound,_⟩ := backed aid eq
    exact .inr ⟨aid,a,eq,found,live,bound⟩

end Caller

/-- Original allocations retain their bytes and tags across stack activity.
A temporary slot may have been added and then deallocated. -/
structure Grows (s u : StateTb) : Prop where
  find : ∀ {id a}, findAllocation id s.mem.allocations = some a →
    findAllocation id u.mem.allocations = some a
  tags : ∀ {id t child}, Tag s id t child → Tag u id t child
  stored : ∀ {id a}, findAllocation id s.mem.allocations = some a →
    ∀ off, tbLookupMemTag id off u.memTags = tbLookupMemTag id off s.memTags
  roots : ∀ {id r}, Rooted s id r → Rooted u id r

variable {s u : StateTb} {id n size : Nat} {off : UInt64} {v : Val} {ty : MirTy}
    {p : PtrVal} {a : Allocation} {t : TbTagVal} {raw : Bytes} {fmt : Layout} {len : UInt64}

theorem _root_.Anneal.MirWp.ReadState.Range.grow (h : Range s p t size)
    (g : Grows s u) : Range u p t size := by
  cases h with
  | empty none => exact .empty none
  | backed alloc parent tag find bound =>
    exact .backed alloc parent (g.tags tag) (g.find find) bound

theorem _root_.Anneal.MirWp.ReadState.Shared.grow (h : Shared s ty v t)
    (g : Grows s u) : Shared u ty v t := by
  cases h with
  | ptr size range => exact .ptr size (range.grow g)
  | slice size range => exact .slice size (range.grow g)

theorem Grows.inMemory (g : Grows s u) {pos align : Nat}
    (h : SharedBorrow.InMemory s.mem id pos size align a) :
    SharedBorrow.InMemory u.mem id pos size align a :=
  ⟨g.find h.find,h.live,h.bound,h.aligned⟩

theorem Grows.rawCheck (g : Grows s u) {stride align : Nat}
    (resident : Caller.Resident s.mem p (len.toNat * stride)) :
    sliceFromRawPartsCheck u.mem false stride align p len =
      sliceFromRawPartsCheck s.mem false stride align p len := by
  have eq : sliceRefRawCheck u.mem false stride align p len =
      sliceRefRawCheck s.mem false stride align p len := by
    unfold sliceRefRawCheck
    cases resident with
    | inl empty => rw [empty.1]
    | inr yes =>
      let ⟨aid,_,ptr,found,_⟩ := yes
      rw [ptr]
      dsimp only
      rw [g.find found,found]
  unfold sliceFromRawPartsCheck
  rw [eq]

theorem Grows.backed (g : Grows s u) (resident : Caller.Resident s.mem p size)
    (ptr : p.allocId = some id) (found : findAllocation id u.mem.allocations = some a) :
    findAllocation id s.mem.allocations = some a := by
  cases resident with
  | inl empty => rw [empty.1] at ptr; cases ptr
  | inr yes =>
    let ⟨i,b,same,old,_⟩ := yes
    rw [ptr] at same
    cases same
    rw [g.find old] at found
    cases found
    exact old

theorem Grows.sliceData (g : Grows s u) (data : PlainSlice s.mem (p,len) raw) :
    PlainSlice u.mem (p,len) raw := by
  have resident := Caller.resident_byte data
  refine ⟨?_,data.size,?_⟩
  · change (match sliceFromRawPartsCheck u.mem false 1 0 p len with
      | .error k => Except.error k
      | .ok _ => .ok ()) = .ok ()
    rw [g.rawCheck resident]
    exact data.valid
  · intro aid alloc ptr found
    exact data.contents aid alloc ptr (g.backed resident ptr found)

theorem Grows.sizeBound (g : Grows s u) (data : PlainSlice s.mem (p,len) raw)
    (h : LimitedAt s.mem p) : LimitedAt u.mem p :=
  fun aid alloc ptr found =>
    h aid alloc ptr (g.backed (Caller.resident_byte data) ptr found)

theorem View.grow (h : View s v t raw) (g : Grows s u) : View u v t raw := by
  let ⟨q,l,shape,data⟩ := h.data
  exact ⟨⟨q,l,shape,g.sliceData data⟩,h.live.grow g,h.check⟩

end Search
