-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchWidth
public import ReadRoots
public import PageBits

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field)
open Anneal.Redb.KeyOrder

/-- A borrowed BranchAccessor points to a borrowed PageImpl. The Arc in
that page points to a dynamically sized ArcInner. All three references
may be at nonzero offsets into the caller's allocations. -/
structure Placement where
  aid : Nat
  off : UInt64
  pid : Nat
  pos : UInt64
  pageCode : Nat
  inner : Nat
  start : UInt64
  len : UInt64

namespace Placement

abbrev accessor (d : Placement) := argument d.aid d.off
abbrev page (d : Placement) := argument d.pid d.pos
abbrev ptr (d : Placement) := address d.inner d.start
abbrev contents (d : Placement) (w : Option Nat) (n : Nat) : Val :=
  .tuple [d.page,usize n,optWidth w]
abbrev object (d : Placement) : Val :=
  .tuple [handle d.ptr d.len,code d.pageCode]

def Separate (d : Placement) : Prop :=
  d.aid ≠ d.pid ∨ d.off.toNat + 32 ≤ d.pos.toNat ∨ d.pos.toNat + 32 ≤ d.off.toNat

end Placement

/-- The physical state read by the traversal. The accessor and PageImpl
are separate 32-byte objects. No separation is required between the
query and the page slice. The two counters, initialized payload and
trailing alignment padding are checked by the ordinary Arc predicate. -/
structure Image (m : MemoryState) (d : Placement) (w : Option Nat) (n : Nat)
    (raw : Bytes) : Prop where
  separate : d.Separate
  key : Field m d.aid d.off 0 16 widthTy (optWidth w) 32
  page : Field m d.aid d.off 2 8 pageRef d.page 32
  count : Field m d.aid d.off 3 8 uint (usize n) 32
  widthFit : ∀ x, w = some x → Fits x
  countFit : n ≤ 65535
  arc : Field m d.pid d.pos 0 16 ty_0 (handle d.ptr d.len) 32
  object : ∃ a, SharedBorrow.InMemory m d.pid d.pos.toNat 32 3 a ∧
    decodeValV2 .little ty_2 ((a.bytes.drop d.pos.toNat).take 32) = .ok (some d.object) ∧
    anyByteHasProv ((((a.bytes.drop d.pos.toNat).take 32).drop 8).take 8) = false
  valid : tbByteArcValid m d.ptr d.len = true
  backing : ∃ a, findAllocation d.inner m.allocations = some a ∧ a.live = true ∧
    Fits a.bytes.length ∧ d.start.toNat + tbByteArcSize d.len ≤ a.bytes.length
  plain : PlainSlice m (advance d.ptr 16,d.len) raw
  check : checkValV2 (data d.ptr d.len) slice = true

namespace Image

variable {m : MemoryState} {d : Placement} {w : Option Nat} {n : Nat} {raw : Bytes}

theorem decode (h : Image m d w n raw) :
    ∃ a, SharedBorrow.InMemory m d.aid d.off.toNat 32 3 a ∧
      decodeValV2 .little ty_4 ((a.bytes.drop d.off.toNat).take 32) =
        .ok (some (d.contents w n)) := by
  let ⟨a,base,_⟩ := h.count.backing
  let bs := (a.bytes.drop d.off.toNat).take 32
  have size : bs.length = 32 := list_drop_take_len d.off.toNat 32 a.bytes base.bound
  have dec : decodeStructFieldsV2 .little bs [16,24,0] [pageRef,uint,widthTy] =
      .ok (some [d.page,usize n,optWidth w]) :=
    Caller.prepend h.page.layout (Caller.lane base h.page)
      (Caller.prepend h.count.layout (Caller.lane base h.count)
        (Caller.prepend h.key.layout (Caller.lane base h.key) rfl))
  refine ⟨a,base,?_⟩
  change (if !Nat.beq bs.length 32 then Except.error FaultKind.unsupported
    else match decodeStructFieldsV2 .little bs [16,24,0] [pageRef,uint,widthTy] with
      | .error k => .error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
  rw [size,dec]
  rfl

theorem widths (h : Image m d w n raw) : Widths m d.accessor w :=
  ⟨d.aid,d.off,rfl,h.key,h.widthFit⟩

private theorem checked {id : Nat} {off : UInt64} {a : Allocation}
    (h : SharedBorrow.InMemory m id off.toNat 32 3 a) :
    checkRefAllocTb m id off.toNat 32 (some 3) .shared = .ok a := by
  unfold checkRefAllocTb
  rw [h.find]
  dsimp only
  have bound : isInBounds a off.toNat 32 = true := nat_ble_true h.bound
  rw [h.live,bound,h.aligned]
  rfl

theorem accessor_valid (h : Image m d w n raw) :
    refValidInMemTb m .shared ty_4 d.accessor {} none [] = .ok () := by
  let ⟨a,base,dec⟩ := h.decode
  change (match checkRefAllocTb m d.aid d.off.toNat 32 (some 3) .shared with
    | .error k => Except.error k
    | .ok b => tbDecodeOwnedValid m false [d.aid] ty_4
        ((b.bytes.drop d.off.toNat).take 32)) = .ok ()
  rw [checked base]
  dsimp only [tbDecodeOwnedValid]
  rw [show profileV2TargetEndian = .little from rfl,dec]
  unfold Placement.contents
  cases w <;> rfl

theorem page_valid (h : Image m d w n raw) :
    refValidInMemTb m .shared ty_2 d.page {} none [] = .ok () := by
  let ⟨a,base,dec,metadata⟩ := h.object
  change (match checkRefAllocTb m d.pid d.pos.toNat 32 (some 3) .shared with
    | .error k => Except.error k
    | .ok b => tbDecodeOwnedValid m false [d.pid] ty_2
        ((b.bytes.drop d.pos.toNat).take 32)) = .ok ()
  rw [checked base]
  dsimp only [tbDecodeOwnedValid]
  rw [show profileV2TargetEndian = .little from rfl,dec]
  have guard : tbArcFieldsValid m ty_2 d.object ((a.bytes.drop d.pos.toNat).take 32) = true := by
    change ((true && !anyByteHasProv ((((a.bytes.drop d.pos.toNat).take 32).drop 8).take 8) &&
      tbByteArcValid m d.ptr d.len) && true) = true
    rw [metadata,h.valid]
    rfl
  dsimp only
  rw [guard]
  rfl

theorem nested (h : Image m d w n raw) :
    tbEntryNestedRefsValid m receiver d.accessor = .ok () := by
  let ⟨a,base,dec⟩ := h.decode
  have load : tbLoadRefPointee m ty_4 d.accessor = .ok (some (d.contents w n)) := by
    change (match findAllocation d.aid m.allocations with
      | none => Except.error FaultKind.undefined
      | some b =>
        match decodeValV2 .little ty_4 ((b.bytes.drop d.off.toNat).take 32) with
        | .ok (some dv) => .ok (some dv)
        | .ok none => .error .undefined
        | .error k => .error k) = _
    rw [base.find]
    dsimp only
    rw [dec]
  change (match tbLoadRefPointee m ty_4 d.accessor with
    | .error k => Except.error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt m 2 ty_4 dv) = _
  rw [load]
  have here : tbNestedRefsWalk m true (tbNestedRefsValidAt m 1)
      pageRef d.page = .ok () := by
    change (match refValidInMemTb m .shared ty_2 d.page {} none [] with
      | .error k => Except.error k
      | .ok () => .ok ()) = .ok ()
    rw [h.page_valid]
  change (match tbNestedRefsWalk m true (tbNestedRefsValidAt m 1) pageRef d.page with
    | .error k => Except.error k
    | .ok () => tbNestedRefsWalkList m true (tbNestedRefsValidAt m 1)
        [uint,widthTy] [usize n,optWidth w]) = _
  rw [here]
  cases w <;> rfl

theorem header (h : Image m d w n raw) : Header m d.accessor n :=
  ⟨⟨d.aid,d.off,rfl,h.count⟩,h.accessor_valid,h.nested,h.countFit⟩

end Image
end Branch
