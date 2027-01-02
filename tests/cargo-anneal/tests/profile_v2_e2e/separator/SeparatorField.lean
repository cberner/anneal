-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorSave

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (Cell one two)

-- A pointer word can stand alone in an indirect local, or occupy either
-- of the two fields of the iterator pair.
structure PointerAt (s : StateTb) (id : Nat) (off : UInt64) (p : Address) : Prop where
  bytes : ∃ a, SharedBorrow.InMemory s.mem id off.toNat 8 3 a ∧
    (a.bytes.drop off.toNat).take 8 = p.raw
  tag : tbLookupMemTag id off.toNat s.memTags = some p.loan

variable {s u : StateTb} {id loan : Nat} {off : UInt64} {p x y : Address}

theorem PointerAt.grow (h : PointerAt s id off p) (g : Grows s u) :
    PointerAt u id off p := by
  let ⟨a, r, e⟩ := h.bytes
  exact ⟨⟨a, g.inMemory r, e⟩, (g.stored r.find _).trans h.tag⟩

theorem PointerAt.load (h : PointerAt s id off p)
    {ty : MirTy} (kind : ty = one ∨ ty = two) :
    Cell s ty (.ptr ⟨some id, off, .isize⟩) p.val p.tag := by
  let ⟨a, r, e⟩ := h.bytes
  have layout : layoutOfTyV2 ty = some ⟨8, 3⟩ := by
    cases kind <;> subst ty <;> rfl
  refine .atPtr layout ?_ ?_ ?_ ?_
  · cases kind <;> subst ty <;> rfl
  · have load := readBytes_ok_of_alloc (m := s.mem) (place := ⟨id, off.toNat⟩)
      (size := 8) r.find r.live (nat_ble_true r.bound) r.aligned
    rw [loadIndirectV2, layout]
    dsimp only
    rw [load, e]
    exact p.decode kind
  · rw [tbCheckMemProvOk, r.find]
    cases kind <;> subst ty <;> rfl
  · cases kind <;> subst ty <;> exact congrArg TbTagVal.ptrTag h.tag

theorem Address.valid {x : UInt8} (data : p.Data s x) :
    sharedIntRefValidInMem s.mem .i8 false p.ptr = .ok () := by
  have load : loadIndirectV2 s.mem byte ⟨p.id, p.off.toNat⟩ =
      .ok (some (Anneal.Redb.KeyOrder.byteValue x)) := by
    cases data.cell (.refl s) with
    | atPtr _ _ read => exact read
  change (match readBytes s.mem ⟨p.id, p.off.toNat⟩ 1 0 with
    | .error k => Except.error k
    | .ok bs => decodeValV2 .little byte bs) = _ at load
  dsimp only [readBytes] at load
  dsimp only [sharedIntRefValidInMem, ptr]
  cases eq : findAllocation p.id s.mem.allocations with
  | none => rw [eq] at load; cases load
  | some a =>
    rw [eq] at load
    let bad := !a.live || !isInBounds a p.off.toNat 1 || !isAligned a p.off.toNat 0
    change (if bad then Except.error FaultKind.undefined else
      match decodeValV2 .little byte ((a.bytes.drop p.off.toNat).take 1) with
      | .ok (some _) => .ok ()
      | .ok none => .error .undefined
      | .error k => .error k) = _
    change (match (if bad then Except.error FaultKind.undefined else
        .ok ((a.bytes.drop p.off.toNat).take 1)) with
      | .error k => Except.error k
      | .ok bs => decodeValV2 .little byte bs) = _ at load
    cases test : bad with
    | true => rw [test] at load; cases load
    | false =>
      rw [test] at load
      change decodeValV2 .little byte ((a.bytes.drop p.off.toNat).take 1) = _ at load
      rw [load]
      rfl

theorem PointerAt.valid {x : UInt8} (h : PointerAt s id off p) (data : p.Data s x) :
    refValidInMemTb s.mem .shared one (.ptr ⟨some id, off, .isize⟩) {} none [] =
      .ok () := by
  let ⟨a, r, e⟩ := h.bytes
  change refValidInMem s.mem .shared one (.ptr ⟨some id, off, .isize⟩) = _
  unfold refValidInMem
  dsimp only
  rw [r.find]
  dsimp only
  erw [r.live, r.aligned, show isInBounds a off.toNat 8 = true from nat_ble_true r.bound,
    e, p.decode (.inl rfl)]
  exact congrArg storedRefValidV2 (Address.valid data)

theorem Local.Stored.outer (h : (Local.field p).Stored s id)
    (live : Shared s two (Local.pointer id) (.ptrTag (some loan))) :
    Address.Holds ⟨id, 0, loan⟩ s two p.val p.tag := by
  have pt : PointerAt s id 0 p := ⟨⟨_, ⟨h.find, rfl, Nat.le_refl _, rfl⟩, rfl⟩, h.tags⟩
  exact ⟨live, fun g => (pt.grow g).load (.inr rfl)⟩

inductive Side where
  | left
  | right

namespace Side

abbrev field : Side → Nat
  | .left => 0
  | .right => 1

abbrev offset : Side → UInt64
  | .left => 0
  | .right => 8

abbrev pick {α : Type} (i : Side) (x y : α) := match i with
  | .left => x
  | .right => y

abbrev ptr (i : Side) (id : Nat) : PtrVal := ⟨some id, i.offset, .isize⟩

theorem word (i : Side) (h : (Local.pair x y).Stored s id) :
    PointerAt s id i.offset (i.pick x y) := by
  have recd : tbLookupMemTag id 0 s.memTags = some x.loan ∧
      tbLookupMemTag id 8 s.memTags = some y.loan := h.tags
  cases i with
  | left =>
    refine ⟨⟨_, ⟨h.find, rfl, ?_, rfl⟩, rfl⟩, recd.1⟩
    exact show 8 ≤ 16 by decide
  | right => exact ⟨⟨_, ⟨h.find, rfl, Nat.le_refl _, rfl⟩, rfl⟩, recd.2⟩

theorem alias (i : Side) {t : TbTagVal}
    (pair : Shared s ByteMir.ty_7 (Local.pointer id) t) :
    Shared s one (.ptr (i.ptr id)) (.ptrTag (tbExtractPtrTag? t)) := by
  cases pair with
  | ptr eq range =>
    change some 16 = _ at eq
    cases eq
    cases range with
    | backed alloc parent tag found bound =>
      refine .ptr (n := 8) rfl (.backed alloc parent tag found ?_)
      cases i
      · exact Nat.le_trans (by decide : 8 ≤ 16) bound
      · exact bound

end Side

end Separator
