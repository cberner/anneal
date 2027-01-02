-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadRef
public import Anneal.MirWp.TbGetter

@[expose] public section

namespace Anneal.Redb.LeafField
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas

abbrev leaf : MirTy := .struct_ ⟨381141564, 56, 3, [32,0,16,48]⟩
  [.ref .shared (.slice (.int .i8 false)), .option (.int .isize false),
    .option (.int .isize false), .int .isize false]

abbrev accessor := MirTy.ref .shared leaf
abbrev argument (aid : Nat) (off : UInt64) := Val.ptr ⟨some aid, off, .isize⟩

theorem accessor_range {s : StateTb} {aid : Nat} {off : UInt64} {tv : TbTagVal}
    (h : Shared s leaf (argument aid off) tv) :
    Range s ⟨some aid,off,.isize⟩ tv 56 := by
  cases h with
  | ptr size range =>
    change some 56 = _ at size
    cases size
    exact range

/-- The fields of the captured page accessors occupy aligned words.
`delta` counts words, while `width` counts bytes. -/
abbrev startByte (off : UInt64) (delta : Nat) := off.toNat + 8 * delta

structure Field (m : MemoryState) (aid : Nat) (off : UInt64) (delta width : Nat)
    (ty : MirTy) (v : Val) (extent : Nat := 56) : Prop where
  layout : layoutOfTyV2 ty = some ⟨width,3⟩
  fits : 8 * delta + width ≤ extent
  backing : ∃ a, SharedBorrow.InMemory m aid off.toNat extent 3 a ∧
    a.bytes.length < Nat.pow 2 64 ∧
    decodeValV2 .little ty ((a.bytes.drop (startByte off delta)).take width) = .ok (some v) ∧
    tbValBytesProvOk ((a.bytes.drop (startByte off delta)).take width) v ty = true

noncomputable def readField (m : MemoryState) (aid : Nat) (off : UInt64) (delta width : Nat)
    (ty : MirTy) (ls : List LocalSlot) (extent : Nat := 56) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  match findAllocation aid m.allocations with
  | none => .error (spanFaultV2 none off.toNat extent)
  | some a =>
    if !isAligned a off.toNat 3 || (true && (!a.live || !isInBounds a off.toNat extent)) ||
        (false && Nat.blt 0 width && !a.live) || !Nat.blt (startByte off delta) (Nat.pow 2 64)
      then .error (spanFaultV2 (some a) off.toNat extent)
    else match loadIndirectV2 m ty ⟨aid, startByte off delta⟩ with
      | .error k => .error k
      | .ok v => .ok (ty, v, ls, m)

noncomputable def readFieldTb (s : StateTb) (aid : Nat) (off : UInt64) (delta width : Nat)
    (ty : MirTy) (t : TbTagVal) (ls : List LocalSlot) (ts : List TbTagVal)
    (extent : Nat := 56) :
    Except FaultKind (MirTy × Option Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  match readField s.mem aid off delta width ty ls extent with
  | .error k => .error k
  | .ok (ty', opt, locals, m) =>
    match tbCommitMemRead s m ty' aid (startByte off delta) (tbExtractPtrTag? t) opt false with
    | .error k => .error k
    | .ok (tv, st) => .ok (ty', opt, tv, locals, ts, st)

variable {s u : StateTb} {m : MemoryState} {aid delta width extent : Nat} {off : UInt64}
  {ty : MirTy} {v : Val} {t : TbTagVal}

theorem Field.bound (h : Field m aid off delta width ty v extent) :
    startByte off delta + width ≤ off.toNat + extent := by
  unfold startByte
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h.fits _

theorem Field.load (h : Field m aid off delta width ty v extent) :
    loadIndirectV2 m ty ⟨aid, startByte off delta⟩ = .ok (some v) := by
  let ⟨a, base, _, decoded, _⟩ := h.backing
  have aligned : isAligned a (startByte off delta) 3 = true := by
    unfold isAligned
    rw [show Nat.mod (startByte off delta) (Nat.pow 2 3) = Nat.mod off.toNat (Nat.pow 2 3)
      from Nat.add_mul_mod_self_left off.toNat 8 delta]
    exact base.aligned
  have readOk := readBytes_ok_of_alloc (place := ⟨aid, startByte off delta⟩)
    (size := width) base.find base.live (nat_ble_true (Nat.le_trans h.bound base.bound)) aligned
  unfold loadIndirectV2
  rw [h.layout]
  dsimp only
  rw [readOk]
  exact decoded

theorem Field.read (h : Field m aid off delta width ty v extent) (ls : List LocalSlot) :
    readField m aid off delta width ty ls extent = .ok (ty, some v, ls, m) := by
  let ⟨a, base, limit, _, _⟩ := h.backing
  have small : startByte off delta < Nat.pow 2 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans h.bound base.bound)) limit
  have bound : isInBounds a off.toNat extent = true := nat_ble_true base.bound
  unfold readField
  rw [base.find]
  dsimp only
  rw [base.aligned, base.live, bound, nat_blt_true small, h.load]
  rfl

theorem Field.copyRange (h : Field s.mem aid off delta width ty v extent)
    (shared : Range s ⟨some aid,off,.isize⟩ t extent) (ls : List LocalSlot) (ts : List TbTagVal) :
    ∃ z, readFieldTb s aid off delta width ty t ls ts extent =
      .ok (ty, some v, tbReadValTags aid (startByte off delta) ty v s.memTags, ls, ts, z) ∧
      Stable s z := by
  let start := startByte off delta
  let ⟨a, base, _, _, plain⟩ := h.backing
  let ⟨z, touched, allowed⟩ := shared.read (start := start) (width := width)
    h.bound
  have prov : tbCheckMemProvOk z.mem aid start width ty v = true := by
    unfold tbCheckMemProvOk
    rw [allowed.mem, base.find]
    exact plain
  have commit : tbCommitMemRead s s.mem ty aid start (tbExtractPtrTag? t) (some v) false =
      .ok (tbReadValTags aid start ty v s.memTags, z) := by
    unfold tbCommitMemRead
    rw [h.layout]
    dsimp only
    change tbAccessMem s (some aid) (tbExtractPtrTag? t) start width .read = .ok z at touched
    rw [touched]
    dsimp only
    rw [prov]
    change Except.ok (tbReadValTags aid start ty v z.memTags, {z with mem := s.mem}) = _
    rw [← allowed.mem, ← allowed.stored]
  refine ⟨z, ?_, allowed⟩
  unfold readFieldTb
  rw [h.read]
  dsimp only
  rw [commit]

theorem Field.copy (h : Field s.mem aid off delta width ty v)
    (shared : Shared s leaf (argument aid off) t) (ls : List LocalSlot) (ts : List TbTagVal) :
    ∃ z, readFieldTb s aid off delta width ty t ls ts =
      .ok (ty, some v, tbReadValTags aid (startByte off delta) ty v s.memTags, ls, ts, z) ∧
      Stable s z :=
  h.copyRange (accessor_range shared) ls ts

end Anneal.Redb.LeafField
