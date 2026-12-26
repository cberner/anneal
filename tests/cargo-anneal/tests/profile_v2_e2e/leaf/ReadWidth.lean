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

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev widthTy := MirTy.option uint
abbrev optWidth (w : Option Nat) := Val.optionVal (w.map usize)
abbrev widthPtr (aid : Nat) (off : UInt64) (d : Nat) : PtrVal :=
  ⟨some aid, UInt64.ofNat (startByte off d), .isize⟩

/-- Only the tag of an absent width is consumed. In particular no
initialization or provenance requirement is imposed on its payload. -/
structure Width (m : MemoryState) (aid : Nat) (off : UInt64) (d : Nat)
    (w : Option Nat) (extent : Nat := 56) : Prop where
  fit : 8 * d + 16 ≤ extent
  backing : ∃ a, SharedBorrow.InMemory m aid off.toNat extent 3 a ∧
    a.bytes.length < Nat.pow 2 64 ∧
    decodeValV2 .little widthTy ((a.bytes.drop (startByte off d)).take 16) =
      .ok (some (optWidth w)) ∧
    tbBytesHaveNoProv ((a.bytes.drop (startByte off d)).take 8) = true

abbrev widthPlace (i : Nat) : Place := ⟨1, [.deref, .field i widthTy]⟩
abbrev widthRef := MirTy.ref .shared widthTy

variable {s : StateTb} {m : MemoryState} {aid d extent : Nat} {off : UInt64} {w : Option Nat}
  {t : TbTagVal}

theorem Width.bound (h : Width m aid off d w extent) :
    startByte off d + 16 ≤ off.toNat + extent := by
  unfold startByte
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h.fit _

theorem Width.offset (h : Width m aid off d w extent) :
    (widthPtr aid off d).offsetBytes.toNat = startByte off d := by
  let ⟨_, base, small, _⟩ := h.backing
  exact toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 16)
    (Nat.le_trans h.bound base.bound)) small)

theorem Width.aligned {a : Allocation} (base : SharedBorrow.InMemory m aid off.toNat extent 3 a) :
    isAligned a (startByte off d) 3 = true := by
  unfold isAligned
  rw [show Nat.mod (startByte off d) (Nat.pow 2 3) = Nat.mod off.toNat (Nat.pow 2 3)
    from Nat.add_mul_mod_self_left off.toNat 8 d]
  exact base.aligned

theorem Width.load (h : Width m aid off d w extent) :
    loadIndirectV2 m widthTy ⟨aid,(widthPtr aid off d).offsetBytes.toNat⟩ =
      .ok (some (optWidth w)) := by
  let ⟨a, base, _, decoded, _⟩ := h.backing
  have readOk := readBytes_ok_of_alloc (place := ⟨aid, startByte off d⟩)
    (size := 16) base.find base.live (nat_ble_true (Nat.le_trans h.bound base.bound))
    (Width.aligned base)
  rw [h.offset]
  unfold loadIndirectV2
  rw [show layoutOfTyV2 widthTy = some ⟨16,3⟩ from rfl]
  dsimp only
  rw [readOk]
  exact decoded

theorem Width.valid (h : Width m aid off d w extent) :
    refValidInMem m .shared widthTy (.ptr (widthPtr aid off d)) = .ok () := by
  let ⟨a, base, _, decoded, _⟩ := h.backing
  have inside : isInBounds a (startByte off d) 16 = true :=
    nat_ble_true (Nat.le_trans h.bound base.bound)
  change (match findAllocation aid m.allocations with
    | none => Except.error FaultKind.undefined
    | some b =>
      if !b.live || !isInBounds b (widthPtr aid off d).offsetBytes.toNat 16 ||
          !isAligned b (widthPtr aid off d).offsetBytes.toNat 3 then .error .undefined
      else match decodeValV2 .little widthTy
          ((b.bytes.drop (widthPtr aid off d).offsetBytes.toNat).take 16) with
        | .ok (some val) => recOwnedValidFromV2 m false [aid] widthTy val
        | .ok none => .error .undefined
        | .error k => .error k) = _
  rw [base.find, h.offset]
  dsimp only
  rw [base.live, inside, Width.aligned base, decoded]
  cases w <;> rfl

abbrev noneOp := CoreCallOp.optionIsNone uint
abbrev noneArg (p : PtrVal) := [(widthRef, Val.ptr p)]

theorem Width.memory (h : Width m aid off d w extent) :
    execCoreCallOpWithMemOutcome m noneOp (noneArg (widthPtr aid off d)) .bool =
      .ok (.bool w.isNone) m := by
  have load : loadOptionRefV2 m .shared uint (widthPtr aid off d) = .ok (w.map usize) := by
    change (match refValidInMem m .shared widthTy (.ptr (widthPtr aid off d)) with
      | .error k => Except.error k
      | .ok () => match loadIndirectV2 m widthTy ⟨aid,(widthPtr aid off d).offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok (some (.optionVal v)) => .ok v
        | .ok _ => .error .undefined) = _
    rw [h.valid, h.load]
  change CoreCallOutcome.ofExcept (match loadOptionRefV2 m .shared uint (widthPtr aid off d) with
    | .error k => Except.error k
    | .ok v => .ok (Val.bool v.isNone, m)) = _
  rw [load]
  cases w <;> rfl

theorem Width.read (h : Width s.mem aid off d w extent)
    (shared : Shared s widthTy (.ptr (widthPtr aid off d)) t) :
    ∃ u, tbReadIntegerBytes s (widthPtr aid off d) t 8 = .ok u ∧ Stable s u := by
  have range : Range s (widthPtr aid off d) t 16 := by
    cases shared with
    | ptr size live =>
      change some 16 = _ at size
      cases size
      exact live
  let ⟨u, read, pres⟩ := range.read (width := 8) (start := (widthPtr aid off d).offsetBytes.toNat)
    (Nat.add_le_add_left (by decide : 8 ≤ 16) _)
  let ⟨a, base, _, _, plain⟩ := h.backing
  refine ⟨u, ?_, pres⟩
  dsimp only [tbReadIntegerBytes]
  rw [read]
  change (match findAllocation aid u.mem.allocations with
    | none => Except.error FaultKind.undefined
    | some b =>
      if tbBytesHaveNoProv ((b.bytes.drop (widthPtr aid off d).offsetBytes.toNat).take 8)
        then .ok u else .error .unsupported) = _
  rw [pres.mem, base.find, h.offset]
  dsimp only
  rw [plain]
  rfl

theorem Width.core (h : Width s.mem aid off d w extent)
    (shared : Shared s widthTy (.ptr (widthPtr aid off d)) t)
    (below : Below s.nextFrameId s.tbState.frames) (dst : Nat) :
    ∃ u : StateTb, execCoreCallTb {} dst {} s noneOp (noneArg (widthPtr aid off d)) [t] .bool [] =
      (.ok (.bool w.isNone) u.mem,.none,u) ∧ Stable s u := by
  let ⟨v, b, enter, pres, top, live⟩ := transient shared below
  have hv : Width v.mem aid off d w extent := by rw [pres.mem]; exact h
  let ⟨z, read, keep⟩ := hv.read live
  have hz : Width z.mem aid off d w extent := by rw [keep.mem]; exact hv
  let ⟨out, finish, stable, _⟩ := endTransient (pres.trans keep.toPreserve)
    (keep.top top) (.bool w.isNone) .none
  refine ⟨out,?_,stable⟩
  dsimp only [execCoreCallTb, noneOp, noneArg, widthRef]
  rw [enter]
  dsimp only
  change tbEndTransientSliceCall s.nextFrameId
    (match tbReadIntegerBytes v (widthPtr aid off d) b 8 with
     | .error k => (.fault k,.none,v)
     | .ok st =>
       match execCoreCallOpWithMemOutcome st.mem noneOp (noneArg (widthPtr aid off d)) .bool with
       | .fault k => (.fault k,.none,st)
       | .panicked => (.panicked,.none,st)
       | .ok x m => (.ok x m,.none,{st with mem := m})) = _
  rw [read]
  dsimp only
  rw [hz.memory]
  exact finish

end Search
