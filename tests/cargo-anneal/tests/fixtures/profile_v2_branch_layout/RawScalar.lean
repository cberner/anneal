-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawContext
import RawTypesEntry
import WriterCompare

namespace RawScalar
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open RawContext RawMir Spec WriterHeap
open SharedHeap (Found)
open SharedUse (usize opt refOpt)
open SharedSteps (ptr)
open LeafInput (builder)
open WriterCompare (WordAt)
open WriterSteps (Reads)

variable {d : Data} {s : StateTb} {x : Heap} {t dst : Nat} {w : Option Nat}
  {n i : Nat} {mode : Mutability} {tys : List MirTy} {ls : Slots}
  {ts : TbTrace.Tags}

private theorem stored (h : Ready d s) (heq : d.kind = .branch w n i) :
    RawShape.Stored (.branch w n i) d.page d.bs :=
  heq ▸ h.stored

private theorem branchAlloc (h : Ready d s) (heq : d.kind = .branch w n i) :
    Found s.mem 2 48 := by
  have a := h.recordAlloc
  rw [heq] at a
  exact a

private theorem bounds (h : Ready d s) (heq : d.kind = .branch w n i)
    {off len : Nat} (room : off + len ≤ 48) :
    isInBounds ⟨2, 3, .mut, d.bs, true⟩ off len = true :=
  Nat.ble_eq_true_of_le
    (Nat.le_trans room (Nat.le_of_eq (stored h heq).length.symm))

-- Drop compares the counters through retagged references. These same
-- byte ranges also supply the direct field copies in the key methods.
theorem countAt (h : Ready d s) (heq : d.kind = .branch w n i) :
    WordAt s.mem 2 32 n := by
  have st := stored h heq
  let ⟨_, _, _, _, count, _⟩ := st.fields
  exact ⟨_, h.found, rfl, Nat.le_trans (show 40 ≤ 48 by decide)
    (Nat.le_of_eq st.length.symm), rfl, count⟩

theorem writtenAt (h : Ready d s) (heq : d.kind = .branch w n i) :
    WordAt s.mem 2 40 i := by
  have st := stored h heq
  let ⟨_, _, _, _, _, written⟩ := st.fields
  exact ⟨_, h.found, rfl, Nat.le_of_eq st.length.symm, rfl, written⟩

private theorem readWordPlace {st : StateTb} {j k : Nat} {off : UInt64}
    (h : Ready d s) (live : Live s x t) (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (atWord : WordAt s.mem 2 off k)
    (proj : projectMemoryLayoutV2 ty_2 [.field j usize] =
      .ok (usize, off.toNat))
    (path : underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field j usize] = none)
    (mem : st.mem = s.mem) :
    ∃ y, readPlaceTb tys ls ts (x.apply st) false
        ⟨1, [.deref, .field j usize]⟩ =
        .ok (usize, some (word k), .none, ls, ts, y.apply st) ∧
      Valid s.mem y ∧ Preserves x y := by
  let ⟨a, hit, _, room, aligned, field⟩ := atWord
  have same := Option.some.inj (hit.symm.trans h.found)
  subst a
  have bytes : readBytes s.mem ⟨2, off.toNat⟩ 8 3 =
      .ok ((d.bs.drop off.toNat).take 8) :=
    readBytes_ok_of_alloc (place := ⟨2, off.toNat⟩) h.found rfl
      (Nat.ble_eq_true_of_le room) aligned
  have value : readPlaceV2 tys ls s.mem false ⟨1, [.deref, .field j usize]⟩ =
      .ok (usize, some (word k), ls, s.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
      [.field j usize] = _
    simp only [readDerefProjectedV2, slot, builder, proj,
      show isUnsizedTy ty_2 = false from rfl,
      show layoutOfTyV2 ty_2 = some ⟨48, 3⟩ from rfl,
      show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, h.found,
      bounds h heq (off := 0) (len := 48) (by decide),
      blt_true_of_lt (show off.toNat < Nat.pow 2 64 from off.toNat_lt),
      loadPlaceLeafAtV2, path, loadIndirectV2, bytes, field.decoded]
    rfl
  -- The interpreter projects the field again for the Tree Borrows read
  -- and checks provenance on the bytes of the decoded integer.
  let ⟨y, access, ok, more⟩ := WriterHeap.read (s := st) (off := off.toNat)
    (len := 8) rules (mem.symm ▸ live.valid) (mem.symm ▸ branchAlloc h heq)
    live.builder (Nat.le_trans room (Nat.le_of_eq (stored h heq).length))
  have clean : tbCheckMemProvOk s.mem 2 off.toNat 8 usize (word k) = true := by
    rw [tbCheckMemProvOk, h.found]
    exact field.clean
  refine ⟨y, ?_, mem ▸ ok, more⟩
  dsimp only [readPlaceTb]
  rw [ty, val, tv]
  simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_prop_true True.intro, ite_bool_false (b := false) rfl,
    show (x.apply st).mem = s.mem from mem, value, builder, List.isEmpty,
    proj, Option.getD, tbExtractPtrTag?, tag,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, tbCommitMemRead,
    show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl, access,
    show (y.apply st).mem = s.mem from mem, clean]
  rw [← mem]
  rfl

-- The checked increment in write_nth_key uses the place as an operand
-- of addition before the assignment stores the new counter.
theorem readWrittenPlace {st : StateTb}
    (h : Ready d s) (live : Live s x t) (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (mem : st.mem = s.mem) :
    ∃ y, readPlaceTb tys ls ts (x.apply st) false
        ⟨1, [.deref, .field 3 usize]⟩ =
        .ok (usize, some (word i), .none, ls, ts, y.apply st) ∧
      Valid s.mem y ∧ Preserves x y :=
  readWordPlace h live heq ty val tv (writtenAt h heq) rfl rfl mem

private theorem copyWord {p : Place} {k : Nat}
    (read : ∀ {st : StateTb}, st.mem = s.mem →
      ∃ y, readPlaceTb tys ls ts (x.apply st) false p =
          .ok (usize, some (word k), .none, ls, ts, y.apply st) ∧
        Valid s.mem y ∧ Preserves x y) :
    Reads x s.mem {} dst tys ls ts usize (.use (.copy p))
      (word k) .none (fun _ => True) := by
  intro st mem
  let ⟨y, get, ok, more⟩ := read mem
  refine ⟨y, ?_, ok, more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [get]
  rfl

theorem readCount (h : Ready d s) (live : Live s x t)
    (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 2 usize]⟩))
      (word n) .none (fun _ => True) :=
  copyWord (fun mem => readWordPlace h live heq ty val tv (countAt h heq)
    rfl rfl mem)

theorem readWritten (h : Ready d s) (live : Live s x t)
    (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 3 usize]⟩))
      (word i) .none (fun _ => True) :=
  copyWord (fun mem => readWrittenPlace h live heq ty val tv mem)

-- write_nth_key starts from a mutable receiver. Its key_end callee can
-- reborrow the resulting shared reference for key_section_start.
theorem reborrow (h : Ready d s) (live : Live s x t)
    (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts (.ref .shared ty_2)
      (.ref .shared ⟨1, [.deref]⟩) (.ptr builder) (tag x.next)
      (fun y => (y.path 2).reader x.next) := by
  intro st mem
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (s := st) (ptr := builder) (len := 48) rules
      (mem.symm ▸ live.valid) (mem.symm ▸ branchAlloc h heq) live.builder
      rfl (by decide)
  refine ⟨y, ?_, mem ▸ ok, more, fresh⟩
  have valid : refValidInMemTb s.mem .shared ty_2 (.ptr builder) {} none =
      .ok () :=
    (RawTypes.receiverRef (m := s.mem) .shared (stored h heq) h.found).1
  have retag : tbReborrowVal (x.apply st) none .default_ false
      (.ref .shared ty_2) (.ptr builder) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) := step
  change evalRefRvalueTb {} dst tys ls ts (x.apply st) (.ref .shared ty_2)
    .shared ⟨1, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  cases mode <;> dsimp only [readSlotValTb, slot, Option.getD] <;>
    rw [show (x.apply st).mem = s.mem from mem, valid, retag] <;> rfl

-- Computing the address checks the bounds of the 48-byte receiver.
-- The reborrow touches eight bytes for a counter and sixteen for the
-- optional width.
private theorem borrowField {pt : MirTy} {j off len : Nat}
    (h : Ready d s) (live : Live s x t) (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (proj : projectMemoryLayoutV2 ty_2 [.field j pt] = .ok (pt, off))
    (path : pathIsUnderAlignedV2 (.ref mode ty_2)
      [.deref, .field j pt] = false)
    (room : off + len ≤ 48)
    (align : isAligned ⟨2, 3, .mut, d.bs, true⟩ off 3 = true)
    (kind : (pt = usize ∧ len = 8) ∨ (pt = opt ∧ len = 16))
    (decoded : tbDecodeOwnedValid s.mem false [2] pt
      ((d.bs.drop off).take len) = .ok ()) :
    Reads x s.mem {} dst tys ls ts (.ref .shared pt)
      (.ref .shared ⟨1, [.deref, .field j pt]⟩) (.ptr (ptr off)) (tag x.next)
      (fun y => (y.path 2).reader x.next) := by
  intro st mem
  have pos : (ptr off).offsetBytes.toNat = off :=
    toNat_uint64_ofNat_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off len) room)
        (by decide))
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (s := st) (ptr := ptr off) (len := len) rules
      (mem.symm ▸ live.valid) (mem.symm ▸ branchAlloc h heq) live.builder
      rfl (by rw [pos]; exact room)
  refine ⟨y, ?_, mem ▸ ok, more, fresh⟩
  have address : placeAddrTb tys ls ts (x.apply st) 1 [.deref, .field j pt] =
      .ok (pt, mode, ptr off, some t, ls, ts, x.apply st) := by
    simp only [placeAddrTb, ty, val, tv, slot, readSlotValTb, builder,
      show isUnsizedTy ty_2 = false from rfl,
      show layoutOfTyV2 ty_2 = some ⟨48, 3⟩ from rfl, proj,
      show (x.apply st).mem = s.mem from mem, h.found,
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add,
      bounds h heq (off := 0) (len := 48) (by decide)]
    rfl
  have pointee : (match findAllocation 2 s.mem.allocations with
      | none => Except.error FaultKind.undefined
      | some a =>
        if !a.live || !isInBounds a (ptr off).offsetBytes.toNat len ||
            !isAligned a (ptr off).offsetBytes.toNat 3 then .error .undefined
        else tbDecodeOwnedValid s.mem false [2] pt
          ((a.bytes.drop (ptr off).offsetBytes.toNat).take len)) = .ok () := by
    rw [h.found, pos]
    dsimp only
    rw [bounds h heq room, align]
    exact decoded
  have checks :
      MirTy.beq (.ref .shared pt) (.ref .shared pt) = true ∧
      refValidInMemTb s.mem .shared pt (.ptr (ptr off)) {} none [] = .ok () ∧
      tbReborrowVal (x.apply st) none .default_ false (.ref .shared pt)
        (.ptr (ptr off)) (tag t) {} none [] = .ok (y.apply st, tag x.next) := by
    cases kind with
    | inl eq | inr eq =>
      rw [eq.1, eq.2] at pointee
      rw [eq.2] at step
      rw [eq.1]
      exact ⟨rfl, pointee, step⟩
  let ⟨same, good, retag⟩ := checks
  change evalRefRvalueTb {} dst tys ls ts (x.apply st) (.ref .shared pt)
    .shared ⟨1, [.deref, .field j pt]⟩ [] = _
  dsimp only [evalRefRvalueTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2]
  rw [ty]
  dsimp only [Option.getD]
  rw [ite_bool_false path, address]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  simp only [show Mutability.beq .shared .mut = false from rfl, Bool.and_false]
  rw [same, show (x.apply st).mem = s.mem from mem, good, retag]
  rfl

theorem borrowCount (h : Ready d s) (live : Live s x t)
    (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts (.ref .shared usize)
      (.ref .shared ⟨1, [.deref, .field 2 usize]⟩)
      (.ptr (ptr 32)) (tag x.next) (fun y => (y.path 2).reader x.next) := by
  let ⟨_, _, _, _, count, _⟩ := (stored h heq).fields
  refine borrowField (len := 8) h live heq ty val tv rfl rfl (by decide) rfl
    (.inl ⟨rfl, rfl⟩) ?_
  rw [tbDecodeOwnedValid, count.decoded]
  rfl

theorem borrowWritten (h : Ready d s) (live : Live s x t)
    (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts (.ref .shared usize)
      (.ref .shared ⟨1, [.deref, .field 3 usize]⟩)
      (.ptr (ptr 40)) (tag x.next) (fun y => (y.path 2).reader x.next) := by
  let ⟨_, _, _, _, _, written⟩ := (stored h heq).fields
  refine borrowField (len := 8) h live heq ty val tv rfl rfl (by decide) rfl
    (.inl ⟨rfl, rfl⟩) ?_
  rw [tbDecodeOwnedValid, written.decoded]
  rfl

-- The borrow spans all 16 bytes even when the option has no payload.
theorem borrowKeyWidth (h : Ready d s) (live : Live s x t)
    (heq : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts refOpt
      (.ref .shared ⟨1, [.deref, .field 1 opt]⟩)
      (.ptr (ptr 0)) (tag x.next) (fun y => (y.path 2).reader x.next) := by
  let ⟨_, _, _, key, _, _⟩ := (stored h heq).fields
  refine borrowField (len := 16) h live heq ty val tv rfl rfl (by decide) rfl
    (.inr ⟨rfl, rfl⟩) ?_
  rw [tbDecodeOwnedValid, key.decoded]
  cases w <;> rfl

end RawScalar
