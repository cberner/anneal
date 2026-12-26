-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext

namespace LeafScalar
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open LeafContext LeafInput LeafMir LeafBuild Spec PageInput WriterHeap
open SharedUse (usize opt refOpt)
open SharedSteps (ptr)
open WriterSteps (Reads)

variable {d : Data} {s : StateTb} {x : Heap} {t dst : Nat} {mode : Mutability}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags} {j off n : Nat}

private theorem bounds (h : Ready d s) {len : Nat} (room : off + len ≤ 72) :
    isInBounds ⟨2, 3, .mut, d.bs, true⟩ off len = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans room (Nat.le_of_eq h.stored.length.symm))

private theorem aligned {bs : List AllocByte} (align : off % 8 = 0) :
    isAligned ⟨2, 3, .mut, bs, true⟩ off 3 = true := by
  change (true && Nat.beq (off % 8) 0) = true
  rw [align]
  rfl

private theorem small {len : Nat} (room : off + len ≤ 72) :
    off < Nat.pow 2 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off len) room) (by decide)

private theorem load (h : Ready d s)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (proj : projectMemoryLayoutV2 ty_2 [.field j usize] = .ok (usize, off))
    (path : underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field j usize] = none)
    (room : off + 8 ≤ 72) (align : off % 8 = 0)
    (field : LeafRecord.Plain usize (word n) ((d.bs.drop off).take 8)) :
    readPlaceV2 tys ls s.mem false ⟨1, [.deref, .field j usize]⟩ =
      .ok (usize, some (word n), ls, s.mem) := by
  have bytes : readBytes s.mem ⟨2, off⟩ 8 3 = .ok ((d.bs.drop off).take 8) :=
    readBytes_ok_of_alloc (place := ⟨2, off⟩) h.found rfl (bounds h room)
      (aligned align)
  dsimp only [readPlaceV2]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
    [.field j usize] = _
  simp only [readDerefProjectedV2, slot, builder, proj,
    show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨72, 3⟩ from rfl,
    show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, h.found,
    bounds h (off := 0) (len := 72) (by decide), blt_true_of_lt (small room),
    loadPlaceLeafAtV2, path, loadIndirectV2, bytes, field.decoded]
  rfl

-- The value load and the Tree Borrows access both use the captured
-- offset. Integer decoding alone does not check pointer provenance.
theorem readWordPlace {st : StateTb} (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (proj : projectMemoryLayoutV2 ty_2 [.field j usize] = .ok (usize, off))
    (path : underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field j usize] = none)
    (room : off + 8 ≤ 72) (align : off % 8 = 0)
    (field : LeafRecord.Plain usize (word n) ((d.bs.drop off).take 8))
    (mem : st.mem = s.mem) :
    ∃ y, readPlaceTb tys ls ts (x.apply st) false
        ⟨1, [.deref, .field j usize]⟩ =
        .ok (usize, some (word n), .none, ls, ts, y.apply st) ∧
      Valid s.mem y ∧ Preserves x y := by
  let ⟨y, access, ok, more⟩ := WriterHeap.read (s := st) (off := off) (len := 8)
    rules (mem.symm ▸ live.valid) (mem.symm ▸ h.recordAlloc) live.builder room
  have clean : tbCheckMemProvOk s.mem 2 off 8 usize (word n) = true := by
    unfold tbCheckMemProvOk
    rw [h.found]
    exact field.clean
  refine ⟨y, ?_, mem ▸ ok, more⟩
  dsimp only [readPlaceTb]
  rw [ty, val, tv]
  have value := load h ty val proj path room align field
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

-- Most assignments use the copy on its own. The final increment in
-- append uses the same place as an operand of checked addition.
theorem readWord (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (proj : projectMemoryLayoutV2 ty_2 [.field j usize] = .ok (usize, off))
    (path : underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field j usize] = none)
    (room : off + 8 ≤ 72) (align : off % 8 = 0)
    (field : LeafRecord.Plain usize (word n) ((d.bs.drop off).take 8)) :
    Reads x s.mem {} dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field j usize]⟩))
      (word n) .none (fun _ => True) := by
  intro st mem
  let ⟨y, get, ok, more⟩ :=
    readWordPlace h live ty val tv proj path room align field mem
  refine ⟨y, ?_, ok, more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [get]
  rfl

theorem readCount (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 3 usize]⟩))
      (word d.count) .none (fun _ => True) :=
  readWord h live ty val tv rfl rfl (by decide) rfl h.stored.count

theorem readBudget (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 4 usize]⟩))
      (word d.budget) .none (fun _ => True) :=
  readWord h live ty val tv rfl rfl (by decide) rfl h.stored.keyBytes

theorem readWritten (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 5 usize]⟩))
      (word d.index) .none (fun _ => True) :=
  readWord h live ty val tv rfl rfl (by decide) rfl h.stored.written

theorem reborrow (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts (.ref .shared ty_2)
      (.ref .shared ⟨1, [.deref]⟩) (.ptr builder) (tag x.next)
      (fun y => (y.path 2).reader x.next) := by
  intro st mem
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (s := st) (ptr := builder) (len := 72) rules
      (mem.symm ▸ live.valid) (mem.symm ▸ h.recordAlloc) live.builder rfl
      (by decide)
  refine ⟨y, ?_, mem ▸ ok, more, fresh⟩
  have valid := (LeafTypes.builderRef .shared d.state d.layout d.bs
    h.stored.length h.stored.decoded h.found).1
  have retag : tbReborrowVal (x.apply st) none .default_ false
      (.ref .shared ty_2) (.ptr builder) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) := step
  change evalRefRvalueTb {} dst tys ls ts (x.apply st) (.ref .shared ty_2)
    .shared ⟨1, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  cases mode <;> dsimp only [readSlotValTb, slot, Option.getD] <;>
    rw [show (x.apply st).mem = s.mem from mem, valid, retag] <;> rfl

private theorem fieldAddr {pt : MirTy} {st : StateTb}
    (h : Ready d s) (mem : st.mem = s.mem)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (proj : projectMemoryLayoutV2 ty_2 [.field j pt] = .ok (pt, off)) :
    placeAddrTb tys ls ts st 1 [.deref, .field j pt] =
      .ok (pt, mode, ptr off, some t, ls, ts, st) := by
  simp only [placeAddrTb, ty, val, tv, slot, readSlotValTb, builder,
    show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨72, 3⟩ from rfl, proj, mem, h.found,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add,
    bounds h (off := 0) (len := 72) (by decide)]
  rfl

theorem borrowField {pt : MirTy} {len : Nat}
    (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (proj : projectMemoryLayoutV2 ty_2 [.field j pt] = .ok (pt, off))
    (path : pathIsUnderAlignedV2 (.ref mode ty_2)
      [.deref, .field j pt] = false)
    (room : off + len ≤ 72) (align : off % 8 = 0)
    (field :
      (pt = usize ∧ len = 8 ∧
        ∃ n, LeafRecord.Plain usize (word n) ((d.bs.drop off).take 8)) ∨
      (pt = opt ∧ len = 16 ∧
        ∃ w, LeafRecord.Plain opt (width w) ((d.bs.drop off).take 16))) :
    Reads x s.mem {} dst tys ls ts (.ref .shared pt)
      (.ref .shared ⟨1, [.deref, .field j pt]⟩) (.ptr (ptr off)) (tag x.next)
      (fun y => (y.path 2).reader x.next) := by
  intro st mem
  have pos : (ptr off).offsetBytes.toNat = off :=
    toNat_uint64_ofNat_lt (small room)
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (s := st) (ptr := ptr off) (len := len) rules
      (mem.symm ▸ live.valid) (mem.symm ▸ h.recordAlloc) live.builder rfl
      (by rw [pos]; exact room)
  refine ⟨y, ?_, mem ▸ ok, more, fresh⟩
  have pointee : (match findAllocation 2 s.mem.allocations with
      | none => Except.error FaultKind.undefined
      | some a =>
        if !a.live || !isInBounds a (ptr off).offsetBytes.toNat len ||
            !isAligned a (ptr off).offsetBytes.toNat 3 then .error .undefined
        else tbDecodeOwnedValid s.mem false [2] pt
          ((a.bytes.drop (ptr off).offsetBytes.toNat).take len)) = .ok () := by
    rw [h.found, pos]
    dsimp only
    rw [bounds h room, aligned align]
    change tbDecodeOwnedValid s.mem false [2] pt ((d.bs.drop off).take len) = _
    cases field with
    | inl eq =>
      let ⟨n, stored⟩ := eq.2.2
      rw [eq.1, eq.2.1, tbDecodeOwnedValid, stored.decoded]
      rfl
    | inr eq =>
      let ⟨w, stored⟩ := eq.2.2
      rw [eq.1, eq.2.1, tbDecodeOwnedValid, stored.decoded]
      cases w <;> rfl
  -- Both field types are frozen and use the default retag. The borrow
  -- covers the full option even when its payload is absent.
  have checks :
      MirTy.beq (.ref .shared pt) (.ref .shared pt) = true ∧
      refValidInMemTb s.mem .shared pt (.ptr (ptr off)) {} none [] = .ok () ∧
      tbReborrowVal (x.apply st) none .default_ false (.ref .shared pt)
        (.ptr (ptr off)) (tag t) {} none [] = .ok (y.apply st, tag x.next) := by
    cases field with
    | inl eq | inr eq =>
      rw [eq.1, eq.2.1] at pointee
      rw [eq.2.1] at step
      rw [eq.1]
      exact ⟨rfl, pointee, step⟩
  let ⟨same, good, retag⟩ := checks
  change evalRefRvalueTb {} dst tys ls ts (x.apply st) (.ref .shared pt)
    .shared ⟨1, [.deref, .field j pt]⟩ [] = _
  dsimp only [evalRefRvalueTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2]
  rw [ty]
  dsimp only [Option.getD]
  rw [ite_bool_false path, fieldAddr (st := x.apply st) h mem ty val tv proj]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  simp only [show Mutability.beq .shared .mut = false from rfl, Bool.and_false]
  rw [same, show (x.apply st).mem = s.mem from mem, good, retag]
  rfl

theorem borrowCount (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts (.ref .shared usize)
      (.ref .shared ⟨1, [.deref, .field 3 usize]⟩)
      (.ptr (ptr 48)) (tag x.next) (fun y => (y.path 2).reader x.next) :=
  borrowField (len := 8) h live ty val tv rfl rfl (by decide) rfl
    (.inl ⟨rfl, rfl, _, h.stored.count⟩)

theorem borrowWritten (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts (.ref .shared usize)
      (.ref .shared ⟨1, [.deref, .field 5 usize]⟩)
      (.ptr (ptr 64)) (tag x.next) (fun y => (y.path 2).reader x.next) :=
  borrowField (len := 8) h live ty val tv rfl rfl (by decide) rfl
    (.inl ⟨rfl, rfl, _, h.stored.written⟩)

theorem borrowKeyWidth (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts refOpt
      (.ref .shared ⟨1, [.deref, .field 1 opt]⟩)
      (.ptr (ptr 0)) (tag x.next) (fun y => (y.path 2).reader x.next) :=
  borrowField (len := 16) h live ty val tv rfl rfl (by decide) rfl
    (.inr ⟨rfl, rfl, _, h.stored.key⟩)

theorem borrowValueWidth (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts refOpt
      (.ref .shared ⟨1, [.deref, .field 2 opt]⟩)
      (.ptr (ptr 16)) (tag x.next) (fun y => (y.path 2).reader x.next) :=
  borrowField (len := 16) h live ty val tv rfl rfl (by decide) rfl
    (.inr ⟨rfl, rfl, _, h.stored.value⟩)

end LeafScalar
