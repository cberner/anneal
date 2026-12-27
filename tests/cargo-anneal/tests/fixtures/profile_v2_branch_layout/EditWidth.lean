-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditContext
import WriterFrame
import Anneal.MirSymExec.V2.Program.Tags

namespace EditWidth
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp TbTrace EditContext EditMir PageInput WriterHeap
open LeafInput (builder)
open SharedUse (usize opt refOpt)
open SharedSteps (ptr)
open WriterSteps (Reads Calls)

-- The page slice is field 0 but follows both widths in memory.
inductive Field where
  | key
  | value

abbrev Field.index : Field → Nat
  | .key => 1
  | .value => 2

abbrev Field.offset : Field → Nat
  | .key => 0
  | .value => 16

abbrev Field.width (field : Field) (d : Data) :=
  match field with
  | .key => d.kw
  | .value => d.vw

-- A copy preserves the option's shape even though a usize has no pointer tag.
abbrev widthTag : Option Nat → TbTagVal
  | none => .none
  | some _ => .some .none

variable {d : Data} {s : StateTb} {x : Heap} {t dst : Nat} {mode : Mutability}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags} {tm : TbTypeMeta}

private theorem plain (h : Ready d s) (field : Field) :
    LeafRecord.Plain opt (width (field.width d))
      ((d.bs.drop field.offset).take 16) := by
  cases field with
  | key => exact h.stored.key
  | value => exact h.stored.value

private theorem fitsWidth (h : Ready d s) (field : Field) :
    fits (field.width d) := by
  cases field with
  | key => exact h.stored.keyFit
  | value => exact h.stored.valueFit

theorem checkWidth (h : Ready d s) (field : Field) :
    checkValV2 (width (field.width d)) opt = true :=
  width_ok (fitsWidth h field)

private theorem layout (field : Field) :
    projectMemoryLayoutV2 ty_3 [.field field.index opt] =
      .ok (opt, field.offset) := by cases field <;> rfl

private theorem recordLayout : layoutOfTyV2 ty_3 = some ⟨48, 3⟩ := rfl
private theorem widthLayout : layoutOfTyV2 opt = some ⟨16, 3⟩ := rfl
private theorem zero : (0 : UInt64).toNat = 0 := rfl

private theorem position (field : Field) :
    (UInt64.ofNat field.offset).toNat = field.offset := by cases field <;> rfl

private theorem bound (field : Field) : field.offset + 16 ≤ 48 := by
  cases field <;> decide

private theorem room (h : Ready d s) {off len : Nat} (fits : off + len ≤ 48) :
    isInBounds ⟨2, 3, .mut, d.bs, true⟩ off len = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans fits (Nat.le_of_eq h.stored.length.symm))

private theorem indirect (h : Ready d s) (field : Field) :
    loadIndirectV2 s.mem opt ⟨2, field.offset⟩ =
      .ok (some (width (field.width d))) := by
  have bytes := readBytes_ok_of_alloc (place := ⟨2, field.offset⟩)
    (alignLog2 := 3) h.found rfl (room h (bound field))
    (by cases field <;> rfl)
  simp only [loadIndirectV2, widthLayout, bytes]
  exact (plain h field).decoded

private theorem validWidth (h : Ready d s) (field : Field) :
    refValidInMem s.mem .shared opt (.ptr (ptr field.offset)) = .ok () := by
  have align : isAligned ⟨2, 3, .mut, d.bs, true⟩ field.offset 3 = true := by
    cases field <;> rfl
  simp only [refValidInMem, widthLayout, h.found, position, align,
    room h (bound field), (plain h field).decoded]
  cases field.width d <;> rfl

theorem borrow (h : Ready d s) (live : Live s x t) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_3))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} dst tys ls ts refOpt
      (.ref .shared ⟨1, [.deref, .field field.index opt]⟩)
      (.ptr (ptr field.offset)) (tag x.next)
      (fun y => (y.path 2).reader x.next) := by
  intro st mem
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (s := st) (ptr := ptr field.offset) (len := 16) rules
      (mem.symm ▸ live.valid) (mem.symm ▸ h.recordAlloc) live.builder rfl
      (by cases field <;> decide)
  have addr : placeAddrTb tys ls ts (x.apply st) 1
      [.deref, .field field.index opt] =
        .ok (opt, mode, ptr field.offset, some t, ls, ts, x.apply st) := by
    simp only [placeAddrTb, ty, val, tv, slot, readSlotValTb, builder,
      show isUnsizedTy ty_3 = false from rfl, recordLayout, layout field,
      show (x.apply st).mem = s.mem from mem, h.found, zero, Nat.zero_add,
      room h (off := 0) (len := 48) (by decide)]
    rfl
  have aligned : pathIsUnderAlignedV2 (.ref mode ty_3)
      [.deref, .field field.index opt] = false := by cases field <;> rfl
  have good : refValidInMemTb (x.apply st).mem .shared opt
      (.ptr (ptr field.offset)) {} none [] = .ok () :=
    mem.symm ▸ validWidth h field
  have retag : tbReborrowVal (x.apply st) none .default_ false refOpt
      (.ptr (ptr field.offset)) (tag t) {} none [] =
        .ok (y.apply st, tag x.next) := step
  refine ⟨y, ?_, mem ▸ ok, more, fresh⟩
  change evalRefRvalueTb {} dst tys ls ts (x.apply st) refOpt
    .shared ⟨1, [.deref, .field field.index opt]⟩ [] = _
  dsimp only [evalRefRvalueTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2]
  rw [ty]
  dsimp only [Option.getD]
  rw [ite_bool_false aligned, addr]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  simp only [show Mutability.beq .shared .mut = false from rfl, Bool.and_false]
  rw [good, retag]
  rfl

private theorem readWidth (h : Ready d s) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_3))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false ⟨1, [.deref, .field field.index opt]⟩ =
      .ok (opt, some (width (field.width d)), ls, s.mem) := by
  have aligned : underAlignedPlaceAlignV2 (.rawPtr .shared ty_3)
      [.deref, .field field.index opt] = none := by cases field <;> rfl
  have small : Nat.blt field.offset (Nat.pow 2 64) = true := by
    cases field <;> rfl
  dsimp only [readPlaceV2]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_3 (slot (.ptr builder))
    [.field field.index opt] = _
  simp only [readDerefProjectedV2, show isUnsizedTy ty_3 = false from rfl,
    recordLayout, zero, layout field, widthLayout, h.found,
    room h (off := 0) (len := 48) (by decide), Nat.zero_add, small,
    loadPlaceLeafAtV2, aligned, indirect h field]
  rfl

-- LeafAccessor::new takes both options by value. Each copy reads the full
-- 16 bytes and checks their provenance, including the inactive payload.
theorem load (h : Ready d s) (live : Live s x t) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_3))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem tm dst tys ls ts opt
      (.use (.copy ⟨1, [.deref, .field field.index opt]⟩))
      (width (field.width d)) (widthTag (field.width d)) (fun _ => True) := by
  intro st mem
  let ⟨y, access, ok, more⟩ :=
    WriterHeap.read (s := st) rules (mem.symm ▸ live.valid)
      (mem.symm ▸ h.recordAlloc) live.builder (bound field)
  have clean : tbCheckMemProvOk s.mem 2 field.offset 16 opt
      (width (field.width d)) = true := by
    unfold tbCheckMemProvOk
    rw [h.found]
    exact LeafRecord.widthProv (plain h field)
  have copied : readPlaceTb tys ls ts (x.apply st) false
      ⟨1, [.deref, .field field.index opt]⟩ =
        .ok (opt, some (width (field.width d)), widthTag (field.width d),
          ls, ts, y.apply st) := by
    dsimp only [readPlaceTb]
    rw [ty, val, tv]
    simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
      consResolvedProjV2, tbCheckDowncastProjs, projsHaveDowncastV2,
      Bool.not_false, ite_true, ite_bool_false (b := false) rfl,
      show (x.apply st).mem = s.mem from mem, readWidth h field ty val,
      builder, List.isEmpty, layout field, Option.getD, tbExtractPtrTag?, tag,
      zero, Nat.zero_add, tbCommitMemRead, widthLayout, access,
      show (y.apply st).mem = s.mem from mem, clean]
    rw [← mem]
    cases field.width d <;> rfl
  refine ⟨y, ?_, mem ▸ ok, more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [copied]
  cases field.width d <;> rfl

private theorem optionRef (h : Ready d s) (field : Field) :
    loadOptionRefV2 s.mem .shared usize (ptr field.offset) =
      .ok ((field.width d).map Spec.word) := by
  simp only [loadOptionRefV2, validWidth h field, position, indirect h field]
  rfl

private theorem tagClean (h : Ready d s) (field : Field)
    (a : Allocation) (found : findAllocation 2 s.mem.allocations = some a) :
    tbBytesHaveNoProv ((a.bytes.drop
      (ptr field.offset).offsetBytes.toNat).take 8) = true := by
  rw [h.found] at found
  cases found
  change tbBytesHaveNoProv
    ((d.bs.drop (UInt64.ofNat field.offset).toNat).take 8) = true
  rw [position, ← V2Memory.Internal.list_take_take_le 8 16 _ (by decide),
    (plain h field).tag (fitsWidth h field)]
  rfl

-- Both core calls protect the whole option, read just its eight tag bytes
-- through the protected reference and release the protector on return.
private theorem test (h : Ready d s) (valid : WriterHeap.Valid s.mem x)
    (field : Field) (reader : (x.path 2).reader t) (dst : Nat)
    {op : CoreCallOp} {b : Bool}
    (kind : op = .optionIsSome usize ∨ op = .optionIsNone usize)
    (result : execCoreCallOpWithMemOutcome s.mem op
      [(refOpt, .ptr (ptr field.offset))] .bool = .ok (.bool b) s.mem) :
    Calls x s.mem tm dst {} op [(refOpt, .ptr (ptr field.offset))] [tag t]
      .bool (.bool b) .none := by
  intro st mem
  have found := h.recordAlloc
  have clean := tagClean h field
  rw [← mem] at valid found clean result ⊢
  let ⟨y, start, validY, active⟩ := beginCall (p := ptr field.offset)
    (len := 16) tm opt none valid found (.inr reader) rfl rfl
    (by cases field <;> decide)
  let ⟨z, readInt, validZ, more⟩ := readIntegerBytes (p := ptr field.offset)
    (len := 8) validY found (.inr active.tagged) rfl
    (by cases field <;> decide) clean
  let ⟨w, finish, validW, kept, _⟩ :=
    endCall valid validZ (active.extend more) (.bool b) .none
  refine ⟨w, ?_, validW, kept⟩
  dsimp only [Option.elim] at start
  cases kind with
  | inl eq | inr eq =>
    subst op
    dsimp only [execCoreCallTb]
    rw [widthLayout, start]
    dsimp only
    rw [ite_bool_false (b := Nat.beq 16 0) rfl,
      ite_bool_true (b := MirTy.beq opt (.option usize) ||
        MirTy.beq opt (.option (.vec (.int .i8 false)))) rfl,
      show IntWidth.isize.byteSize = 8 from rfl, readInt]
    dsimp only
    rw [show (z.apply st).mem = st.mem from rfl, result]
    exact finish

theorem isSome (h : Ready d s) (valid : WriterHeap.Valid s.mem x)
    (field : Field) (reader : (x.path 2).reader t) (dst : Nat) :
    Calls x s.mem tm dst {} (.optionIsSome usize)
      [(refOpt, .ptr (ptr field.offset))] [tag t]
      .bool (.bool (field.width d).isSome) .none := by
  refine test h valid field reader dst (.inl rfl) ?_
  have result := Anneal.MirSymExec.V2.ProgramExec.option_isSome
    (optionRef h field) rfl
  cases eq : field.width d <;> rw [eq] at result <;> exact result

theorem isNone (h : Ready d s) (valid : WriterHeap.Valid s.mem x)
    (field : Field) (reader : (x.path 2).reader t) (dst : Nat) :
    Calls x s.mem tm dst {} (.optionIsNone usize)
      [(refOpt, .ptr (ptr field.offset))] [tag t]
      .bool (.bool (field.width d).isNone) .none := by
  refine test h valid field reader dst (.inr rfl) ?_
  have result := Anneal.MirSymExec.V2.ProgramExec.option_isNone
    (optionRef h field) rfl
  cases eq : field.width d <;> rw [eq] at result <;> exact result

end EditWidth
