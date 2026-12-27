-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import WriterFrame
import Anneal.MirSymExec.V2.Program.Tags

namespace LeafWidth
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open LeafContext LeafInput LeafMir LeafBuild Spec PageInput WriterHeap
open WriterSteps (Reads Calls)
open SharedUse (usize opt refOpt)
open SharedSteps (ptr)

-- The page slice is field 0 at byte 32. The two width fields occupy the
-- preceding 32 bytes of the builder.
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
  | .key => d.c.keyWidth
  | .value => d.c.valueWidth

variable {d : Data} {s u : StateTb} {x : Heap} {t dst self : Nat}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags} {mode : Mutability}
  {tm : TbTypeMeta}

private theorem plain (h : Ready d s) (field : Field) :
    LeafRecord.Plain opt (width (field.width d))
      ((d.bs.drop field.offset).take 16) := by
  cases field with
  | key => exact h.stored.key
  | value => exact h.stored.value

private theorem fitsWidth (h : Ready d s) (field : Field) :
    fits (field.width d) := by
  cases field with
  | key => exact h.stored.keyFits
  | value => exact h.stored.valueFits

private theorem layout (field : Field) :
    projectMemoryLayoutV2 ty_2 [.field field.index opt] =
      .ok (opt, field.offset) := by cases field <;> rfl

private theorem offsetFits (field : Field) :
    Nat.blt field.offset (Nat.pow 2 64) = true := by cases field <;> rfl

private theorem recordLayout : layoutOfTyV2 ty_2 = some ⟨72, 3⟩ := rfl
private theorem widthLayout : layoutOfTyV2 opt = some ⟨16, 3⟩ := rfl
private theorem wordLayout : layoutOfTyV2 usize = some ⟨8, 3⟩ := rfl
private theorem zero : (0 : UInt64).toNat = 0 := rfl

private abbrev alloc (d : Data) : Allocation := ⟨2, 3, .mut, d.bs, true⟩

private theorem room (h : Ready d s) (off len : Nat)
    (bound : off + len ≤ 72) : isInBounds (alloc d) off len = true := by
  change Nat.ble (off + len) d.bs.length = true
  rw [h.stored.length]
  exact Nat.ble_eq_true_of_le bound

private theorem bytes (h : Ready d s) (field : Field) :
    readBytes s.mem ⟨2, field.offset⟩ 16 3 =
      .ok ((d.bs.drop field.offset).take 16) :=
  readBytes_ok_of_alloc (place := ⟨2, field.offset⟩) h.found rfl
    (room h field.offset 16 (by cases field <;> decide))
    (by cases field <;> rfl)

private theorem load (h : Ready d s) (field : Field) :
    loadIndirectV2 s.mem opt ⟨2, field.offset⟩ =
      .ok (some (width (field.width d))) := by
  simp only [loadIndirectV2, widthLayout, bytes h field]
  exact (plain h field).decoded

private theorem position (field : Field) :
    (UInt64.ofNat field.offset).toNat = field.offset := by
  cases field <;> rfl

theorem validWidth (h : Ready d s) (field : Field) :
    refValidInMem s.mem .shared opt (.ptr (ptr field.offset)) = .ok () := by
  have align : isAligned (alloc d) field.offset 3 = true := by
    cases field <;> rfl
  simp only [refValidInMem, widthLayout, h.found, position, align,
    room h field.offset 16 (by cases field <;> decide),
    (plain h field).decoded]
  cases field.width d <;> rfl

private theorem getWidth (h : Ready d s) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys self = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls self = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false ⟨self, [.deref, .field field.index opt]⟩ =
      .ok (opt, some (width (field.width d)), ls, s.mem) := by
  have aligned : underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field field.index opt] = none := by cases field <;> rfl
  dsimp only [readPlaceV2]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
    [.field field.index opt] = _
  simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
    recordLayout, zero, layout field, widthLayout, h.found,
    room h 0 72 (by decide), Nat.zero_add, offsetFits field,
    loadPlaceLeafAtV2, aligned, load h field]
  rfl

-- A place mention checks that the option can be loaded. It leaves the
-- borrow tree unchanged, including when the payload is uninitialized.
theorem mention {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    (h : Ready d s) (field : Field) (mem : u.mem = s.mem)
    (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.placeMention ⟨self, [.deref, .field field.index opt]⟩))
    (ty : Trusted.MirSemantics.getElem? b.locals self = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals self =
      some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? f.localTags self = some (tag t))
    (next : Runs p mi post (advance f rest u f.frame.locals f.localTags)) :
    Runs p mi post u := by
  have read := getWidth h field ty val
  rw [← mem] at read
  refine .step ?_ next
  have touch : tbTouchIndexProjs b.locals f.frame.locals u
      [.deref, .field field.index opt] = .ok u := rfl
  have resolve : resolveIndexProjsV2 b.locals f.frame.locals u.mem
      [.deref, .field field.index opt] =
        .ok [.deref, .field field.index opt] := rfl
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, ty, val, tv, touch, resolve, tbReadDerefPtrInfo,
    readSlotValTb, slot, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_true, read]
  rfl

-- The interpreter fetches 16 bytes. Both discriminant reads and downcasts
-- check access and provenance only on the eight tag bytes.
private theorem readTag {st : StateTb} (h : Ready d s) (live : Live s x t)
    (field : Field) (mem : st.mem = s.mem) :
    ∃ y, Valid s.mem y ∧ Preserves x y ∧
      tbReadMemDiscriminant (x.apply st) 2 field.offset (some t) opt
        (.int .isize true) =
        .ok (.scalar ⟨.isize, true, BitVec.ofNat 128
          (field.width d).isSome.toNat⟩, y.apply st) ∧
      ((field.width d).isSome = true →
        tbDowncastOptionTag (x.apply st) 2 field.offset (some t) usize 8 =
          .ok (y.apply st)) := by
  let ⟨y, access, ok, grows⟩ := WriterHeap.read (s := st)
    (off := field.offset) (len := 8) rules (mem.symm ▸ live.valid)
    (mem.symm ▸ h.recordAlloc) live.builder (by cases field <;> decide)
  have data : readBytes (x.apply st).mem ⟨2, field.offset⟩ 16 3 =
      .ok ((d.bs.drop field.offset).take 16) := mem.symm ▸ bytes h field
  have code := (plain h field).tag (fitsWidth h field)
  refine ⟨y, mem ▸ ok, grows, ?_, ?_⟩
  · dsimp only [tbReadMemDiscriminant, usize]
    simp only [show optionSomeOffsetV2 usize = some 8 from rfl,
      widthLayout, data, Nat.add_zero, access, List.drop_zero, code]
    cases (field.width d).isSome <;> rfl
  · intro someTag
    dsimp only [tbDowncastOptionTag, usize]
    simp only [widthLayout, data, Nat.add_zero, access]
    rw [List.drop_zero, code, someTag]
    rfl

theorem discriminant (h : Ready d s) (live : Live s x t) (field : Field)
    (ty : Trusted.MirSemantics.getElem? tys self = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls self = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts self = some (tag t)) :
    Reads x s.mem tm dst tys ls ts (.int .isize true)
      (.discriminant ⟨self, [.deref, .field field.index opt]⟩)
      (.scalar ⟨.isize, true, BitVec.ofNat 128 (field.width d).isSome.toNat⟩)
      .none (fun _ => True) := by
  intro st mem
  let ⟨y, ok, grows, disc, _⟩ := readTag h live field mem
  have found : findAllocation 2 (x.apply st).mem.allocations = some (alloc d) :=
    mem.symm ▸ h.found
  have proj : projectMemoryPlaceTb (x.apply st) 2 (some t) 0 ty_2 []
      [.field field.index opt] = .ok (opt, field.offset, x.apply st) := by
    cases field <;> rfl
  refine ⟨y, ?_, ok, grows, trivial⟩
  dsimp only [evalRvalueTb]
  rw [ty, val, tv]
  simp only [Option.getD, tag, readSlotValTb, tbTouchIndexProjs,
    resolveIndexProjsV2, consResolvedProjV2, tbExtractPtrTag?,
    recordLayout, zero, proj, widthLayout, found,
    room h 0 72 (by decide), offsetFits field, disc]
  rfl

private abbrev payloadPath (field : Field) :=
  [ProjectionElem.field field.index opt, .downcast 1, .field 0 usize]

private theorem dynamic (field : Field) :
    projectMemoryLayoutV2 ty_2 (payloadPath field) = .error .unsupported := by
  cases field <;> rfl

private theorem loadPayload {n : Nat} (h : Ready d s) (field : Field)
    (present : field.width d = some n)
    (ty : Trusted.MirSemantics.getElem? tys self = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls self = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false ⟨self, .deref :: payloadPath field⟩ =
        .ok (usize, some (word n), ls, s.mem) ∧
      tbCheckMemProvOk s.mem 2 (field.offset + 8) 8 usize (word n) = true := by
  have data := (plain h field).payload (fitsWidth h field) present
  refine ⟨?_, ?_⟩
  · have proj : projectMemoryPlaceV2 s.mem 2 0 ty_2 [] (payloadPath field) =
        .ok (usize, field.offset + 8) := by
      change projectMemoryPlaceAuxV2 s.mem 2 0 none ty_2
        [.field field.index opt] [.downcast 1, .field 0 usize] = _
      rw [projectMemoryPlaceAuxV2, layout field]
      dsimp only
      rw [show downcastAlignAtV2 none ty_2 [.field field.index opt] = none
        from by cases field <;> rfl]
      dsimp only [loadOptAlignV2]
      rw [Nat.zero_add, load h field, present]
      rfl
    have read : readBytes s.mem ⟨2, field.offset + 8⟩ 8 3 =
        .ok ((d.bs.drop (field.offset + 8)).take 8) :=
      readBytes_ok_of_alloc (place := ⟨2, field.offset + 8⟩) h.found rfl
        (room h (field.offset + 8) 8 (by cases field <;> decide))
        (by cases field <;> rfl)
    have get : loadIndirectV2 s.mem usize ⟨2, field.offset + 8⟩ =
        .ok (some (word n)) := by
      simp only [loadIndirectV2, wordLayout, read]
      exact data.decoded
    have aligned : underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
        (.deref :: payloadPath field) = none := by cases field <;> rfl
    have small : Nat.blt (field.offset + 8) (Nat.pow 2 64) = true := by
      cases field <;> rfl
    dsimp only [readPlaceV2]
    rw [ty, val]
    change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
      (payloadPath field) = _
    simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
      recordLayout, zero, dynamic field, proj, wordLayout, h.found,
      room h 0 72 (by decide), small, loadPlaceLeafAtV2, aligned, get]
    rfl
  · unfold tbCheckMemProvOk
    rw [h.found]
    exact data.clean

private theorem projectPayload {st next : StateTb} (field : Field)
    (active : tbDowncastOptionTag st 2 field.offset (some t) usize 8 =
      .ok next) :
    projectMemoryPlaceTb st 2 (some t) 0 ty_2 [] (payloadPath field) =
      .ok (usize, field.offset + 8, next) := by
  change projectMemoryPlaceTb st 2 (some t) 0 ty_2 [.field field.index opt]
    [.downcast 1, .field 0 usize] = _
  rw [projectMemoryPlaceTb, layout field]
  dsimp only
  rw [Nat.zero_add, show optionSomeOffsetV2 usize = some 8 from rfl]
  dsimp only
  rw [active]
  rfl

theorem payload {n : Nat} (h : Ready d s) (live : Live s x t) (field : Field)
    (present : field.width d = some n)
    (ty : Trusted.MirSemantics.getElem? tys self = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls self = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts self = some (tag t)) :
    Reads x s.mem tm dst tys ls ts usize
      (.use (.copy ⟨self, [.deref, .field field.index opt, .downcast 1,
        .field 0 usize]⟩))
      (word n) .none (fun _ => True) := by
  intro st mem
  have isSome : (field.width d).isSome = true := by rw [present]; rfl
  let ⟨y, ok, grows, _, active⟩ := readTag h live field mem
  have first := projectPayload field (active isSome)
  -- The second projection supplies the address. The payload access
  -- starts from the state returned by the first projection.
  let ⟨_, _, _, _, again⟩ := readTag h (live.extend ok grows) field mem
  have second := projectPayload field (again isSome)
  let ⟨z, access, validZ, more⟩ := WriterHeap.read (s := st)
    (off := field.offset + 8) (len := 8) rules (mem.symm ▸ ok)
    (mem.symm ▸ h.recordAlloc) (grows.keep live.builder)
    (by cases field <;> decide)
  let ⟨get, plainWord⟩ := loadPayload h field present ty val
  have read : readPlaceV2 tys ls (y.apply st).mem false
      ⟨self, .deref :: payloadPath field⟩ =
      .ok (usize, some (word n), ls, st.mem) := mem.symm ▸ get
  have clean : tbCheckMemProvOk (z.apply st).mem 2 (field.offset + 8) 8 usize
      (word n) = true := mem.symm ▸ plainWord
  have commit : tbCommitMemRead (y.apply st) st.mem usize 2 (field.offset + 8)
      (some t) (some (word n)) false = .ok (.none, z.apply st) := by
    dsimp only [tbCommitMemRead]
    rw [wordLayout]
    dsimp only
    rw [access]
    dsimp only
    rw [clean]
    rfl
  have copied : readPlaceTb tys ls ts (x.apply st) false
      ⟨self, .deref :: payloadPath field⟩ =
        .ok (usize, some (word n), .none, ls, ts, z.apply st) := by
    dsimp only [readPlaceTb]
    rw [ty, val, tv]
    simp only [Option.getD, tag, readSlotValTb, tbTouchIndexProjs,
      resolveIndexProjsV2, consResolvedProjV2, tbExtractPtrTag?,
      tbCheckDowncastProjs, projsHaveDowncastV2, List.isEmpty, Bool.not_true,
      ite_bool_false (b := false) rfl, zero, first, read, dynamic field,
      second, commit]
  refine ⟨z, ?_, mem ▸ validZ, grows.trans more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [copied]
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

private theorem outcome (h : Ready d s) (field : Field) :
    execCoreCallOpWithMemOutcome s.mem (.optionIsNone usize)
      [(refOpt, .ptr (ptr field.offset))] .bool =
      .ok (.bool (field.width d).isNone) s.mem := by
  have got : loadOptionRefV2 s.mem .shared usize (ptr field.offset) =
      .ok ((field.width d).map word) := by
    simp only [loadOptionRefV2, validWidth h field, position, load h field]
    rfl
  have call := Anneal.MirSymExec.V2.ProgramExec.option_isNone got rfl
  cases eq : field.width d <;> rw [eq] at call <;> exact call

-- The call protects the entire shared option, reads its discriminant
-- through the new tag and releases the protector before returning.
theorem isNone (h : Ready d s) (valid : Valid s.mem x) (field : Field)
    (reader : (x.path 2).reader t) (dst : Nat) :
    Calls x s.mem tm dst {} (.optionIsNone usize)
      [(refOpt, .ptr (ptr field.offset))] [tag t]
      .bool (.bool (field.width d).isNone) .none := by
  intro st mem
  have found := h.recordAlloc
  have clean := tagClean h field
  have result := outcome h field
  rw [← mem] at valid found clean result ⊢
  let ⟨y, start, validY, active⟩ := beginCall (p := ptr field.offset)
    (len := 16) tm opt none valid found (.inr reader) rfl rfl
    (by cases field <;> decide)
  let ⟨z, readInt, validZ, more⟩ := readIntegerBytes (p := ptr field.offset)
    (len := 8) validY found (.inr active.tagged) rfl
    (by cases field <;> decide) clean
  let ⟨w, finish, validW, kept, _⟩ := endCall valid validZ (active.extend more)
    (.bool (field.width d).isNone) .none
  refine ⟨w, ?_, validW, kept⟩
  dsimp only [Option.elim] at start
  dsimp only [execCoreCallTb]
  rw [widthLayout, start]
  dsimp only
  rw [ite_bool_false (b := Nat.beq 16 0) rfl,
    ite_bool_true (b := MirTy.beq opt opt ||
      MirTy.beq opt (.option (.vec (.int .i8 false)))) rfl,
    show IntWidth.isize.byteSize = 8 from rfl, readInt]
  dsimp only
  rw [show (z.apply st).mem = st.mem from rfl, result]
  exact finish

end LeafWidth
