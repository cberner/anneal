-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawContext
import WriterFrame
import Anneal.MirSymExec.V2.Program.Tags

namespace RawWidth
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open RawContext RawMir Spec PageInput WriterHeap
open SharedHeap (Found)
open SharedUse (usize opt refOpt)
open SharedSteps (ptr)
open LeafInput (builder)
open WriterSteps (Reads Calls)

variable {d : Data} {s u : StateTb} {x : Heap} {t dst : Nat} {w : Option Nat}
  {n i : Nat} {mode : Mutability} {tys : List MirTy} {ls : Slots}
  {ts : TbTrace.Tags} {tm : TbTypeMeta}

private theorem stored (h : Ready d s) (kind : d.kind = .branch w n i) :
    RawShape.Stored (.branch w n i) d.page d.bs :=
  kind ▸ h.stored

private theorem keyField (h : Ready d s) (kind : d.kind = .branch w n i) :
    fits w ∧ LeafRecord.Plain opt (width w) ((d.bs.drop 0).take 16) :=
  let ⟨fit, _, _, key, _⟩ := (stored h kind).fields
  ⟨fit, key⟩

private theorem branchAlloc (h : Ready d s) (kind : d.kind = .branch w n i) :
    Found s.mem 2 48 := by
  have a := h.recordAlloc
  rw [kind] at a
  exact a

private theorem room (h : Ready d s) (kind : d.kind = .branch w n i)
    (off len : Nat) (bound : off + len ≤ 48) :
    isInBounds ⟨2, 3, .mut, d.bs, true⟩ off len = true :=
  Nat.ble_eq_true_of_le
    (Nat.le_trans bound (Nat.le_of_eq (stored h kind).length.symm))

-- The width precedes the page slice in memory despite its field index.
private theorem layout :
    projectMemoryLayoutV2 ty_2 [.field 1 opt] = .ok (opt, 0) := rfl

private theorem recordLayout : layoutOfTyV2 ty_2 = some ⟨48, 3⟩ := rfl
private theorem widthLayout : layoutOfTyV2 opt = some ⟨16, 3⟩ := rfl
private theorem wordLayout : layoutOfTyV2 usize = some ⟨8, 3⟩ := rfl
private theorem zero : (0 : UInt64).toNat = 0 := rfl

private theorem bytes (h : Ready d s) (kind : d.kind = .branch w n i) :
    readBytes s.mem ⟨2, 0⟩ 16 3 = .ok (d.bs.take 16) :=
  readBytes_ok_of_alloc (place := ⟨2, 0⟩) h.found rfl
    (room h kind 0 16 (by decide)) rfl

private theorem load (h : Ready d s) (kind : d.kind = .branch w n i) :
    loadIndirectV2 s.mem opt ⟨2, 0⟩ = .ok (some (width w)) := by
  simp only [loadIndirectV2, widthLayout, bytes h kind]
  exact (keyField h kind).2.decoded

private theorem getWidth (h : Ready d s) (kind : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false ⟨1, [.deref, .field 1 opt]⟩ =
      .ok (opt, some (width w), ls, s.mem) := by
  dsimp only [readPlaceV2]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
    [.field 1 opt] = _
  simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
    recordLayout, zero, layout, widthLayout, h.found,
    room h kind 0 48 (by decide), Nat.add_zero, loadPlaceLeafAtV2,
    show underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field 1 opt] = none from rfl, load h kind]
  rfl

-- The place mention checks the load without changing the borrow tree.
theorem mention {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    (h : Ready d s) (kind : d.kind = .branch w n i) (mem : u.mem = s.mem)
    (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.placeMention ⟨1, [.deref, .field 1 opt]⟩))
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (next : Runs p mi post (advance f rest u f.frame.locals f.localTags)) :
    Runs p mi post u := by
  have read := getWidth h kind ty val
  rw [← mem] at read
  refine .step ?_ next
  have touch : tbTouchIndexProjs b.locals f.frame.locals u
      [.deref, .field 1 opt] = .ok u := rfl
  have resolve : resolveIndexProjsV2 b.locals f.frame.locals u.mem
      [.deref, .field 1 opt] = .ok [.deref, .field 1 opt] := rfl
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, ty, val, tv, touch, resolve, tbReadDerefPtrInfo,
    readSlotValTb, slot, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_true, read]
  rfl

private abbrev payloadPath :=
  [ProjectionElem.field 1 opt, .downcast 1, .field 0 usize]

private theorem dynamicPath :
    projectMemoryLayoutV2 ty_2 payloadPath = .error .unsupported := rfl

-- Discriminants and downcasts fetch 16 bytes. Tree Borrows checks only
-- the tag bytes, so the payload can remain uninitialized for None.
private theorem readTag {st : StateTb} (h : Ready d s) (live : Live s x t)
    (kind : d.kind = .branch w n i) (mem : st.mem = s.mem) :
    ∃ y, Valid s.mem y ∧ Preserves x y ∧
      tbReadMemDiscriminant (x.apply st) 2 0 (some t) opt (.int .isize true) =
        .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 w.isSome.toNat⟩,
          y.apply st) ∧
      (w.isSome = true →
        projectMemoryPlaceTb (x.apply st) 2 (some t) 0 ty_2 [] payloadPath =
          .ok (usize, 8, y.apply st)) := by
  let ⟨y, access, ok, grows⟩ := WriterHeap.read (s := st) (off := 0) (len := 8)
    rules (mem.symm ▸ live.valid) (mem.symm ▸ branchAlloc h kind)
    live.builder (by decide)
  have data : readBytes (x.apply st).mem ⟨2, 0⟩ 16 3 = .ok (d.bs.take 16) :=
    mem.symm ▸ bytes h kind
  let ⟨fit, key⟩ := keyField h kind
  have code := key.tag fit
  change (d.bs.take 16).take 8 = _ at code
  refine ⟨y, mem ▸ ok, grows, ?_, ?_⟩
  · dsimp only [tbReadMemDiscriminant, usize]
    simp only [show optionSomeOffsetV2 usize = some 8 from rfl,
      widthLayout, data, Nat.add_zero, access, List.drop_zero, code]
    cases w.isSome <;> rfl
  · intro present
    have active : tbDowncastOptionTag (x.apply st) 2 0 (some t) usize 8 =
        .ok (y.apply st) := by
      dsimp only [tbDowncastOptionTag, usize]
      simp only [widthLayout, data, Nat.add_zero, access]
      rw [List.drop_zero, code, present]
      rfl
    change (match tbDowncastOptionTag (x.apply st) 2 0 (some t) usize 8 with
      | .error k => Except.error k
      | .ok st' => .ok (usize, 8, st')) = _
    rw [active]

theorem discriminant (h : Ready d s) (live : Live s x t)
    (kind : d.kind = .branch w n i)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem tm dst tys ls ts (.int .isize true)
      (.discriminant ⟨1, [.deref, .field 1 opt]⟩)
      (.scalar ⟨.isize, true, BitVec.ofNat 128 w.isSome.toNat⟩)
      .none (fun _ => True) := by
  intro st mem
  let ⟨y, ok, grows, disc, _⟩ := readTag h live kind mem
  have found : findAllocation 2 (x.apply st).mem.allocations =
      some ⟨2, 3, .mut, d.bs, true⟩ := mem.symm ▸ h.found
  have proj : projectMemoryPlaceTb (x.apply st) 2 (some t) 0 ty_2 []
      [.field 1 opt] = .ok (opt, 0, x.apply st) := rfl
  refine ⟨y, ?_, ok, grows, trivial⟩
  dsimp only [evalRvalueTb]
  rw [ty, val, tv]
  simp only [Option.getD, tag, readSlotValTb, tbTouchIndexProjs,
    resolveIndexProjsV2, consResolvedProjV2, tbExtractPtrTag?,
    recordLayout, zero, proj, widthLayout, found, room h kind 0 48 (by decide),
    disc]
  rfl

private theorem loadPayload {k : Nat} (h : Ready d s)
    (kind : d.kind = .branch w n i) (present : w = some k)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false ⟨1, .deref :: payloadPath⟩ =
        .ok (usize, some (word k), ls, s.mem) ∧
      tbCheckMemProvOk s.mem 2 8 8 usize (word k) = true := by
  let ⟨fit, key⟩ := keyField h kind
  have data := key.payload fit present
  refine ⟨?_, ?_⟩
  · have proj : projectMemoryPlaceV2 s.mem 2 0 ty_2 [] payloadPath =
        .ok (usize, 8) := by
      change projectMemoryPlaceAuxV2 s.mem 2 0 none ty_2 [.field 1 opt]
        [.downcast 1, .field 0 usize] = _
      rw [projectMemoryPlaceAuxV2, layout]
      dsimp only
      rw [show downcastAlignAtV2 none ty_2 [.field 1 opt] = none from rfl]
      dsimp only [loadOptAlignV2]
      rw [Nat.add_zero, load h kind, present]
      rfl
    have read : readBytes s.mem ⟨2, 8⟩ 8 3 = .ok ((d.bs.drop 8).take 8) :=
      readBytes_ok_of_alloc (place := ⟨2, 8⟩) h.found rfl
        (room h kind 8 8 (by decide)) rfl
    have get : loadIndirectV2 s.mem usize ⟨2, 8⟩ = .ok (some (word k)) := by
      simp only [loadIndirectV2, wordLayout, read]
      exact data.decoded
    dsimp only [readPlaceV2]
    rw [ty, val]
    change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr builder))
      payloadPath = _
    simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
      recordLayout, zero, dynamicPath, proj, wordLayout, h.found,
      room h kind 0 48 (by decide), loadPlaceLeafAtV2,
      show underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
        (.deref :: payloadPath) = none from rfl, get]
    rfl
  · rw [tbCheckMemProvOk, h.found]
    exact data.clean

theorem payload {k : Nat} (h : Ready d s) (live : Live s x t)
    (kind : d.kind = .branch w n i) (present : w = some k)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem tm dst tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 1 opt, .downcast 1, .field 0 usize]⟩))
      (word k) .none (fun _ => True) := by
  intro st mem
  have isSome : w.isSome = true := by rw [present]; rfl
  let ⟨y, ok, grows, _, active⟩ := readTag h live kind mem
  -- readPlaceTb uses the first projection's state for the payload read.
  -- It repeats the projection to recover just the address.
  let ⟨_, _, _, _, again⟩ := readTag h (live.extend ok grows) kind mem
  let ⟨z, access, validZ, more⟩ := WriterHeap.read (s := st) (off := 8)
    (len := 8) rules (mem.symm ▸ ok) (mem.symm ▸ branchAlloc h kind)
    (grows.keep live.builder) (by decide)
  let ⟨get, plain⟩ := loadPayload h kind present ty val
  have read : readPlaceV2 tys ls (y.apply st).mem false
      ⟨1, .deref :: payloadPath⟩ = .ok (usize, some (word k), ls, st.mem) :=
    mem.symm ▸ get
  have clean : tbCheckMemProvOk (z.apply st).mem 2 8 8 usize (word k) = true :=
    mem.symm ▸ plain
  -- Rewrite the access before simplifying the provenance check. Rewriting
  -- under the match branches would introduce function extensionality.
  have commit : tbCommitMemRead (y.apply st) st.mem usize 2 8
      (some t) (some (word k)) false = .ok (.none, z.apply st) := by
    dsimp only [tbCommitMemRead]
    rw [wordLayout]
    dsimp only
    rw [access]
    dsimp only
    rw [clean]
    rfl
  have copied : readPlaceTb tys ls ts (x.apply st) false
      ⟨1, .deref :: payloadPath⟩ =
      .ok (usize, some (word k), .none, ls, ts, z.apply st) := by
    dsimp only [readPlaceTb]
    rw [ty, val, tv]
    simp only [Option.getD, tag, readSlotValTb, tbTouchIndexProjs,
      resolveIndexProjsV2, consResolvedProjV2, tbExtractPtrTag?,
      tbCheckDowncastProjs, projsHaveDowncastV2, List.isEmpty, Bool.not_true,
      ite_bool_false (b := false) rfl, zero, active isSome, read, dynamicPath,
      again isSome, commit]
  refine ⟨z, ?_, mem ▸ validZ, grows.trans more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [copied]
  rfl

private theorem tagClean (h : Ready d s) (kind : d.kind = .branch w n i)
    (a : Allocation) (found : findAllocation 2 s.mem.allocations = some a) :
    tbBytesHaveNoProv ((a.bytes.drop (ptr 0).offsetBytes.toNat).take 8) =
      true := by
  rw [h.found] at found
  cases found
  let ⟨fit, key⟩ := keyField h kind
  change tbBytesHaveNoProv ((d.bs.drop 0).take 8) = true
  rw [← V2Memory.Internal.list_take_take_le 8 16 _ (by decide), key.tag fit]
  rfl

private theorem outcome (h : Ready d s) (kind : d.kind = .branch w n i) :
    execCoreCallOpWithMemOutcome s.mem (.optionIsNone usize)
      [(refOpt, .ptr (ptr 0))] .bool = .ok (.bool w.isNone) s.mem := by
  have valid : refValidInMem s.mem .shared opt (.ptr (ptr 0)) = .ok () := by
    simp only [refValidInMem, widthLayout, h.found,
      show (UInt64.ofNat 0).toNat = 0 from rfl, room h kind 0 16 (by decide),
      show isAligned ⟨2, 3, .mut, d.bs, true⟩ 0 3 = true from rfl,
      (keyField h kind).2.decoded]
    cases w <;> rfl
  have got : loadOptionRefV2 s.mem .shared usize (ptr 0) =
      .ok (w.map word) := by
    simp only [loadOptionRefV2, valid, show (UInt64.ofNat 0).toNat = 0 from rfl,
      load h kind]
    rfl
  have call := Anneal.MirSymExec.V2.ProgramExec.option_isNone got rfl
  cases w <;> exact call

-- Both key_section_start and write_nth_key protect all 16 bytes for
-- is_none. The call reads the tag and releases the temporary protector.
theorem isNone (h : Ready d s) (valid : Valid s.mem x)
    (kind : d.kind = .branch w n i) (reader : (x.path 2).reader t) (dst : Nat) :
    Calls x s.mem tm dst {} (.optionIsNone usize) [(refOpt, .ptr (ptr 0))]
      [tag t] .bool (.bool w.isNone) .none := by
  intro st mem
  have found := branchAlloc h kind
  have clean := tagClean h kind
  have result := outcome h kind
  rw [← mem] at valid found clean result ⊢
  let ⟨y, start, validY, active⟩ := beginCall (p := ptr 0) (len := 16)
    tm opt none valid found (.inr reader) rfl rfl (by decide)
  let ⟨z, readInt, validZ, more⟩ := readIntegerBytes (p := ptr 0) (len := 8)
    validY found (.inr active.tagged) rfl (by decide) clean
  let ⟨out, finish, validOut, kept, _⟩ := endCall valid validZ
    (active.extend more) (.bool w.isNone) .none
  refine ⟨out, ?_, validOut, kept⟩
  dsimp only [Option.elim] at start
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

end RawWidth
