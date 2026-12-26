-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext
import PageInputProofs
import Anneal.MirSymExec.V2.Program.Tags

namespace BranchWidth
open Trusted.MirAst Trusted.MirSemantics TbTrace Anneal.MirWp
open BranchContext BranchMir BranchInput SharedHeap SharedFrame
open SharedUse SharedSteps Anneal.MirSymExec.V2.ProgramExec

variable {d : Data} {s u : StateTb} {x : Loans} {t k : Nat} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags}

-- The last declared field occupies the first 16 bytes of the accessor.
private abbrev alloc (d : Data) : Allocation := ⟨3, 3, .shared, d.bs, true⟩

private theorem receiverLayout : layoutOfTyV2 ty_2 = some ⟨32, 3⟩ := rfl

private theorem widthLayout : layoutOfTyV2 opt = some ⟨16, 3⟩ := rfl

private theorem wordLayout : layoutOfTyV2 usize = some ⟨8, 3⟩ := rfl

private theorem zeroOffset : (0 : UInt64).toNat = 0 := rfl

private theorem widthField :
    projectMemoryLayoutV2 ty_2 [.field 2 opt] = .ok (opt, 0) := rfl

private theorem find (h : Ready d s) :
    findAllocation 3 s.mem.allocations = some (alloc d) := by
  rw [h.mem, h.caller]
  rfl

private theorem room (h : Ready d s) (off size : Nat)
    (bound : off + size ≤ 32) :
    isInBounds (alloc d) off size = true := by
  change Nat.ble (off + size) d.bs.length = true
  rw [h.stored.length]
  exact Nat.ble_eq_true_of_le bound

private theorem bytes (h : Ready d s) :
    readBytes s.mem ⟨3, 0⟩ 16 3 = .ok (d.bs.take 16) :=
  readBytes_ok_of_alloc (place := ⟨3, 0⟩) (find h) rfl
    (room h 0 16 (by decide)) rfl

private theorem decoded (h : Ready d s) :
    decodeValV2 profileV2TargetEndian opt (d.bs.take 16) =
      .ok (some (PageInput.width d.c.keyWidth)) := by
  let ⟨bs, enc, _, dec⟩ := (readable_int_option .isize false
    (d.c.keyWidth.map Spec.word) (PageInput.width_ok
      h.fields.keys.fixedWidth)).1.2.2
  have same : d.bs.take 16 = bs := Except.ok.inj (h.stored.key.symm.trans enc)
  rw [same]
  exact dec

private theorem load (h : Ready d s) :
    loadIndirectV2 s.mem opt ⟨3, 0⟩ =
      .ok (some (PageInput.width d.c.keyWidth)) := by
  simp only [loadIndirectV2, widthLayout, bytes h]
  exact decoded h

private theorem getWidth (h : Ready d s)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor))) :
    readPlaceV2 tys ls s.mem false ⟨1, [.deref, .field 2 opt]⟩ =
      .ok (opt, some (PageInput.width d.c.keyWidth), ls, s.mem) := by
  dsimp only [readPlaceV2]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr accessor))
    [.field 2 opt] = _
  simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
    receiverLayout, zeroOffset, widthField, widthLayout, find h,
    room h 0 32 (by decide), Nat.add_zero, loadPlaceLeafAtV2,
    show underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field 2 opt] = none from rfl, load h]
  rfl

/-- The place mention checks that the width can be loaded. It leaves the
borrow trees unchanged. -/
theorem mention {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    (h : Ready d s) (mem : u.mem = s.mem) (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.placeMention ⟨1, [.deref, .field 2 opt]⟩))
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (next : Runs p mi post (advance f rest u f.frame.locals f.localTags)) :
    Runs p mi post u := by
  have read := getWidth h ty val
  rw [← mem] at read
  refine .step ?_ next
  have touch : tbTouchIndexProjs b.locals f.frame.locals u
      [.deref, .field 2 opt] = .ok u := rfl
  have resolve : resolveIndexProjsV2 b.locals f.frame.locals u.mem
      [.deref, .field 2 opt] = .ok [.deref, .field 2 opt] := rfl
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, ty, val, tv, touch, resolve, tbReadDerefPtrInfo,
    readSlotValTb, slot, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_true, read]
  rfl

private theorem someBytes {n : Nat} (h : Ready d s)
    (present : d.c.keyWidth = some n) :
    ∃ bs, d.bs.take 16 = someTag .isize ++ bs ∧ tbBytesHaveNoProv bs = true ∧
      decodeValV2 profileV2TargetEndian usize bs =
        .ok (some (Spec.word n)) := by
  have ok := SharedArith.word_ok (h.fields.keys.fixedWidth _ present)
  let ⟨bs, enc, _, dec⟩ := Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int ok
  change encodeValV2 profileV2TargetEndian usize (Spec.word n) = .ok bs at enc
  refine ⟨bs, ?_, ?_, dec⟩
  · have key := h.stored.key
    rw [present] at key
    change (if !checkValV2 (Spec.word n) usize then
      Except.error FaultKind.unsupported
    else match encodeValV2 profileV2TargetEndian usize (Spec.word n) with
      | .error e => .error e
      | .ok payload => .ok (someTag .isize ++ payload)) = _ at key
    rw [ok, enc] at key
    exact Except.ok.inj key.symm
  · change (if !checkValV2 (Spec.word n) usize then
      Except.error FaultKind.unsupported
    else encodeVal profileV2TargetEndian usize (Spec.word n)) = .ok bs at enc
    unfold encodeVal at enc
    rw [ok, show checkVal (Spec.word n) usize = true from ok] at enc
    rw [← Except.ok.inj enc]
    rfl

private theorem tagBytes (h : Ready d s) :
    (d.bs.take 16).take 8 =
      (encodeUInt profileV2TargetEndian 8 d.c.keyWidth.isSome.toNat).map
        (fun b => AllocByte.init b none) := by
  cases eq : d.c.keyWidth with
  | none =>
    have key := h.stored.key
    rw [eq] at key
    have data : d.bs.take 16 = (encodeUInt profileV2TargetEndian 8 0).map
        (fun b => AllocByte.init b none) ++ List.replicate 8 .uninit :=
      Except.ok.inj key.symm
    rw [data]
    rfl
  | some n =>
    let ⟨_, data, _, _⟩ := someBytes h eq
    rw [data]
    rfl

-- The interpreter fetches the whole option, but Tree Borrows checks only
-- the tag. The payload bytes may be uninitialized when the width is absent.
private theorem readTag {st : StateTb} (h : Ready d s) (live : Live s x t)
    (mem : st.mem = s.mem) :
    ∃ y, Valid s.mem y ∧ Extends x y ∧
      tbReadMemDiscriminant (x.apply st) 3 0 (some t) opt (.int .isize true) =
        .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 d.c.keyWidth.isSome.toNat⟩,
          y.apply st) ∧
      (d.c.keyWidth.isSome = true →
        tbDowncastOptionTag (x.apply st) 3 0 (some t) usize 8 =
          .ok (y.apply st)) := by
  have found := h.receiver
  have valid := live.valid
  rw [← mem] at found valid ⊢
  let ⟨y, access, ok, grows⟩ := SharedUse.read (off := 0) (len := 8)
    SharedRules.shared valid found live.self (by decide)
  have data : readBytes (x.apply st).mem ⟨3, 0⟩ 16 3 = .ok (d.bs.take 16) :=
    mem.symm ▸ bytes h
  refine ⟨y, ok, grows, ?_, ?_⟩
  · dsimp only [tbReadMemDiscriminant, usize]
    simp only [show optionSomeOffsetV2 usize = some 8 from rfl,
      widthLayout, data, Nat.add_zero, access, List.drop_zero, tagBytes h]
    cases d.c.keyWidth.isSome <;> rfl
  · intro active
    dsimp only [tbDowncastOptionTag, usize]
    simp only [widthLayout, data, Nat.add_zero, access]
    rw [List.drop_zero, tagBytes h, active]
    rfl

theorem discriminant (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} k tys ls ts (.int .isize true)
      (.discriminant ⟨1, [.deref, .field 2 opt]⟩)
      (.scalar ⟨.isize, true, BitVec.ofNat 128 d.c.keyWidth.isSome.toNat⟩)
      .none (fun _ => True) := by
  intro st mem
  let ⟨y, ok, grows, disc, _⟩ := readTag h live mem
  have found : findAllocation 3 (x.apply st).mem.allocations = some (alloc d) :=
    mem.symm ▸ find h
  have proj : projectMemoryPlaceTb (x.apply st) 3 (some t) 0 ty_2 []
      [.field 2 opt] = .ok (opt, 0, x.apply st) := rfl
  refine ⟨y, ?_, ok, grows, trivial⟩
  dsimp only [evalRvalueTb]
  rw [ty, val, tv]
  simp only [Option.getD, tag, readSlotValTb, tbTouchIndexProjs,
    resolveIndexProjsV2, consResolvedProjV2, tbExtractPtrTag?,
    receiverLayout, zeroOffset, proj, widthLayout, found,
    room h 0 32 (by decide), disc]
  rfl

private abbrev payloadPath :=
  [ProjectionElem.field 2 opt, .downcast 1, .field 0 usize]

private theorem dynamicPath : projectMemoryLayoutV2 ty_2 payloadPath =
    .error .unsupported := rfl

private theorem loadPayload {n : Nat} (h : Ready d s)
    (present : d.c.keyWidth = some n)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor))) :
    readPlaceV2 tys ls s.mem false ⟨1, .deref :: payloadPath⟩ =
        .ok (usize, some (Spec.word n), ls, s.mem) ∧
      tbCheckMemProvOk s.mem 3 8 8 usize (Spec.word n) = true := by
  let ⟨bs, data, clean, dec⟩ := someBytes h present
  have part : (d.bs.drop 8).take 8 = bs := by
    have eq := congrArg (List.drop 8) data
    rw [V2Memory.Internal.list_take_drop] at eq
    exact eq
  refine ⟨?_, ?_⟩
  · have proj : projectMemoryPlaceV2 s.mem 3 0 ty_2 [] payloadPath =
        .ok (usize, 8) := by
      change projectMemoryPlaceAuxV2 s.mem 3 0 none ty_2 [.field 2 opt]
        [.downcast 1, .field 0 usize] = _
      rw [projectMemoryPlaceAuxV2, widthField]
      dsimp only
      rw [show downcastAlignAtV2 none ty_2 [.field 2 opt] = none from rfl]
      dsimp only [loadOptAlignV2]
      rw [Nat.add_zero, load h, present]
      rfl
    have read : readBytes s.mem ⟨3, 8⟩ 8 3 = .ok ((d.bs.drop 8).take 8) :=
      readBytes_ok_of_alloc (place := ⟨3, 8⟩) (find h) rfl
        (room h 8 8 (by decide)) rfl
    have get : loadIndirectV2 s.mem usize ⟨3, 8⟩ =
        .ok (some (Spec.word n)) := by
      simp only [loadIndirectV2, wordLayout, read, part]
      exact dec
    dsimp only [readPlaceV2]
    rw [ty, val]
    change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr accessor))
      payloadPath = _
    simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
      receiverLayout, zeroOffset, dynamicPath, proj, wordLayout, find h,
      room h 0 32 (by decide), loadPlaceLeafAtV2,
      show underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
        (.deref :: payloadPath) = none from rfl, get]
    rfl
  · unfold tbCheckMemProvOk
    rw [find h]
    change tbBytesHaveNoProv ((d.bs.drop 8).take 8) = true
    rw [part]
    exact clean

private theorem projectPayload {st next : StateTb}
    (active : tbDowncastOptionTag st 3 0 (some t) usize 8 = .ok next) :
    projectMemoryPlaceTb st 3 (some t) 0 ty_2 [] payloadPath =
      .ok (usize, 8, next) := by
  change (match tbDowncastOptionTag st 3 0 (some t) usize 8 with
    | .error k => Except.error k
    | .ok st' => .ok (usize, 8, st')) = _
  rw [active]

theorem payload {n : Nat} (h : Ready d s) (live : Live s x t)
    (present : d.c.keyWidth = some n)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} k tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 2 opt, .downcast 1, .field 0 usize]⟩))
      (Spec.word n) .none (fun _ => True) := by
  intro st mem
  have isSome : d.c.keyWidth.isSome = true := by rw [present]; rfl
  let ⟨y, ok, grows, _, active⟩ := readTag h live mem
  have first := projectPayload (active isSome)
  -- The interpreter projects twice. The second projection computes the
  -- address, but the first supplies the state for the payload access.
  let ⟨_, _, _, _, again⟩ := readTag h (live.extend ok grows) mem
  have second := projectPayload (again isSome)
  let ⟨z, access, validZ, more⟩ := SharedUse.read (s := st) (off := 8)
    (len := 8) SharedRules.shared (mem.symm ▸ ok) (mem.symm ▸ h.receiver)
    (grows.keep _ _ live.self) (by decide)
  let ⟨get, plain⟩ := loadPayload h present ty val
  have read : readPlaceV2 tys ls (y.apply st).mem false
      ⟨1, .deref :: payloadPath⟩ =
      .ok (usize, some (Spec.word n), ls, st.mem) := mem.symm ▸ get
  have clean : tbCheckMemProvOk (z.apply st).mem 3 8 8 usize (Spec.word n) =
      true := mem.symm ▸ plain
  have commit : tbCommitMemRead (y.apply st) st.mem usize 3 8
      (some t) (some (Spec.word n)) false = .ok (.none, z.apply st) := by
    dsimp only [tbCommitMemRead]
    rw [wordLayout]
    dsimp only
    rw [access]
    dsimp only
    rw [clean]
    rfl
  have copied : readPlaceTb tys ls ts (x.apply st) false
      ⟨1, .deref :: payloadPath⟩ =
      .ok (usize, some (Spec.word n), .none, ls, ts, z.apply st) := by
    dsimp only [readPlaceTb]
    rw [ty, val, tv]
    simp only [Option.getD, tag, readSlotValTb, tbTouchIndexProjs,
      resolveIndexProjsV2, consResolvedProjV2, tbExtractPtrTag?,
      tbCheckDowncastProjs, projsHaveDowncastV2, List.isEmpty, Bool.not_true,
      ite_bool_false (b := false) rfl, zeroOffset, first, read, dynamicPath,
      second, commit]
  refine ⟨z, ?_, mem ▸ validZ, grows.trans more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [copied]
  rfl

private theorem validWidth (h : Ready d s) :
    refValidInMem s.mem .shared opt (.ptr accessor) = .ok () := by
  rw [h.mem, h.caller]
  let m := entryMemoryWithCaller (query d.page d.ws d.bs none).callerMem
  change (if !true || !Nat.ble 16 d.bs.length || !true then
      Except.error FaultKind.undefined
    else tbDecodeOwnedValid m false [3] opt (d.bs.take 16)) = _
  unfold tbDecodeOwnedValid
  rw [h.stored.length, decoded h]
  cases d.c.keyWidth <;> rfl

/-- The width has the same address as the accessor. Its shared loan
covers the option alone and receives its own tag. -/
theorem project (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x s.mem {} k tys ls ts refOpt
      (.ref .shared ⟨1, [.deref, .field 2 opt]⟩) (.ptr accessor)
      (tag x.next) (fun y => y.known 3 x.next) := by
  intro st mem
  let ⟨y, step, ok, grows, fresh⟩ :=
    borrow (s := st) (p := accessor) (len := 16) SharedRules.shared
      (mem.symm ▸ live.valid) (mem.symm ▸ h.receiver) live.self rfl (by decide)
  have valid : refValidInMemTb st.mem .shared opt (.ptr accessor) {} none [] =
      .ok () := by rw [mem]; exact validWidth h
  refine ⟨y, field_ref ?_ ?_ valid step, mem ▸ ok, grows, fresh⟩
  · rw [ty]
    rfl
  · have found : findAllocation 3 (x.apply st).mem.allocations =
        some (alloc d) := mem.symm ▸ find h
    unfold placeAddrTb
    rw [ty, val, tv]
    simp only [readSlotValTb, show isUnsizedTy ty_2 = false from rfl,
      receiverLayout, widthField, zeroOffset, found, room h 0 32 (by decide)]
    rfl

theorem isNone (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 3 t) (i : Nat) :
    Calls x s.mem {} i {} (.optionIsNone usize) [(refOpt, .ptr accessor)]
      [tag t] .bool (.bool d.c.keyWidth.isNone) .none := by
  intro st mem
  rw [← mem] at valid ⊢
  refine SharedOption.optionIsNone SharedRules.shared st x valid 3 32 t
    (mem.symm ▸ h.receiver) known accessor rfl (by decide) {} i _ ?_ ?_
  · intro a found
    rw [mem, find h] at found
    cases found
    change tbBytesHaveNoProv (d.bs.take 8) = true
    rw [← V2Memory.Internal.list_take_take_le 8 16 _ (by decide), tagBytes h]
    rfl
  · rw [mem]
    have got : loadOptionRefV2 s.mem .shared usize accessor =
        .ok (d.c.keyWidth.map Spec.word) := by
      simp only [loadOptionRefV2, validWidth h, zeroOffset, load h]
      rfl
    have call := option_isNone got rfl
    cases eq : d.c.keyWidth <;> rw [eq] at call <;> exact call

end BranchWidth
