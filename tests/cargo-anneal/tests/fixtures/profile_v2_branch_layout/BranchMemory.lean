-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext
import BranchReceiver

namespace BranchMemory
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame
open SharedGet SharedRules PageInput

variable {d : Data} {s : StateTb} {x : Loans} {t pg root : Nat}

private theorem findWrapper (h : Backing d s pg) :
    findAllocation 2 s.mem.allocations = some ⟨2, 3, .shared, d.ws, true⟩ := by
  rw [h.mem]
  exact h.wrap

-- The wrapper and accessor do not change the allocation behind the slice.
private theorem pageValid (h : Backing d s pg) :
    refValidInMemTb s.mem .shared (.slice byte) (view d.page) {} none [] =
      .ok () := by
  change refValidInMem s.mem .shared (.slice byte) (view d.page) = _
  apply refValidInMem_of_sliceCheck (v := view d.page)
  dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck, base]
  rw [h.find]
  exact sliceCheck_of_refValidInMem (supply .shared h.small).2.1

private theorem receiverValid (h : Backing d s pg) :
    entryRefsValidTb {} s.mem 1 [.ref .shared ty_0] [.ptr wrapper] [] =
      true ∧
      ownedTreeOkWithVTablesV2 [] s.mem [.ref .shared ty_0] [.ptr wrapper] = true ∧
      spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 1
        [.ref .shared ty_0] [.ptr wrapper] []) = true := by
  have nested := (BranchReceiver.wrapperValid h.stored
    (findWrapper h) (pageValid h)).2
  have outer : refsValidInMemTb s.mem (.ref .shared ty_0) (.ptr wrapper)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () := h.ref
  let ⟨loans, roots⟩ := h.stored.wrapperLoans (findWrapper h)
  have owned : ownedRootsWithVTablesV2 [] s.mem (.ref .shared ty_0)
      (.ptr wrapper) = some [(false, some 2, []), (false, some 1, [])] := roots
  refine ⟨?_, ?_, ?_⟩
  · unfold entryRefsValidTb tbRefsValidList
    dsimp only
    rw [outer, nested, tbOwnerBorrowSpanList, loans, ownedRootsListWithVTablesV2, owned]
    rfl
  · rw [ownedTreeOkWithVTablesV2, ownedRootsListWithVTablesV2, owned]
    rfl
  · unfold tbEntryValueSpans
    rw [loans]
    rfl

private abbrev locals : Slots :=
  [.immediate none, slot (.ptr wrapper), .immediate none]
private abbrev tags (t : Nat) : TbTrace.Tags := [.none, tag t, .none]
private abbrev field : Place := ⟨1, [.deref, .field 0 refBytes]⟩

private theorem projectedRead (h : Backing d s pg) :
    readPlaceV2 body_6.locals locals s.mem false field =
      .ok (refBytes, some (view d.page), locals, s.mem) := by
  have room : isInBounds ⟨2, 3, .shared, d.ws, true⟩ 0 16 = true :=
    Nat.ble_eq_true_of_le (Nat.le_of_eq h.stored.wrapperLength.symm)
  have bytes : readBytes s.mem ⟨2, 0⟩ 16 3 = .ok d.ws := by
    rw [readBytes_ok_of_alloc (findWrapper h) rfl room rfl]
    exact congrArg Except.ok
      (List.take_of_length_le (Nat.le_of_eq h.stored.wrapperLength))
  have load : loadPlaceLeafAtV2 s.mem (.rawPtr .shared ty_0)
      field.projection refBytes ⟨2, 0⟩ = .ok (some (view d.page)) := by
    change (match readBytes s.mem ⟨2, 0⟩ 16 3 with
      | .error k => Except.error k
      | .ok bs => decodeValV2 profileV2TargetEndian refBytes bs) = _
    rw [bytes]
    exact h.stored.data
  change readDerefProjectedV2 locals s.mem true ty_0 (slot (.ptr wrapper))
    [.field 0 refBytes] = _
  simp only [readDerefProjectedV2, slot, wrapper,
    show isUnsizedTy ty_0 = false from rfl,
    show layoutOfTyV2 ty_0 = some ⟨16, 3⟩ from rfl,
    show projectMemoryLayoutV2 ty_0 [.field 0 refBytes] =
      .ok (refBytes, 0) from rfl,
    show layoutOfTyV2 refBytes = some ⟨16, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, findWrapper h, room,
    load]
  rfl

-- The protected receiver tag authorizes reading the wrapper. The slice
-- itself carries the tag stored at the start of the wrapper.
private theorem copy (h : Backing d s pg) (valid : Valid s.mem x)
    (known : x.known 2 t) (fs : List FrameTb) :
    let st := {s with frames := fs}
    ∃ y, evalRvalueTb {} (some 2) body_6.locals locals (tags t) (x.apply st)
        refBytes (.use (.copy field)) [] =
      .ok (view d.page, tag pg, locals, tags t, y.apply st) ∧
      Valid s.mem y ∧ Extends x y := by
  intro st
  let ⟨y, access, ok, more⟩ := SharedUse.read (s := st) (off := 0) (len := 16)
    shared valid h.wrapped known (Nat.le_refl _)
  have prov : tbCheckMemProvOk (y.apply st).mem 2 0 16 refBytes
      (view d.page) = true := by
    rw [tbCheckMemProvOk, show (y.apply st).mem = s.mem from rfl, findWrapper h]
    change tbValBytesProvOk (d.ws.take 16) (view d.page) refBytes = _
    rw [List.take_of_length_le (Nat.le_of_eq h.stored.wrapperLength)]
    exact h.stored.lengthClean
  have commit : tbCommitMemRead (x.apply st) s.mem refBytes 2 0 (some t)
      (some (view d.page)) false = .ok (tag pg, y.apply st) := by
    have stored : tbReadValTags 2 0 refBytes (view d.page)
        (y.apply st).memTags = tag pg := congrArg TbTagVal.ptrTag h.tag
    rw [tbCommitMemRead, show layoutOfTyV2 refBytes = some ⟨16, 3⟩ from rfl]
    dsimp only
    rw [access]
    dsimp only
    rw [prov, stored]
    rfl
  have read : readPlaceTb body_6.locals locals (tags t) (x.apply st) false
      field = .ok (refBytes, some (view d.page), tag pg, locals, tags t,
        y.apply st) := by
    change (match readPlaceV2 body_6.locals locals s.mem false field with
      | .error k => Except.error k
      | .ok (ty, v, ls, m) =>
        match tbCommitMemRead (x.apply st) m ty 2 0 (some t) v false with
        | .error k => .error k
        | .ok (tv, u) => .ok (ty, v, tv, ls, tags t, u)) = _
    simp only [projectedRead h, commit]
  have slice : refsValidInMemTb (y.apply st).mem refBytes (view d.page)
      (lookupLocalFacts 2 []) (lookupPointeeSize 2 []) [] [] = .ok () :=
    pageValid (s := s) h
  refine ⟨y, ?_, ok, more⟩
  simp only [evalRvalueTb, evalOperandToSlotTb, read, slice]
  rfl

variable {stack : Stack} {post : TerminalOut → Prop}

private theorem run (h : Backing d s pg) (valid : Valid s.mem x)
    (page : x.known 1 pg) (known : x.known 2 t)
    (next : ∀ y a, Valid s.mem y → Extends x y → y.known 1 a →
      Resume (entryProgForBody program root) tbProgramMeta post s stack y
        6 body_6 (view d.page) (tag a)) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (first s stack x 6 body_6 [.ptr wrapper] [tag t]) := by
  let ⟨y, step, ok, more⟩ := copy h valid known
    (stack.frame 6 0 0 locals (tags t) :: stack.rest)
  refine TbTrace.assign rfl rfl rfl rfl rfl step rfl rfl rfl ?_
  have room : 0 + d.page.length ≤ d.page.length := Nat.le_of_eq (Nat.zero_add _)
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref shared ok h.find (more.keep _ _ page)
      h.small room rfl rfl rfl) rfl rfl rfl ?_
  intro z vz grows added
  exact next z y.next vz (more.trans grows) added
    z vz (.refl _) 0 2 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

private theorem resultValid (h : Backing d s pg) :
    entryRefsValidTb {} s.mem 0 [refBytes] [view d.page] [] = true := by
  have good : refsValidInMemTb s.mem refBytes (view d.page)
      (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = .ok () :=
    pageValid h
  unfold entryRefsValidTb tbRefsValidList
  dsimp only
  rw [good]
  rfl

variable {u : StateTb} {f : FrameTb} {rest : List FrameTb} {parent : Body}
  {bb : BasicBlock} {dst target : Nat} {args : List Operand} {aa : UnwindAction}
  {old : Option Val} {xs : Slots} {ts : TbTrace.Tags}

/-- Call BorrowedPage::memory with a shared wrapper reference. The caller
keeps its loans and receives a fresh tag for the full page slice. -/
theorem invoke (h : Backing d s pg) (valid : Valid s.mem x)
    (page : x.known 1 pg) (known : x.known 2 t)
    (head : u.frames = f :: rest)
    (same : x.apply {s with frames := u.frames} = u)
    (body : activeFrameBody (entryProgForBody program root) f.frame =
      some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks
      f.frame.blockIdx = some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .call 6 args ⟨dst, []⟩ (some target) aa)
    (unwind : callUnwindAllowedV2 program.panicStrategy aa = true)
    (place : (!moveDefinitelyDisjoint args ⟨dst, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst = some refBytes)
    (pending : f.pending = none)
    (operands : evalArgOperandsTb parent.locals f.frame.locals f.localTags
      u args = .ok ([(MirTy.ref .shared ty_0, Val.ptr wrapper)], [tag t],
        xs, ts, u))
    (out : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (next : ∀ z a, Valid s.mem z → Extends x z → z.known 1 a →
      ∃ ys us, put dst xs ts (view d.page) (tag a) = some (ys, us) ∧
        Runs (entryProgForBody program root) tbProgramMeta post
          (jump f rest (z.apply s) target ys us)) :
    Runs (entryProgForBody program root) tbProgramMeta post u := by
  let p := entryProgForBody program root
  let st := x.apply {s with frames := f :: rest}
  rw [head] at same
  rw [← same] at operands ⊢
  have lookup : Trusted.MirSemantics.getElem? p.bodies 6 = some body_6 := rfl
  have ret : Trusted.MirSemantics.getElem? body_6.locals 0 = some refBytes :=
    rfl
  let ⟨tree, y, vy, active, start, retagged⟩ :=
    SharedCall.retag (s := st) ty_0 none shared valid h.wrapped known rfl
  let ⟨refs, owned, spans⟩ := receiverValid (s := s) h
  have entered := SharedCall.dispatch (s := st) (x := x) (y := y)
    (prog := p) (mi := tbProgramMeta) rfl rfl body block last term unwind
    place dest lookup rfl rfl rfl rfl rfl ret rfl operands out rfl rfl rfl rfl
    refs owned spans start retagged
  let caller := { f with
    frame := { f.frame with locals := xs }, localTags := ts }
  refine .step entered ?_
  refine run (s := s) h vy (active.keep _ _ page) active.tagged ?_
  intro w a _ yw tagged
  refine SharedReturn.deliver (x := x) (caller := caller) rfl lookup ret
    rfl rfl (resultValid h) rfl rfl body block last term pending dest ?_
  intro r vr wr
  let ⟨z, exit, frame, fresh, vz, prior, keep⟩ :=
    shared.exitCall s.mem x r valid vr 2 16 h.wrapped
      (active.extend (yw.trans wr))
  refine ⟨z, exit, frame, fresh, ?_⟩
  -- Return reborrows the slice only after releasing the wrapper protector.
  intro state mem
  have room : base.offsetBytes.toNat + (UInt64.ofNat d.page.length).toNat * 1 ≤
      d.page.length := by
    rw [toNat_uint64_ofNat_lt h.fields.header.length, Nat.mul_one]
    exact Nat.le_of_eq (Nat.zero_add _)
  let ⟨v, borrow, vv, more, added⟩ := SharedUse.borrow (s := state) (p := base)
    shared (mem.symm ▸ vz) (mem.symm ▸ h.found)
    (keep _ _ (wr.keep _ _ tagged)) rfl room
  let ⟨ys, us, saved, cont⟩ :=
    next v z.next (mem ▸ vv) (prior.trans more) added
  exact ⟨v, tag z.next, ys, us, borrow, saved, cont⟩

end BranchMemory
