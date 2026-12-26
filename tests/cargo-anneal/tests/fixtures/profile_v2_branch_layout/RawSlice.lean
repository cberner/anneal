-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawContext
import WriterBytes
import WriterReference

namespace RawSlice
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open RawContext PageInput WriterHeap
open SharedHeap (Found)
open LeafInput (builder)

variable {d : Data} {s u : StateTb} {x : Heap} {t i : Nat} {mode : Mutability}
  {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

private abbrev sliceTy := MirTy.slice (.int .i8 false)
private abbrev field : Place := ⟨1, [.deref, .field 0 (.ref .mut sliceTy)]⟩

-- Earlier writes may have changed the bytes behind the stored slice.
-- The same pointer still covers the allocation if its length is unchanged.
theorem pageRef {current : Spec.Bytes} (h : Ready d s)
    (page : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage current, true⟩)
    (len : current.length = d.page.length) :
    refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok () :=
  WriterBytes.sliceRef page (fun _ => rfl)
    (Nat.le_of_eq ((Nat.zero_add _).trans len.symm))
    (by rw [len]; exact h.stored.small)

-- Field zero starts at byte 16 in RawBranchBuilder and byte zero in
-- BranchMutator. Both the value load and the tag lookup use this offset.
private theorem layout (k : RawInput.Kind) :
    isUnsizedTy k.ty = false ∧
    layoutOfTyV2 k.ty = some ⟨k.size, 3⟩ ∧
    projectMemoryLayoutV2 k.ty [.field 0 (.ref .mut sliceTy)] =
      .ok (.ref .mut sliceTy, k.offset) ∧
    underAlignedPlaceAlignV2 (.rawPtr .shared k.ty) field.projection =
      none := by
  cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem room (k : RawInput.Kind) : k.offset + 16 ≤ k.size := by
  cases k <;> dsimp only [RawInput.Kind.offset, RawInput.Kind.size] <;> decide

private theorem projectedRead (h : Ready d s)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode d.kind.ty))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder))) :
    readPlaceV2 tys ls s.mem false field =
      .ok (.ref .mut sliceTy, some (view d.page), ls, s.mem) := by
  have size := Nat.le_of_eq h.stored.length.symm
  have whole : isInBounds ⟨2, 3, .mut, d.bs, true⟩ 0 d.kind.size = true :=
    Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) size)
  have bytes : readBytes s.mem ⟨2, d.kind.offset⟩ 16 3 =
      .ok ((d.bs.drop d.kind.offset).take 16) :=
    readBytes_ok_of_alloc (place := ⟨2, d.kind.offset⟩) (size := 16)
      h.found rfl (Nat.ble_eq_true_of_le (Nat.le_trans (room _) size))
      (by cases d.kind <;> dsimp only [RawInput.Kind.offset] <;> rfl)
  dsimp only [readPlaceV2, field]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true d.kind.ty (slot (.ptr builder))
    [.field 0 (.ref .mut sliceTy)] = _
  let ⟨sized, layoutTy, proj, align⟩ := layout d.kind
  simp only [readDerefProjectedV2, slot, builder, sized, layoutTy, proj,
    show layoutOfTyV2 (.ref .mut sliceTy) = some ⟨16, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, h.found, whole,
    loadPlaceLeafAtV2, align, loadIndirectV2, bytes, h.stored.data]
  cases d.kind <;> rfl

-- The receiver tag permits the read. The pointer word supplies the page
-- tag, while the length word must be free of provenance.
theorem copyField (h : Ready d s) (live : Live s x t)
    (page : refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok ())
    (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref mode d.kind.ty))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    ∃ y, evalRvalueTb {} (some i) tys ls ts (x.apply u)
        (.ref .mut (.slice (.int .i8 false)))
        (.use (.copy ⟨1, [.deref,
          .field 0 (.ref .mut (.slice (.int .i8 false)))]⟩))
        [] = .ok (view d.page, tag 2, ls, ts, y.apply u) ∧
      Valid s.mem y ∧ Preserves x y := by
  have found : Found u.mem 2 d.kind.size := mem.symm ▸ h.recordAlloc
  let ⟨y, access, ok, more⟩ := WriterHeap.read (s := u) rules
    (mem.symm ▸ live.valid) found live.builder (room d.kind)
  have prov : tbCheckMemProvOk s.mem 2 d.kind.offset 16 (.ref .mut sliceTy)
      (view d.page) = true := by
    rw [tbCheckMemProvOk, h.found]
    exact h.stored.lengthClean
  have stored : tbReadValTags 2 d.kind.offset (.ref .mut sliceTy) (view d.page)
      (y.apply u).memTags = tag 2 := by
    rw [show (y.apply u).memTags = s.memTags from tags]
    exact congrArg TbTagVal.ptrTag h.tagged
  have commit : tbCommitMemRead (x.apply u) u.mem (.ref .mut sliceTy) 2
      d.kind.offset (some t) (some (view d.page)) false =
      .ok (tag 2, y.apply u) := by
    rw [tbCommitMemRead,
      show layoutOfTyV2 (.ref .mut sliceTy) = some ⟨16, 3⟩ from rfl]
    dsimp only
    rw [access]
    dsimp only
    rw [show (y.apply u).mem = s.mem from mem, prov, stored]
    rfl
  have read : readPlaceTb tys ls ts (x.apply u) false field =
      .ok (.ref .mut sliceTy, some (view d.page), tag 2, ls, ts,
        y.apply u) := by
    have load := projectedRead h ty val
    rw [← mem] at load
    dsimp only [readPlaceTb, field]
    rw [ty, val, tv]
    -- Split on the layout here so that rewriting the load need not
    -- traverse the other branches of readPlaceTb.
    refine Eq.trans (b := match readPlaceV2 tys ls u.mem false field with
      | .error e => Except.error e
      | .ok (pty, v, slots, m) =>
        match tbCommitMemRead (x.apply u) m pty 2 d.kind.offset (some t)
            v false with
        | .error e => .error e
        | .ok (vtag, st) => .ok (pty, v, vtag, slots, ts, st)) ?_ ?_
    · cases d.kind <;> rfl
    · rw [load]
      dsimp only
      rw [commit]
  have checked : refsValidInMemTb (y.apply u).mem (.ref .mut sliceTy)
      (view d.page) {} none [] [] = .ok () := by
    rw [show (y.apply u).mem = s.mem from mem]
    exact page
  refine ⟨y, ?_, mem ▸ ok, more⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [checked]
  rfl

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock} {ys : Slots}
  {us : TbTrace.Tags}

-- Both shared and mutable receivers copy the mutable slice into a local
-- before reborrowing it. The copy preserves the page tag.
theorem copy (h : Ready d s) (live : Live s x t)
    (page : refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok ())
    (same : x.apply u = u) (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩ (.use (.copy ⟨1, [.deref,
        .field 0 (.ref .mut (.slice (.int .i8 false)))]⟩))))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ =
      some (.ref .mut (.slice (.int .i8 false))))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref mode d.kind.ty))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (saved : put i f.frame.locals f.localTags (view d.page) (tag 2) =
      some (ys, us))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs p mi post (advance f rest (y.apply u) ys us)) :
    Runs p mi post u := by
  let ⟨y, step, valid, more⟩ :=
    copyField (i := i) h live page mem tags ty val tv
  rw [same, ← tm, ← vt] at step
  exact TbTrace.assign head body block stmt dest step rfl saved rfl
    (next y valid more)

-- Both `key_end` and `num_keys` reborrow the copy with a fresh shared tag.
theorem borrow {dst : Nat} (live : Live s x t)
    (page : refValidInMem s.mem .mut (.slice (.int .i8 false)) (view d.page) =
      .ok ())
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref .mut (.slice (.int .i8 false))))
    (val : Trusted.MirSemantics.getElem? ls i = some (slot (view d.page)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag 2)) :
    WriterSteps.Reads x s.mem {} dst tys ls ts
      (.ref .shared (.slice (.int .i8 false))) (.ref .shared ⟨i, [.deref]⟩)
      (view d.page) (tag x.next) (fun y => (y.path 1).active x.next) := by
  intro st eq
  let ⟨y, step, ok, more, fresh⟩ :=
    LeafSlice.refDeref (k := dst) live.valid live.page page ty val tv st eq
  exact ⟨y, step, ok, more, .inr fresh⟩

end RawSlice
