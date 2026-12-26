-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext

namespace BranchBorrow
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame SharedSteps

variable {d : Data} {s u : StateTb} {x : Loans} {t i : Nat} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags}

private abbrev refTy := MirTy.ref .shared ty_0
private abbrev field : Place := ⟨1, [.deref, .field 0 refTy]⟩

private theorem fieldLayout :
    projectMemoryLayoutV2 ty_2 [.field 0 refTy] = .ok (refTy, 16) := rfl

private theorem projectedRead (h : Ready d s)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor))) :
    readPlaceV2 tys ls s.mem false field =
      .ok (refTy, some (.ptr wrapper), ls, s.mem) := by
  let a : Allocation := ⟨3, 3, .shared, d.bs, true⟩
  have find : findAllocation 3 s.mem.allocations = some a := by
    rw [h.mem, h.caller]
    rfl
  have size : 32 ≤ d.bs.length := Nat.le_of_eq h.stored.length.symm
  have room : isInBounds a 0 32 = true := Nat.ble_eq_true_of_le size
  have bytes : readBytes s.mem ⟨3, 16⟩ 8 3 = .ok ((d.bs.drop 16).take 8) :=
    readBytes_ok_of_alloc (place := ⟨3, 16⟩) (size := 8) find rfl
      (Nat.ble_eq_true_of_le (Nat.le_trans (by decide) size)) rfl
  have load : loadPlaceLeafAtV2 s.mem (.rawPtr .shared ty_2)
      field.projection refTy ⟨3, 16⟩ = .ok (some (.ptr wrapper)) := by
    change (match readBytes s.mem ⟨3, 16⟩ 8 3 with
      | .error k => Except.error k
      | .ok b => decodeValV2 profileV2TargetEndian refTy b) = _
    rw [bytes]
    exact h.stored.pageRef
  dsimp only [readPlaceV2, field]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr accessor))
    [.field 0 refTy] = _
  simp only [readDerefProjectedV2, slot, accessor, fieldLayout,
    show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨32, 3⟩ from rfl,
    show layoutOfTyV2 refTy = some ⟨8, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, find, room, load]
  rfl

private theorem copyField (h : Ready d s) (live : Live s x t)
    (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    ∃ y, evalRvalueTb {} (some i) tys ls ts (x.apply u) refTy
        (.use (.copy field)) [] =
        .ok (.ptr wrapper, tag 2, ls, ts, y.apply u) ∧
      Valid s.mem y ∧ Extends x y := by
  have valid : Valid u.mem x := mem.symm ▸ live.valid
  have found : Found u.mem 3 32 := mem.symm ▸ h.receiver
  let ⟨y, access, ok, more⟩ := SharedUse.read (off := 16) (len := 8)
    SharedRules.shared valid found live.self (by decide)
  have commit : tbCommitMemRead (x.apply u) u.mem refTy 3 16 (some t)
      (some (.ptr wrapper)) false = .ok (tag 2, y.apply u) := by
    have prov : tbCheckMemProvOk s.mem 3 16 8 refTy (.ptr wrapper) = true := by
      rw [h.mem, h.caller]
      rfl
    have stored : tbReadValTags 3 16 refTy (.ptr wrapper) (y.apply u).memTags =
        tag 2 := by
      rw [show (y.apply u).memTags = s.memTags from tags]
      exact congrArg TbTagVal.ptrTag h.ptr
    unfold tbCommitMemRead
    rw [show layoutOfTyV2 refTy = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [access]
    dsimp only
    rw [show (y.apply u).mem = s.mem from mem, prov, stored]
    rfl
  have read : readPlaceTb tys ls ts (x.apply u) false field =
      .ok (refTy, some (.ptr wrapper), tag 2, ls, ts, y.apply u) := by
    have load := projectedRead h ty val
    rw [← mem] at load
    dsimp only [readPlaceTb, field]
    rw [ty, val, tv]
    simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
      consResolvedProjV2, tbCheckDowncastProjs, projsHaveDowncastV2,
      Bool.not_false, ite_prop_true True.intro, ite_bool_false (b := false) rfl,
      show (x.apply u).mem = u.mem from rfl, load, accessor, List.isEmpty,
      fieldLayout]
    dsimp only [Option.getD, tbExtractPtrTag?, tag]
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, commit]
  have good : refsValidInMemTb s.mem refTy (.ptr wrapper) {} none [] [] =
      .ok () := h.ref
  refine ⟨y, ?_, mem ▸ ok, more⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [read]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [show (y.apply u).mem = s.mem from mem, good]
  rfl

theorem copy {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
    {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock}
    {ys : Slots} {us : TbTrace.Tags}
    (h : Ready d s) (live : Live s x t)
    (same : x.apply u = u) (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩
        (.use (.copy ⟨1, [.deref, .field 0 (.ref .shared ty_0)]⟩))))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ = some (.ref .shared ty_0))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (saved : put i f.frame.locals f.localTags (.ptr wrapper) (tag 2) =
      some (ys, us))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals u.mem (.local i)
      (.ref .shared ty_0) (.use (.copy ⟨1, [.deref,
        .field 0 (.ref .shared ty_0)]⟩)) = .ok ())
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs p mi post (advance f rest (y.apply u) ys us)) :
    Runs p mi post u := by
  let ⟨y, step, ok, more⟩ := copyField (i := i) h live mem tags ty val tv
  rw [same, ← tm, ← vt] at step
  exact TbTrace.assign head body block stmt dest step rfl saved safe
    (next y ok more)

theorem wrapRef {pg k : Nat} (h : Backing d s pg) (valid : Valid s.mem x)
    (known : x.known 2 t)
    (ty : Trusted.MirSemantics.getElem? tys i = some (.ref .shared ty_0))
    (val : Trusted.MirSemantics.getElem? ls i = some (slot (.ptr wrapper)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    Reads x s.mem {} k tys ls ts (.ref .shared ty_0)
      (.ref .shared ⟨i, [.deref]⟩) (.ptr wrapper) (tag x.next)
      (fun y => y.known 2 x.next) := by
  intro st he
  have ok : Valid st.mem x := he.symm ▸ valid
  have found : Found st.mem 2 16 := he.symm ▸ h.wrapped
  let ⟨y, step, validY, more, fresh⟩ := SharedUse.borrow (p := wrapper)
    (len := 16) SharedRules.shared ok found known rfl (by decide)
  refine ⟨y, ?_, he ▸ validY, more, fresh⟩
  change tbReborrowVal (x.apply st) none .default_ false (.ref .shared ty_0)
    (.ptr wrapper) (tag t) {} none [] = .ok (y.apply st, tag x.next) at step
  change evalRefRvalueTb {} k tys ls ts (x.apply st) (.ref .shared ty_0)
    .shared ⟨i, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  dsimp only [slot, readSlotValTb, Option.getD]
  rw [show (x.apply st).mem = s.mem from he, h.ref, step]
  rfl

end BranchBorrow
