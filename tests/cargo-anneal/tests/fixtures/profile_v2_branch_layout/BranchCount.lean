-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext

namespace BranchCount
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame SharedUse

variable {d : Data} {s : StateTb} {x : Loans} {t k : Nat} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags}

private abbrev field : Place := ⟨1, [.deref, .field 1 usize]⟩

-- The value load and the Tree Borrows access compute the offset separately.
private theorem offset : projectMemoryLayoutV2 ty_2 [.field 1 usize] =
    .ok (usize, 24) := rfl

private theorem load (h : Ready d s)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor))) :
    readPlaceV2 tys ls s.mem false field =
      .ok (usize, some (Spec.word d.keys.length), ls, s.mem) := by
  let a : Allocation := ⟨3, 3, .shared, d.bs, true⟩
  have find : findAllocation 3 s.mem.allocations = some a := by
    rw [h.mem, h.caller]
    rfl
  -- The count occupies the last eight bytes of the receiver, so the
  -- receiver and the projected field share the same upper bound.
  have room : isInBounds a 0 32 = true := by
    change Nat.ble 32 d.bs.length = true
    rw [h.stored.length]
    rfl
  have bytes : readBytes s.mem ⟨3, 24⟩ 8 3 = .ok ((d.bs.drop 24).take 8) :=
    readBytes_ok_of_alloc (place := ⟨3, 24⟩) (size := 8) find rfl room rfl
  unfold readPlaceV2
  dsimp only [field]
  rw [ty, val]
  change readDerefProjectedV2 ls s.mem true ty_2 (slot (.ptr accessor))
    [.field 1 usize] = _
  simp only [readDerefProjectedV2, slot, accessor,
    show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨32, 3⟩ from rfl,
    offset, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, find, room,
    loadPlaceLeafAtV2, show underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
      [.deref, .field 1 usize] = none from rfl,
    loadIndirectV2, bytes, h.stored.count]
  rfl

theorem read (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    SharedSteps.Reads x s.mem {} k tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field 1 usize]⟩))
      (Spec.word d.keys.length) .none (fun _ => True) := by
  intro st he
  let ⟨y, access, ok, more⟩ := SharedUse.read (s := st) (off := 24) (len := 8)
    SharedRules.shared (he.symm ▸ live.valid) (he.symm ▸ h.receiver)
    live.self (by decide)
  have clean : tbCheckMemProvOk s.mem 3 24 8 usize
      (Spec.word d.keys.length) = true := by
    rw [h.mem, h.caller]
    exact h.stored.countClean
  have get : readPlaceTb tys ls ts (x.apply st) false field =
      .ok (usize, some (Spec.word d.keys.length), .none, ls, ts,
        y.apply st) := by
    unfold readPlaceTb
    dsimp only [field]
    rw [ty, val, tv]
    simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
      consResolvedProjV2, tbCheckDowncastProjs, projsHaveDowncastV2,
      Bool.not_false, ite_prop_true True.intro, ite_bool_false (b := false) rfl,
      show (x.apply st).mem = s.mem from he, load h ty val, accessor,
      List.isEmpty, offset, Option.getD, tbExtractPtrTag?, tag,
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, tbCommitMemRead,
      show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl, access,
      show (y.apply st).mem = s.mem from he, clean]
    rw [← he]
    rfl
  refine ⟨y, ?_, he ▸ ok, more, trivial⟩
  unfold evalRvalueTb
  dsimp only [evalOperandToSlotTb]
  rw [get]
  rfl

theorem reborrow (h : Ready d s) (live : Live s x t)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr accessor)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    SharedSteps.Reads x s.mem {} k tys ls ts (.ref .shared ty_2)
      (.ref .shared ⟨1, [.deref]⟩) (.ptr accessor) (tag x.next)
      (fun y => y.known 3 x.next) := by
  intro st he
  let ⟨y, step, ok, more, fresh⟩ :=
    SharedUse.borrow (s := st) (p := accessor) (len := 32) SharedRules.shared
      (he.symm ▸ live.valid) (he.symm ▸ h.receiver) live.self rfl (by decide)
  refine ⟨y, ?_, he ▸ ok, more, fresh⟩
  change evalRefRvalueTb {} k tys ls ts (x.apply st) (.ref .shared ty_2)
    .shared ⟨1, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  dsimp only [readSlotValTb, slot, Option.getD]
  rw [show (x.apply st).mem = s.mem from he, h.self]
  have retag : tbReborrowVal (x.apply st) none .default_ false
      (.ref .shared ty_2) (.ptr accessor) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) := step
  rw [retag]
  rfl

theorem run (h : Ready d s) (root : Nat) (live : Live s x t) :
    Executes (entryProgForBody program root) tbProgramMeta s x 5 body_5
      [.ptr accessor] [tag t] (Spec.word d.keys.length) .none := by
  intro stack post next
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (read h live rfl rfl rfl) (SharedArith.word_ok h.bound) rfl rfl ?_
  intro y ok more _
  exact next y ok more 0 1 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end BranchCount
