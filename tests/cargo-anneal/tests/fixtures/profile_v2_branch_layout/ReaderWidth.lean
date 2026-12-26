-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderBounds
import WidthEffects

namespace ReaderWidth
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

variable {d : Data} {s u : StateTb} {off index t : Nat} {w : Option Nat}
  {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop} {f : FrameTb}
  {rest : List FrameTb} {b : Body} {bb : BasicBlock}

private theorem getWidth {tys : List MirTy} {ls : Slots}
    {page : Bytes} {bs : List AllocByte}
    (len : bs.length = 56) (fits : PageInput.fits w)
    (field : off = 0 ∨ off = 16) (idx : index = if off = 0 then 1 else 2)
    (enc : encodeValV2 profileV2TargetEndian opt
      (PageInput.width w) = .ok ((bs.drop off).take 16))
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr addr))) :
    let m := ReaderEntry.memory page bs
    readPlaceV2 tys ls m false ⟨1, [.deref, .field index opt]⟩ =
      .ok (opt, some (PageInput.width w), ls, m) := by
  intro m
  let a := objAlloc bs
  have room : isInBounds a 0 56 = true := by
    change Nat.ble 56 bs.length = true
    rw [len]
    rfl
  have facts : projectMemoryLayoutV2 ty_2 [.field index opt] =
      .ok (opt, off) ∧
      underAlignedPlaceAlignV2 (.rawPtr .shared ty_2)
        [.deref, .field index opt] = none ∧
      Nat.blt off (Nat.pow 2 64) = true := by
    rw [idx]
    cases field with
    | inl h | inr h =>
      rw [h]
      exact ⟨rfl, rfl, rfl⟩
  let ⟨layout, natural, small⟩ := facts
  have load : loadIndirectV2 m opt ⟨2, off⟩ = .ok (some (PageInput.width w)) :=
    (WidthRead.readWidth page bs len w fits off field enc).2.2.2
  dsimp only [readPlaceV2]
  rw [ty, val]
  change readDerefProjectedV2 ls m true ty_2 (slot (.ptr addr))
    [.field index opt] = _
  simp only [readDerefProjectedV2, show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨56, 3⟩ from rfl,
    show addr.allocId = some 2 from rfl,
    show addr.offsetBytes.toNat = 0 from rfl,
    layout, show layoutOfTyV2 opt = some ⟨16, 3⟩ from rfl,
    show findAllocation 2 m.allocations = some a from rfl,
    Nat.zero_add, room, small, loadPlaceLeafAtV2, natural, load]
  rfl

-- MIR mentions the field before testing the variant. This still checks
-- the projected place, even when the width itself is absent.
theorem mention (h : Ready d s) (fits : PageInput.fits w)
    (field : off = 0 ∨ off = 16) (idx : index = if off = 0 then 1 else 2)
    (enc : encodeValV2 profileV2TargetEndian opt
      (PageInput.width w) = .ok ((d.bs.drop off).take 16))
    (mem : u.mem = s.mem) (head : u.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.placeMention ⟨1, [.deref, .field index opt]⟩))
    (ty : Trusted.MirSemantics.getElem? b.locals 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? f.frame.locals 1 =
      some (slot (.ptr addr)))
    (tv : Trusted.MirSemantics.getElem? f.localTags 1 = some (tag t))
    (next : Runs p mi post (advance f rest u f.frame.locals f.localTags)) :
    Runs p mi post u := by
  have read := getWidth (page := d.page) h.stored.length fits field idx enc ty val
  dsimp only at read
  rw [← h.mem, ← mem] at read
  refine .step ?_ next
  have touch : tbTouchIndexProjs b.locals f.frame.locals u
      [.deref, .field index opt] = .ok u := rfl
  have resolve : resolveIndexProjsV2 b.locals f.frame.locals u.mem
      [.deref, .field index opt] = .ok [.deref, .field index opt] := rfl
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, ty, val, tv, touch, resolve, tbReadDerefPtrInfo,
    readSlotValTb, slot, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_true, read]
  rfl

end ReaderWidth
