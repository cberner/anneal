-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext
import BranchCall
import BranchCount
import BranchBorrow
import BranchMemory
import ReaderSlices
import ReaderBounds

namespace BranchChecksum
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame
open BranchCall SharedUse SharedGet SharedArith

variable {d : Data} {s : StateTb} {x : Loans} {i : Nat}

private theorem indexField {off dst t : Nat} (h : Backing d s 3)
    (valid : Valid s.mem x) (known : x.known 1 t)
    (bound : off + 16 ≤ d.page.length) :
    ReaderSlices.Tagged x s.mem dst (.sliceIndexRange .shared byte)
      [(refBytes, PageInput.view d.page),
       (.range usize, .range (UInt64.ofNat off) (UInt64.ofNat (off + 16)))]
      [tag t, .none] refBytes (SharedTry.subslice off 16) tag := by
  intro st e
  rw [← e]
  have step := sliceIndexRange SharedRules.shared dst (e.symm ▸ valid)
    (e.symm ▸ h.found) known (e.trans h.mem) h.page rfl h.small
    (Nat.le_add_right off 16) bound
  unfold SharedGet.slice at step
  rw [Nat.add_sub_cancel_left] at step
  exact step

private theorem aggregate {n : Nat} {tys : List MirTy} {ls ls' : Slots}
    {ts ts' : TbTrace.Tags} {a : Operand} (fits : n < 256 ^ 16)
    (read : evalOperandToSlotTb tys ls ts s a =
      .ok (.int .i128 false, some (.scalar ⟨.i128, false, BitVec.ofNat 128 n⟩),
        .none, ls', ts', s)) :
    evalRvalueTb {} (some 0) tys ls ts s (.option (.int .i128 false))
        (.aggregateOption 1 (.int .i128 false) (some a)) [] =
      .ok (.optionVal (some (.scalar ⟨.i128, false, BitVec.ofNat 128 n⟩)),
        .some .none, ls', ts', s) := by
  simp only [evalRvalueTb, read, SharedArray.int_ok .i128 fits]
  rfl

private abbrev empty := LocalSlot.immediate none

private abbrev pageSlots (d : Data) (i off : Nat) : Slots :=
  [empty, slot (.ptr accessor), slot (word i)] ++ List.replicate 5 .dead ++
    [empty, slot (word off)] ++ List.replicate 3 .dead ++
    List.replicate 8 empty ++ [slot (PageInput.view d.page), empty] ++
    List.replicate 5 .dead ++ [empty, slot (.ptr wrapper)]

private abbrev pageTags (t a : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 19 .none ++ [tag a] ++
    List.replicate 7 .none ++ [tag 2]

private theorem readField {root t a off n : Nat} {stack : Stack}
    {post : TerminalOut → Prop} (h : Backing d s 3) (valid : Valid s.mem x)
    (pageTag : x.known 1 a) (field : Fields.WordAt d.page off 16 n)
    (next : Resume (entryProgForBody program root) tbProgramMeta post
      s stack x 0 body_0
      (.optionVal (some (.scalar ⟨.i128, false, BitVec.ofNat 128 n⟩)))
      (.some .none)) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (atFrame s stack x 0 7 0 (pageSlots d i off) (pageTags t a)) := by
  have stop := Nat.lt_of_le_of_lt field.bound h.fields.header.length
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ 16) stop
  have typed := SharedArray.int_ok .i128 field.fits
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared valid h.find pageTag
      h.small (Nat.le_of_eq (Nat.zero_add _)) rfl rfl rfl) rfl rfl rfl ?_
  intro y vy xy fullTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add pos (by decide) stop)) (pair_ok stop) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok stop) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange pos stop rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  refine ReaderSlices.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (indexField h vy fullTag field.bound) rfl ?_
  intro z _ vz yz sliceTag
  refine ⟨_, _, rfl, ?_⟩
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared vz h.find sliceTag
      h.small field.bound rfl rfl rfl) rfl rfl rfl ?_
  intro p vp zp refTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := p) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.copyWord vp h.found refTag h.find h.small field
      (by decide) _) (SharedArray.result_ok 16 _) rfl ?_
  intro c vc pc
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.unwrapWord _ _ 16 _) rfl (SharedArray.array_ok 16 _) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.intFromLeBytes _ _ .i128 field.fits) rfl typed rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (aggregate field.fits rfl)
    typed rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next c vc ((xy.trans yz).trans (zp.trans pc))
    14 0 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

theorem run (h : Ready d s) (hi : i ≤ d.keys.length)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none) :
    Call s 0 body_0 (some i) (.option (.int .i128 false))
      (.optionVal (some (.scalar ⟨.i128, false, BitVec.ofNat 128
        (readNat 16 ((Fields.checksums d.used d.keys.length).drop (16 * i)))⟩)))
      (.some .none) := by
  have field := h.fields.checksum i hi
  have typed := SharedArray.int_ok .i128 field.fits
  have small := h.index hi
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ReaderBounds.fits small, ⟨typed, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, ?_⟩
  intro root x t live stack post next
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y vy xy fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend vy xy) fresh counts
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z vz yz
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have cmp := ge small h.children
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_of_le hi))] at cmp
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl cmp) rfl rfl rfl ?_

  have pos : 8 + 16 * i < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 16) field.bound)
      h.fields.header.length
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ 8) pos
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small product)) (pair_ok product)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) product pos)) (pair_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  have checked := xy.trans yz
  refine BranchBorrow.copy h (live.extend vz checked)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w vw zw
  have copied := checked.trans zw
  refine SharedSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchBorrow.wrapRef h.toBacking vw (copied.keep _ _ live.wrapper)
      rfl rfl rfl) rfl rfl rfl ?_
  intro u vu wu wrapperTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have wrapped := copied.trans wu
  refine BranchMemory.invoke h.toBacking vu (wrapped.keep _ _ live.page)
    wrapperTag rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro v _ vv uv pageTag
  refine ⟨_, _, rfl, ?_⟩
  exact readField (i := i) (t := t) h.toBacking vv pageTag field
    (fun r ok ext => next r ok ((wrapped.trans uv).trans ext))

end BranchChecksum
