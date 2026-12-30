-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCall
import ReaderBounds

namespace ValueStart
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open SharedArith

variable {s : StateTb} {d : Data} {i : Nat} {v : Val} {tv : TbTagVal}

private theorem method : Method 8 body_8 (some i) opt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private abbrev empty := LocalSlot.immediate none

-- The receiver in _5 must survive both the reborrow in _8 and the count
-- call. The end of the last key then supplies the start of the first value.
private theorem firstRow (h : Ready d s)
    (counts : Call s 3 body_3 none usize (word d.rows.length) .none)
    (last : Call s 1 body_1 (some (d.rows.length - 1)) opt v tv) :
    Call s 8 body_8 (some 0) opt v tv := by
  refine ⟨method, ReaderBounds.fits (by decide), last.plain, ?_⟩
  intro root x t live stack post next
  refine steps 7 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y vy xy keyTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have ly := live.extend vy xy
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow h ly rfl rfl rfl) rfl rfl rfl ?_
  intro z vz yz countTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have lz := ly.extend vz yz
  refine invoke h lz countTag counts rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl ?_
  intro w vw zw
  change Runs (entryProgForBody program root) tbProgramMeta post
    (atFrame s stack w 8 2 0
      [empty, slot (.ptr Count.ptr), slot (word 0), empty, .dead,
       slot (.ptr Count.ptr), empty, slot (word d.rows.length), empty,
       empty, .dead, .dead, .dead, empty]
      ([.none, tag t, .none, .none, .none, tag x.next] ++
        List.replicate 8 .none))
  have pos := h.fields.header.positive
  have small := h.index (Nat.sub_lt pos (by decide : 0 < 1))
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub h.read.small (by decide) pos))
    (pair_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have yw := yz.trans zw
  refine invoke h (ly.extend vw yw) (yw.keep _ _ keyTag) last
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro u vu wu
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next u vu ((xy.trans yw).trans wu) 8 1 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

-- For a positive index the checked subtraction yields the previous row.
-- The callee writes its option and its tag directly to the return slot.
private theorem laterRow (h : Ready d s) (hi : i + 1 < d.rows.length)
    (prev : Call s 2 body_2 (some i) opt v tv) :
    Call s 8 body_8 (some (i + 1)) opt v tv := by
  have small := h.index hi
  refine ⟨method, ReaderBounds.fits small, prev.plain, ?_⟩
  intro root x t live stack post next
  have cmp := SharedArith.eq small (by decide : 0 < 18446744073709551616)
  rw [decide_eq_false (Nat.succ_ne_zero i)] at cmp
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl cmp)
    rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  change Runs (entryProgForBody program root) tbProgramMeta post
    (atFrame s stack x 8 5 2
      [empty, slot (.ptr Count.ptr), slot (word (i + 1)), empty, .dead,
       .dead, .dead, .dead, .dead, empty, empty, .dead, .dead, empty]
      ([.none, tag t] ++ List.replicate 12 .none))
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y vy xy valueTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have bound := Nat.lt_trans (Nat.lt_succ_self i) small
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub small (by decide) (Nat.succ_pos i)))
    (pair_ok bound) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok bound) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine invoke h (live.extend vy xy) valueTag prev
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z vz yz
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next z vz (xy.trans yz) 8 1 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

theorem run (h : Ready d s) {i : Nat} (hi : i < d.rows.length)
    (counts : Call s 3 body_3 none usize (word d.rows.length) .none)
    (ends1 : ∀ j, j < d.rows.length → Call s 1 body_1 (some j) opt
      (.optionVal (some (word (ReaderBounds.key d (j + 1))))) (.some .none))
    (ends2 : ∀ j, j < d.rows.length → Call s 2 body_2 (some j) opt
      (.optionVal (some (word (ReaderBounds.value d (j + 1))))) (.some .none)) :
    Call s 8 body_8 (some i) opt
      (.optionVal (some (word (ReaderBounds.value d i)))) (.some .none) := by
  cases i with
  | zero =>
    have last := ends1 (d.rows.length - 1) (Nat.sub_lt hi (by decide))
    rw [Nat.sub_add_cancel hi] at last
    exact firstRow h counts last
  | succ j =>
    exact laterRow h hi (ends2 j (Nat.lt_trans (Nat.lt_succ_self j) hi))

end ValueStart
