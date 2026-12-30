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

namespace BranchOffset
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput BranchCall SharedHeap SharedFrame
open SharedUse SharedReturn SharedArith

abbrev key (d : Data) :=
  Fields.boundary d.page d.c.keyWidth (Fields.branchTable d.keys.length)
    (Fields.branchKeyStart d.c d.keys.length)

-- Unwrapping a scalar discards the option tag without changing the loans.
private theorem unwrap (s : StateTb) {n : Nat} (plain : Plain usize (word n)) :
    execCoreCallTb {} 0 {} s (.optionUnwrap usize)
      [(opt, .optionVal (some (word n)))] [.some .none] usize [] =
      (.ok (word n) s.mem, .none, s) := by
  change tbUnwrapSome {} 0 [] s usize (word n) .none = _
  unfold tbUnwrapSome
  rw [plain.typed]
  rfl

-- The first key starts at the section boundary. For every later key,
-- the predecessor is in bounds, so its end supplies the start offset.
theorem run {d : Data} {s : StateTb} (h : Ready d s) {i : Nat}
    (hi : i < d.keys.length)
    (sectionCall : Call s 11 body_11 none usize
      (word (Fields.branchKeyStart d.c d.keys.length)) .none)
    (ends : ∀ j, j < d.keys.length → Call s 10 body_10 (some j) opt
      (.optionVal (some (word (key d (j + 1))))) (.some .none)) :
    Call s 9 body_9 (some i) usize (word (key d i)) .none := by
  have small := h.index (Nat.le_of_lt hi)
  have field := h.fields.keys.field i hi
  have room : key d i ≤ d.page.length :=
    Nat.le_trans (Nat.le.intro field.size.symm) field.bound
  have result := Plain.word (Nat.lt_of_le_of_lt room h.fields.header.length)
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (fun _ e => Option.some.inj e ▸ small), result, ?_⟩
  intro root x t live stack post next
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (SharedArith.eq (n := 0) small (by decide)))
    rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  cases i with
  | zero =>
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
    intro y ok grows fresh
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine BranchCall.invoke h (live.extend ok grows) fresh sectionCall
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro z valid more
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    exact next z valid (grows.trans more) 7 1 _ _ _ rfl rfl rfl rfl rfl rfl
      (fun _ => rfl)
  | succ j =>
    have prev := Nat.lt_of_succ_lt hi
    have fits := h.index (Nat.le_of_lt prev)
    refine steps 4 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
    intro y ok grows fresh
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok small) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (sub (n := 1) small (by decide) (Nat.succ_pos j)))
      (pair_ok fits) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok fits) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine BranchCall.invoke h (live.extend ok grows) fresh (ends j prev)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro z valid more
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap _ result) rfl result.typed rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    exact next z valid (grows.trans more) 7 1 _ _ _ rfl rfl rfl rfl rfl rfl
      (fun _ => rfl)

end BranchOffset
