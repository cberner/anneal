-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCall
import ValueCheck
import SharedWord

namespace ValueFixed
open Trusted.MirAst Trusted.MirSemantics Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith ReaderBounds ValueCheck

variable {s : StateTb} {d : Data} {x : Loans} {t i root width : Nat}
  {stack : Stack} {post : TerminalOut → Prop}

private abbrev continued (n : Nat) := slot (.adtVal 0 (.tuple [word n]))

-- At bb13 the two Continue payloads are still live. Local 13 holds the
-- value section start and local 17 holds the index of the last key.
private abbrev offsets (i width last start : Nat) : Slots :=
  (options i true).set 8 empty |>.set 9 (slot (word width))
    |>.set 11 empty |>.set 12 empty
    |>.set 13 (continued start) |>.set 17 (continued last)

private theorem finish {start last : Nat} (valid : Valid s.mem x)
    (succ : i + 1 < 18446744073709551616)
    (fits : width < 18446744073709551616)
    (limit : start + width * (i + 1) < 18446744073709551616)
    (next : Resume (api root) tbProgramMeta post s stack x 2 body_2
      (.optionVal (some (word (start + width * (i + 1))))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 2 13 0 (offsets i width last start) (tags t)) := by
  have small := Nat.lt_trans (Nat.lt_succ_self i) succ
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fits) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add small (by decide) succ)) (pair_ok succ) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok succ) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul fits succ product)) (pair_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add base product limit)) (pair_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateOption limit rfl) (SharedWord.option_ok limit)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 9 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next x valid (.refl _) 44 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

-- The last key ends where the values begin, even for variable-width keys.
theorem run (h : Ready d s) (live : Live s x t) (hi : i < d.rows.length)
    (present : d.c.valueWidth = some width)
    (ends : ∀ j, j < d.rows.length → Call s 1 body_1 (some j) opt
      (.optionVal (some (word (key d (j + 1))))) (.some .none))
    (next : Resume (api root) tbProgramMeta post s stack x 2 body_2
      (.optionVal (some (word (value d (i + 1))))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 2 3 5 (options i true) (tags t)) := by
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have fits := h.fields.values.fixedWidth _ present
  have enc := h.stored.value
  rw [present] at enc
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WidthEffects.payload live.valid live.self h.mem h.stored.length
      (ReaderBounds.fits fits) (.inr rfl) rfl enc rfl rfl rfl)
    (word_ok fits) rfl rfl ?_
  intro y ok g _
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 5 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow h (live.extend ok g) rfl rfl rfl) rfl rfl rfl ?_
  intro z valid more fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  -- The count read uses the original receiver tag. It must also preserve
  -- the fresh tag in local 15 for the subsequent key_end call.
  have borrowed := g.trans more
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (readCount h.read valid (borrowed.keep _ _ live.self) rfl rfl rfl)
    (word_ok h.read.small) rfl rfl ?_
  intro u good ext _
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have pos := h.fields.header.positive
  have last := Nat.sub_lt pos (by decide : 0 < 1)
  have lastFits := h.index last
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedWord.checkedSubOne h.read.small pos) rfl
    (SharedWord.option_ok lastFits) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    SharedWord.tryBranchOption rfl (SharedWord.branch_ok lastFits) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 5 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok lastFits) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok lastFits) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have call := ends _ last
  rw [Nat.sub_add_cancel pos] at call
  have grows := borrowed.trans ext
  refine ReaderCall.invoke h (live.extend good grows) (ext.keep _ _ fresh) call
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w validW returned
  have limit : value d (i + 1) < 18446744073709551616 :=
    endBound h.fields.values h.small (values hi)
  have eq : value d (i + 1) = key d d.rows.length + width * (i + 1) := by
    unfold value
    rw [present]
    rfl
  rw [eq] at limit next
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    SharedWord.tryBranchOption rfl (SharedWord.branch_ok base) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have succ : i + 1 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt hi h.read.small
  refine finish (last := d.rows.length - 1) (t := t) validW succ fits limit ?_
  exact fun v okV e => next v okV ((grows.trans returned).trans e)

end ValueFixed
