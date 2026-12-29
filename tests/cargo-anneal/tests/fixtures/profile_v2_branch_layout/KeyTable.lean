-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import KeyCheck
import ReaderSlices

namespace KeyTable
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open ReaderBounds KeyCheck

variable {s : StateTb} {x : Loans} {d : Data} {t i root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

abbrev baseSlots (i off : Nat) : Slots :=
  args i ++ [empty] ++ List.replicate 4 .dead ++ [empty, .dead, empty] ++
    List.replicate 7 .dead ++ [empty, empty, empty, slot (word off)] ++
    [.dead, .dead, .dead, empty, empty]

abbrev beforePage (i off : Nat) : Slots :=
  baseSlots i off ++ List.replicate 9 empty ++
    List.replicate 5 .dead ++ [empty, empty, .dead, empty] ++
    [.dead, .dead, .dead, empty]

-- With variable-width keys there is one u32 end in the first table
-- for each row. Its position and the four bytes following it fit.
theorem position (h : Ready d s) (hi : i < d.rows.length)
    (next : Runs (api root) tbProgramMeta post (atFrame s stack x 1 12 11
      (beforePage i (4 + 4 * i)) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 1 3 5 (options i false) (tags t)) := by
  have small := h.index hi
  have four := Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hi h.len)
    (by decide : 0 < 4)
  have product : 4 * i < 18446744073709551616 :=
    Nat.lt_trans four (by decide)
  have pos : 4 + 4 * i < 18446744073709551616 :=
    Nat.lt_trans (Nat.add_lt_add_left four 4) (by decide)
  refine steps 8 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small product)) (pair_ok product)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) product pos)) (pair_ok pos)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact steps 10 rfl next

end KeyTable
