-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import KeyCheck
import SharedWord

namespace KeyFixed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open ReaderBounds KeyCheck

variable {s : StateTb} {x : Loans} {d : Data} {t i root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

-- A fixed-width key ends at the key section plus the size of the
-- prefix through i. Its in-page bound also bounds both intermediates.
theorem run {width : Nat} (h : Ready d s) (live : Live s x t)
    (hi : i < d.rows.length) (present : d.c.keyWidth = some width)
    (next : Resume (api root) tbProgramMeta post s stack x 1 body_1
      (.optionVal (some (word (key d (i+1))))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 1 3 5 (options i true) (tags t)) := by
  have small := h.index hi
  have fits := h.fields.keys.fixedWidth _ present
  have limit : key d (i+1) < 18446744073709551616 :=
    endBound h.fields.keys h.small (keys hi)
  have eq : key d (i+1) = keyStart d.c d.rows.length + width * (i+1) := by
    unfold key
    rw [present]
    rfl
  rw [eq] at limit next
  have start := KeySection.start_bound d.c h.len
  have succ : i + 1 < 18446744073709551616 := Nat.lt_of_le_of_lt hi h.read.small
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  have enc := h.stored.key
  rw [present] at enc
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WidthEffects.payload live.valid live.self h.mem h.stored.length
      (ReaderBounds.fits fits) (.inl rfl) rfl enc rfl rfl rfl)
    (word_ok fits) rfl rfl ?_
  intro y ok g _
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow h (live.extend ok g) rfl rfl rfl) rfl rfl rfl ?_
  intro z valid more fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine invoke h (live.extend valid (g.trans more)) fresh (keySection h)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w good ext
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
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok succ) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul fits succ product)) (pair_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start product limit)) (pair_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateOption limit rfl) (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 6 rfl ?_
  exact next w good ((g.trans more).trans ext) 26 0 _ _ _ rfl rfl rfl rfl
    rfl rfl (fun _ => rfl)

end KeyFixed
