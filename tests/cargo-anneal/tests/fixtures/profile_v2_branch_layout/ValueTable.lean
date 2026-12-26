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

namespace ValueTable
open Trusted.MirAst Trusted.MirSemantics Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith ValueCheck

private abbrev through42 (i pos : Nat) : Slots :=
  args i ++ [empty, .dead, .dead, .dead, .dead, empty, .dead, empty] ++
    tailSlots.take 26 ++ [slot (word pos), .dead, .dead, .dead, empty, empty]

-- The assertions move the overflow flags and the assignments move the
-- results. Both paths leave _49 and _50 empty, even when keys vary in size.
abbrev through50 (i pos : Nat) : Slots :=
  through42 i pos ++ List.replicate 6 .dead ++ [empty, empty]

private abbrev lastEight : Slots :=
  [empty, empty, .dead, empty, .dead, .dead, .dead, empty]

private abbrev pending : Slots := List.replicate 14 .dead ++ lastEight

-- At bb29 statement 11, _37 holds the byte position of row i's offset.
-- The next statement copies the receiver's shared slice reference into _72.
abbrev slots (i pos : Nat) : Slots :=
  through50 i pos ++ List.replicate 9 empty ++ List.replicate 5 .dead ++
    lastEight

private abbrev testing (i pos : Nat) (missing : Bool) : Slots :=
  through42 i pos ++ [slot .unit, slot (.bool missing), empty, .dead,
    .dead, .dead, empty, empty] ++ pending

variable {s : StateTb} {x : Loans} {d : Data} {t i root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

private theorem indexOffset (small : i < 18446744073709551616)
    (bound : 4 + 4 * i < 18446744073709551616)
    (next : Runs (api root) tbProgramMeta post (atFrame s stack x 2 22 2
      (through50 i (4 + 4 * i) ++ pending) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 2 3 5 (options i false) (tags t)) := by
  have mulBound := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  refine steps 8 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small mulBound))
    (pair_ok mulBound) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok mulBound) rfl rfl ?_
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) mulBound bound))
    (pair_ok bound) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok bound) rfl rfl ?_
  exact steps 1 rfl next

private theorem checkKey {pos : Nat} (h : Ready d s) (live : Live s x t)
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 2 23 0
        (testing i pos d.c.keyWidth.isNone) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 2 22 2 (through50 i pos ++ pending) (tags t)) := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (project h.read live.valid live.self h.read.key rfl rfl rfl rfl rfl)
    rfl rfl rfl ?_
  intro y ok grows fresh
  refine SharedSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (isNone ok h.read.key fresh _)
    rfl rfl ?_
  intro z valid more
  exact next z valid (grows.trans more)

private theorem addKeys {pos : Nat} (h : Ready d s) (live : Live s x t)
    (bound : pos + offsetBytes d.rows.length d.c.keyWidth.isSome <
      18446744073709551616)
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 2 29 2
        (through50 i (pos + offsetBytes d.rows.length d.c.keyWidth.isSome) ++
          pending) (tags t))) :
    Runs (api root) tbProgramMeta post (atFrame s stack x 2 23 0
      (testing i pos d.c.keyWidth.isNone) (tags t)) := by
  cases eq : d.c.keyWidth with
  | some width =>
    rw [eq] at next
    refine steps 6 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    exact next x live.valid (.refl _)
  | none =>
    rw [eq] at next bound
    change pos + 4 * d.rows.length < 18446744073709551616 at bound
    have small := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
    have mulBound := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
    refine steps 6 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (readCount h.read live.valid live.self rfl rfl rfl)
      (word_ok h.read.small) rfl rfl ?_
    intro y ok grows _
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) h.read.small mulBound))
      (pair_ok mulBound) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok mulBound) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add small mulBound bound)) (pair_ok bound) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok bound) rfl rfl ?_
    refine steps 5 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    exact next y ok grows

-- The MIR adds the row displacement before skipping the key offset table.
-- The column bound covers that sum and every intermediate operation.
theorem run (h : Ready d s) (live : Live s x t) (hi : i < d.rows.length)
    (absent : d.c.valueWidth = none)
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 2 29 11
        (slots i (Fields.valueTable d.c d.rows.length + 4 * i)) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 2 3 5 (options i false) (tags t)) := by
  have entry := h.fields.values.offset absent i (ReaderBounds.values hi)
  have bound := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right _ _) entry.bound) h.fields.header.length
  have order : Fields.valueTable d.c d.rows.length + 4 * i =
      4 + 4 * i + offsetBytes d.rows.length d.c.keyWidth.isSome :=
    Nat.add_right_comm _ _ _
  rw [order] at bound next
  refine indexOffset (h.index hi)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound) ?_
  refine checkKey h live ?_
  intro y ok grows
  refine addKeys h (live.extend ok grows) bound ?_
  intro z valid more
  refine steps 9 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next z valid (grows.trans more)

end ValueTable
