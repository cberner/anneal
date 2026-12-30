-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadRecord
import ReadMir

namespace KeySection
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir
open SharedFrame SharedHeap ReadRecord SharedArith TbTrace

abbrev empty := LocalSlot.immediate none
abbrev args (n : Nat) : Slots := [empty, slot (.ptr addr), slot (word n)]
abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 17 .none
abbrev tailSlots : Slots :=
  List.replicate 6 .dead ++ [empty, empty]
abbrev checkKey (answer : Bool) : Slots :=
  args 4 ++ [slot .unit, slot (.bool answer), empty] ++
    List.replicate 3 .dead ++ [empty,empty] ++ tailSlots

variable {s : StateTb} {t n root : Nat} {x : Loans} {c : Config} {stack : Stack}
  {post : TerminalOut → Prop}

noncomputable abbrev api (root : Nat) := entryProgForBody program root

private theorem firstWidth (h : Conditions s.mem c n)
    (valid : Valid s.mem x) (known : x.known 2 t)
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (api root) tbProgramMeta post
        (atFrame s stack z 7 1 0 (checkKey c.keyWidth.isNone) (tags t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 7 body_7 [.ptr addr] [tag t]) := by
  refine steps 5 rfl ?_
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (project h valid known h.key rfl rfl rfl rfl rfl)
    rfl rfl rfl ?_
  intro y ok grows fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (isNone ok h.key fresh _)
    rfl rfl ?_
  intro z valid' grows'
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next z valid' (grows.trans grows')

private theorem four_bytes (bound : n < 65536) :
    4 * n < 18446744073709551616 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < 4))
    (by decide)

abbrev between (n : Nat) : Slots :=
  args n ++ [slot .unit, empty] ++ List.replicate 4 .dead ++
    [empty, empty] ++ tailSlots

private theorem keyTable (h : Conditions s.mem c n)
    (valid : Valid s.mem x) (known : x.known 2 t)
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (api root) tbProgramMeta post
        (atFrame s stack z 7 7 0
          (between (4 + offsetBytes n c.keyWidth.isSome)) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 1 0 (checkKey c.keyWidth.isNone) (tags t)) := by
  cases eq : c.keyWidth with
  | some width =>
    rw [eq] at next
    refine steps 4 rfl ?_
    exact next x valid (.refl _)
  | none =>
    rw [eq] at next
    have mulBound := four_bytes h.count
    have sumBound : 4 + 4 * n < 18446744073709551616 :=
      Nat.lt_trans (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_left h.count (by decide : 0 < 4)) 4)
        (by decide)
    refine steps 6 rfl ?_
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (readCount h valid known rfl rfl rfl) (word_ok h.small)
      rfl rfl ?_
    intro y valid' grows _
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) h.small mulBound))
      (pair_ok mulBound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok mulBound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add (by decide) mulBound sumBound))
      (pair_ok sumBound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok sumBound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 3 rfl ?_
    exact next y valid' grows

abbrev checkValue (m : Nat) (answer : Bool) : Slots :=
  args m ++ List.replicate 6 .dead ++ [empty, empty, slot .unit,
    slot (.bool answer), empty] ++ List.replicate 3 .dead ++ [empty, empty]

private theorem secondWidth {m : Nat} (h : Conditions s.mem c n)
    (valid : Valid s.mem x) (known : x.known 2 t)
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (api root) tbProgramMeta post
        (atFrame s stack z 7 8 0
          (checkValue m c.valueWidth.isNone) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 7 0 (between m) (tags t)) := by
  refine steps 5 rfl ?_
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (project h valid known h.value rfl rfl rfl rfl rfl)
    rfl rfl rfl ?_
  intro y ok grows fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (isNone ok h.value fresh _)
    rfl rfl ?_
  intro z valid' grows'
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next z valid' (grows.trans grows')

abbrev leave (n : Nat) : Slots :=
  args n ++ List.replicate 6 .dead ++ [empty, empty, slot .unit, empty] ++
    List.replicate 4 .dead ++ [empty, empty]

private theorem valueTable {m : Nat} (h : Conditions s.mem c n)
    (valid : Valid s.mem x) (known : x.known 2 t)
    (small : m < 18446744073709551616)
    (bound : m + 4 * n < 18446744073709551616)
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs (api root) tbProgramMeta post
        (atFrame s stack z 7 14 0
          (leave (m + offsetBytes n c.valueWidth.isSome)) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 8 0 (checkValue m c.valueWidth.isNone) (tags t)) := by
  cases eq : c.valueWidth with
  | some width =>
    rw [eq] at next
    refine steps 4 rfl ?_
    exact next x valid (.refl _)
  | none =>
    rw [eq] at next
    have mulBound := four_bytes h.count
    refine steps 6 rfl ?_
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (readCount h valid known rfl rfl rfl) (word_ok h.small)
      rfl rfl ?_
    intro y valid' grows _
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) h.small mulBound))
      (pair_ok mulBound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok mulBound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add small mulBound bound))
      (pair_ok bound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok bound) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 3 rfl ?_
    exact next y valid' grows

private theorem finish {m : Nat} (small : m < 18446744073709551616)
    (valid : Valid s.mem x)
    (next : Resume (api root) tbProgramMeta post s stack x 7 body_7
      (word m) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 7 14 0 (leave m) (tags t)) := by
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  exact next x valid (.refl _) 14 4 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

theorem offset_bound (n : Nat) (fixed : Bool) :
    offsetBytes n fixed ≤ 4 * n := by
  cases fixed
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem bound (c : Config) {n : Nat} (small : n < 65536) :
    4 + offsetBytes n c.keyWidth.isSome + 4 * n < 18446744073709551616 := by
  have near : 4 * n ≤ 4 * 65536 := Nat.mul_le_mul_left _ (Nat.le_of_lt small)
  have a := Nat.le_trans (offset_bound n c.keyWidth.isSome) near
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left a 4) near)
    (by decide)

theorem start_bound (c : Config) {n : Nat} (small : n < 65536) :
    keyStart c n < 18446744073709551616 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (offset_bound n _) _)
    (bound c small)

-- Every width combination reaches the same return block. A variable
-- column contributes one u32 offset for every row, a fixed one none.
theorem run (root : Nat) (h : Conditions s.mem c n)
    (valid : Valid s.mem x) (known : x.known 2 t) :
    Executes (api root) tbProgramMeta s x 7 body_7 [.ptr addr] [tag t]
      (word (keyStart c n)) .none := by
  intro stack post next
  have limit := bound c h.count
  have small := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  refine firstWidth h valid known ?_
  intro y vy a
  refine keyTable h vy (a.keep _ _ known) ?_
  intro z vz b
  refine secondWidth h vz ((a.trans b).keep _ _ known) ?_
  intro w vw d
  have e := (a.trans b).trans d
  refine valueTable h vw (e.keep _ _ known) small limit ?_
  intro u vu f
  refine finish (start_bound c h.count) vu ?_
  exact fun r vr g => next r vr ((e.trans f).trans g)

end KeySection
