-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import KeyTable
import ValueTable
import ReaderArray

namespace OffsetRead
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open KeyCheck

variable {s : StateTb} {x : Loans} {d : Data} {t i root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

-- The two methods read different tables but execute the same sequence
-- from the slice load to the return. Name the live locals and checkpoints
-- in each capture so both use the same proof of that sequence.
inductive Column where
  | keys
  | values

namespace Column

abbrev choose {α : Type} (col : Column) (k v : α) : α :=
  match col with
  | .keys => k
  | .values => v

abbrev fn (c : Column) := c.choose 1 2
abbrev body (c : Column) := c.choose body_1 body_2
abbrev beforePage (c : Column) := c.choose KeyTable.beforePage ValueTable.slots
abbrev baseSlots (c : Column) := c.choose KeyTable.baseSlots ValueTable.through50
abbrev tags (c : Column) := c.choose KeyCheck.tags ValueCheck.tags

end Column

variable {u : Nat} {col : Column}

variable {off n : Nat}

abbrev afterGet (col : Column) (i off : Nat) (page : Bytes) : Slots :=
  col.baseSlots i off ++ List.replicate 7 empty ++
    [slot (.adtVal 1 (.tuple [SharedTry.subslice off 4])), empty, empty] ++
    List.replicate 4 .dead ++ [empty, empty, .dead, empty] ++
    [.dead, .dead, .dead, slot (PageInput.view page)]

abbrev getTags (col : Column) (t u : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate (col.choose 32 56) .none ++
    [SharedTry.wrapped u] ++ List.replicate 13 .none ++ [tag 2]

theorem take (h : Ready d s) (live : Live s x t)
    (bound : off + 4 ≤ d.page.length)
    (next : ∀ y u, Valid s.mem y → Extends x y → y.known 1 u →
      Runs (api root) tbProgramMeta post
        (atFrame s stack y col.fn (col.choose 15 32) 0
          (afterGet col i off d.page) (getTags col t u))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x col.fn (col.choose 12 29) 11
        (col.beforePage i off) (col.tags t)) := by
  have stop : off + 4 < 18446744073709551616 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small) (by decide)
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  cases col
  all_goals
    refine ReaderSlices.copy h live rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl ?_
    intro y ok g
    refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (SharedTry.refDeref SharedRules.shared ok (ReaderSlices.page h)
        (g.keep _ _ live.page) h.small (Nat.le_of_eq (Nat.zero_add _))
        rfl rfl rfl) rfl rfl rfl ?_
    intro z valid more fresh
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 2 rfl ?_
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
      (binary rfl rfl (add pos (by decide) stop)) (pair_ok stop)
      rfl rfl ?_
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
    refine ReaderSlices.call (x := z) (m := s.mem) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ReaderSlices.getBytes h valid fresh bound) rfl ?_
    intro w u good ext known
    refine ⟨_, _, rfl, ?_⟩
    exact next w u good ((g.trans more).trans ext) known

abbrev afterCopy (col : Column) (i off n : Nat) (page : Bytes) : Slots :=
  col.baseSlots i off ++ [empty, empty, empty, slot (SharedArray.success 4 n),
    empty, slot (SharedTry.subslice off 4),
    slot (.adtVal 0 (.tuple [SharedTry.subslice off 4]))] ++
    List.replicate 7 .dead ++ [empty, empty, .dead, empty] ++
    [.dead, .dead, .dead, slot (PageInput.view page)]

abbrev copyTags (col : Column) (t field branch : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate (col.choose 30 54) .none ++
    [tag field, SharedTry.wrapped branch] ++
    List.replicate 14 .none ++ [tag 2]

-- The Continue payload has a fresh tag. Each following shared copy
-- gets a tag of its own before TryFrom copies the four bytes.
theorem copy (h : Ready d s) (valid : Valid s.mem x) (known : x.known 1 u)
    (field : Fields.WordAt d.page off 4 n)
    (next : ∀ y a b, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post
        (atFrame s stack y col.fn (col.choose 21 37) 0
          (afterCopy col i off n d.page) (copyTags col t a b))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x col.fn (col.choose 15 32) 0
        (afterGet col i off d.page) (getTags col t u)) := by
  have found := ReaderSlices.page h
  have bound := field.bound
  cases col
  all_goals
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine ReaderSlices.call (x := x) (m := s.mem) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (ReaderSlices.extract h valid known bound) rfl ?_
    intro y a vy xy fresh
    refine ⟨_, _, rfl, ?_⟩
    refine steps 5 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (SharedTry.useField SharedRules.shared vy found fresh h.small
        bound rfl rfl rfl) rfl rfl rfl ?_
    intro z vz yz firstTag
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (SharedTry.useLocal SharedRules.shared vz found firstTag h.small
        bound rfl rfl rfl) rfl rfl rfl ?_
    intro w vw zw secondTag
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (SharedTry.refDeref SharedRules.shared vw found secondTag h.small
        bound rfl rfl rfl) rfl rfl rfl ?_
    intro v vv wv refTag
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.call (x := v) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.arrayTryFromSlice vv h.found refTag h.mem rfl h.small field _)
      (SharedArray.success_ok n) rfl ?_
    intro q vq vq'
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    exact next q z.next a vq ((((xy.trans yz).trans zw).trans wv).trans vq')

-- Unwrap succeeds on this exact array. Decoding uses little endian
-- and widening the u32 to usize preserves the offset.
theorem finish {a b : Nat} (valid : Valid s.mem x)
    (field : Fields.WordAt d.page off 4 n)
    (next : Resume (api root) tbProgramMeta post s stack x col.fn col.body
      (.optionVal (some (word n))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x col.fn (col.choose 21 37) 0
        (afterCopy col i off n d.page) (copyTags col t a b)) := by
  have fits : n < 4294967296 := field.fits
  have small : n < 18446744073709551616 := Nat.lt_trans fits (by decide)
  cases col
  all_goals
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.resultUnwrap _ _ n) rfl (SharedArray.array_ok 4 n) rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.intFromLeBytes _ _ .i32 field.fits) rfl
      (SharedArray.int_ok .i32 field.fits) rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (cast_u32 fits rfl)
      (word_ok small) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 4 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok small) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateOption small rfl) (word_ok small) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 6 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  · exact next x valid (.refl _) 26 0 _ _ _ rfl rfl rfl rfl rfl rfl
      (fun _ => rfl)
  · exact next x valid (.refl _) 44 0 _ _ _ rfl rfl rfl rfl rfl rfl
      (fun _ => rfl)

end OffsetRead
