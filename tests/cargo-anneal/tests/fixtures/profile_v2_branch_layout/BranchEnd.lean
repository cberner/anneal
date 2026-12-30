-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext
import BranchOffset
import BranchWidth
import BranchPlain
import BranchBorrow
import BranchMemory
import ReaderBounds
import ReaderSlices

namespace BranchEnd
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput BranchCall BranchOffset
open SharedHeap SharedFrame SharedUse SharedReturn SharedArith SharedGet

variable {d : Data} {s : StateTb} {x : Loans} {i t root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

private abbrev empty := LocalSlot.immediate none

private abbrev throughTable (i : Nat) (unit disc offset : LocalSlot) : Slots :=
  [empty, slot (.ptr accessor), slot (word i), unit, disc, .dead, empty] ++
    List.replicate 7 .dead ++ [empty, empty, empty, offset] ++
    List.replicate 5 .dead ++ [empty, .dead, .dead, empty, empty] ++
    List.replicate 3 .dead ++ [empty, empty]

private abbrev tailSlots (pageRef : LocalSlot) : Slots :=
  List.replicate 5 .dead ++ [empty, empty, .dead, empty, .dead, .dead, pageRef]

private abbrev disc (present : Bool) :=
  Val.scalar ⟨.isize, true, BitVec.ofNat 128 present.toNat⟩

private abbrev options (i : Nat) (present : Bool) : Slots :=
  throughTable i (slot .unit) (slot (disc present)) .dead ++
    List.replicate 11 .dead ++ tailSlots empty

private abbrev initialTags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 54 .none

private noncomputable abbrev api (root : Nat) := entryProgForBody program root

private theorem checked (b : Bool) :
    checkValV2 (disc b) (.int .isize true) = true := by cases b <;> rfl

private theorem widthTag (h : Ready d s) (live : Live s x t)
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 10 0 3
        (options i d.c.keyWidth.isSome) (initialTags t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 10 body_10 [.ptr accessor, word i] [tag t, .none]) := by
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchWidth.mention h rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchWidth.discriminant h live rfl rfl rfl)
    (checked _) rfl rfl ?_
  intro y vy xy _
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next y vy xy

private theorem fixed {width : Nat} (h : Ready d s) (live : Live s x t)
    (hi : i < d.keys.length) (present : d.c.keyWidth = some width)
    (sectionCall : Call s 11 body_11 none usize
      (word (Fields.branchKeyStart d.c d.keys.length)) .none)
    (next : Resume (api root) tbProgramMeta post s stack x 10 body_10
      (.optionVal (some (word (key d (i + 1))))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 10 0 3 (options i true) (initialTags t)) := by
  have small := h.index (Nat.le_of_lt hi)
  have succ : i + 1 < 18446744073709551616 := h.index hi
  have fits := h.fields.keys.fixedWidth _ present
  have limit : key d (i + 1) < 18446744073709551616 :=
    ReaderBounds.endBound h.fields.keys h.small hi
  have eq : key d (i + 1) =
      Fields.branchKeyStart d.c d.keys.length + width * (i + 1) := by
    unfold key
    rw [present]
    rfl
  rw [eq] at limit next
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchWidth.payload h live present rfl rfl rfl)
    (word_ok fits) rfl rfl ?_
  intro y vy xy _
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h (live.extend vy xy) rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz yz fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend vz (xy.trans yz)) fresh sectionCall
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w vw zw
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
    (binary rfl rfl (add start product limit)) (pair_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateOption limit rfl) (word_ok limit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next w vw ((xy.trans yz).trans zw) 28 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

private theorem getBytes {off dst : Nat} (h : Backing d s 3)
    (valid : Valid s.mem x) (known : x.known 1 t)
    (bound : off + 4 ≤ d.page.length) :
    ReaderSlices.Tagged x s.mem dst (.sliceGetRange byte)
      [(refBytes, PageInput.view d.page),
       (.range usize, .range (UInt64.ofNat off) (UInt64.ofNat (off + 4)))]
      [tag t, .none] ty_15 (.adtVal 1 (.tuple [SharedTry.subslice off 4]))
      SharedTry.wrapped := by
  intro st e
  rw [← e]
  have step := sliceGetRange SharedRules.shared dst (e.symm ▸ valid)
    (e.symm ▸ h.found) known (e.trans h.mem) h.page rfl h.small
    (Nat.le_add_right off 4) bound
  unfold SharedGet.slice at step
  rw [Nat.add_sub_cancel_left] at step
  exact step

private theorem extract {off dst : Nat} (h : Backing d s 3)
    (valid : Valid s.mem x) (known : x.known 1 t)
    (bound : off + 4 ≤ d.page.length) :
    ReaderSlices.Tagged x s.mem dst (.tryBranchOption refBytes)
      [(ty_15, .adtVal 1 (.tuple [SharedTry.subslice off 4]))]
      [SharedTry.wrapped t] ty_36
      (.adtVal 0 (.tuple [SharedTry.subslice off 4])) SharedTry.wrapped := by
  intro st e
  rw [← e]
  exact SharedTry.tryBranchOption SharedRules.shared (e.symm ▸ valid)
    (e.symm ▸ h.find) known h.small bound dst

private abbrev pageSlots (d : Data) (i off : Nat) : Slots :=
  throughTable i .dead empty (slot (word off)) ++ List.replicate 9 empty ++
    [slot (PageInput.view d.page), empty] ++ tailSlots (slot (.ptr wrapper))

private abbrev pageTags (t a : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 40 .none ++ [tag a] ++
    List.replicate 12 .none ++ [tag 2]

private theorem readField {off n a : Nat} (h : Backing d s 3)
    (valid : Valid s.mem x) (pageTag : x.known 1 a)
    (field : Fields.WordAt d.page off 4 n)
    (next : Resume (api root) tbProgramMeta post s stack x 10 body_10
      (.optionVal (some (word n))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 10 16 0 (pageSlots d i off) (pageTags t a)) := by
  have stop := Nat.lt_of_le_of_lt field.bound h.fields.header.length
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ 4) stop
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
    (getBytes h vy fullTag field.bound) rfl ?_
  intro z _ vz yz sliceTag
  refine ⟨_, _, rfl, ?_⟩
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine ReaderSlices.call (x := z) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (extract h vz sliceTag field.bound) rfl ?_
  intro w _ vw zw payloadTag
  refine ⟨_, _, rfl, ?_⟩

  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.useField SharedRules.shared vw h.find payloadTag h.small
      field.bound rfl rfl rfl) rfl rfl rfl ?_
  intro p vp wp firstTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := p) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.useLocal SharedRules.shared vp h.find firstTag h.small
      field.bound rfl rfl rfl) rfl rfl rfl ?_
  intro q vq pq secondTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := q) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared vq h.find secondTag h.small
      field.bound rfl rfl rfl) rfl rfl rfl ?_
  intro r vr qr refTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := r) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.arrayTryFromSlice vr h.found refTag h.mem h.page h.small
      field _) (SharedArray.success_ok n) rfl ?_
  intro v vv rv
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  have fits : n < 4294967296 := field.fits
  have small : n < 18446744073709551616 := Nat.lt_trans fits (by decide)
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
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateOption small rfl) (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have taken := (xy.trans yz).trans zw
  have copied := (wp.trans pq).trans (qr.trans rv)
  exact next v vv (taken.trans copied) 28 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

private theorem table (h : Ready d s) (live : Live s x t)
    (hi : i < d.keys.length) (absent : d.c.keyWidth = none)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none)
    (next : Resume (api root) tbProgramMeta post s stack x 10 body_10
      (.optionVal (some (word (key d (i + 1))))) (.some .none)) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 10 0 3 (options i false) (initialTags t)) := by
  have field := ReaderBounds.field h.fields.keys absent hi
  have pos : 8 + 24 * (d.keys.length + 1) + 4 * i < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) field.bound)
      h.fields.header.length
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pos
  have childBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) base
  have delta := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pos
  have small := h.index (Nat.le_of_lt hi)
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchPlain.size live.valid
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro y vy xy
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h (live.extend vy xy) rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz yz fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend vz (xy.trans yz)) fresh counts
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w vw zw

  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) h.children childBytes))
    (pair_ok childBytes) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok childBytes) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) childBytes base)) (pair_ok base) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small delta)) (pair_ok delta) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok delta) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add base delta pos)) (pair_ok pos) rfl rfl ?_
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
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  have counted := (xy.trans yz).trans zw
  refine BranchBorrow.copy h (live.extend vw counted)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro u vu wu
  have copied := counted.trans wu
  refine SharedSteps.read (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchBorrow.wrapRef h.toBacking vu (copied.keep _ _ live.wrapper)
      rfl rfl rfl) rfl rfl rfl ?_
  intro v vv uv wrapperTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have wrapped := copied.trans uv
  refine BranchMemory.invoke h.toBacking vv (wrapped.keep _ _ live.page)
    wrapperTag rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro r _ ok vr pageTag
  refine ⟨_, _, rfl, ?_⟩
  exact readField (i := i) (t := t) h.toBacking ok pageTag field
    (fun q vq more => next q vq ((wrapped.trans vr).trans more))

theorem run (h : Ready d s) (hi : i < d.keys.length)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none)
    (sectionCall : Call s 11 body_11 none usize
      (word (Fields.branchKeyStart d.c d.keys.length)) .none) :
    Call s 10 body_10 (some i) opt
      (.optionVal (some (word (key d (i + 1))))) (.some .none) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ReaderBounds.fits (h.index (Nat.le_of_lt hi)),
    Plain.someWord (ReaderBounds.endBound h.fields.keys h.small hi), ?_⟩
  intro root x t live stack post next
  refine widthTag h live ?_
  intro y vy xy
  have active := live.extend vy xy
  cases width : d.c.keyWidth with
  | some w =>
    exact fixed h active hi width sectionCall
      (fun z vz yz => next z vz (xy.trans yz))
  | none =>
    exact table h active hi width counts
      (fun z vz yz => next z vz (xy.trans yz))

end BranchEnd
