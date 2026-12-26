-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafEnds
import LeafScalar
import LeafSection
import LeafWidth
import WriterSliceOffset

namespace LeafValueEnd
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open LeafContext LeafMir LeafInput LeafCall WriterHeap SharedArith
open SharedFrame (Stack)

variable {d : Data} {s : StateTb} {x : Heap} {t i root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

private abbrev empty := LocalSlot.immediate none

private abbrev args (i : Nat) : Slots :=
  [empty, slot (.ptr builder), slot (word i)]

private abbrev tags := WriterSlice.offsetTags .value

-- The never-typed slot and overflow pairs have no storage markers.
-- They stay live even when the builder skips the fixed-width path.
private abbrev fixedSlots : Slots :=
  [.dead, empty] ++ List.replicate 4 .dead ++ [empty] ++
    List.replicate 4 .dead ++ [empty, empty, empty]

private abbrev sliceSlots : Slots :=
  List.replicate 11 .dead ++ [empty, empty]

private abbrev tested (i : Nat) (present : Bool) : Slots :=
  args i ++ [slot .unit,
    slot (.scalar ⟨.isize, true, BitVec.ofNat 128 present.toNat⟩)] ++
    fixedSlots ++ List.replicate 4 .dead ++ [empty, empty] ++
    List.replicate 6 .dead ++ [empty, empty] ++ sliceSlots

private theorem testWidth (h : Ready d s) (live : Live s x t)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 5 0 3
        (tested i d.c.valueWidth.isSome) (tags t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 5 body_5 [.ptr builder, word i] [tag t, .none]) := by
  have checked (b : Bool) :
      checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 b.toNat⟩)
        (.int .isize true) = true := by cases b <;> rfl
  refine steps 1 rfl ?_
  refine LeafWidth.mention h .value rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafWidth.discriminant h live .value rfl rfl rfl)
    (checked _) rfl rfl ?_
  intro y valid grows _
  exact next y valid grows

private theorem pageBound (h : Ready d s) : d.page.length < 2 ^ 64 :=
  Nat.lt_trans h.stored.small (by decide)

-- Fixed-width values start after the entire key budget. This includes
-- space reserved for keys that the builder has yet to append.
private theorem fixed {w : Nat} (h : Backing d s) (live : Live s x t)
    (pos : LeafEnds.Endpoint d d.layout.values i)
    (present : d.layout.values.width = some w)
    (next : Resume (api root) tbProgramMeta post s stack x 5 body_5
      (word (d.layout.values.endAt d.page i)) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 5 0 3 (tested i true) (tags t)) := by
  have fits := h.stored.valueFits w present
  have succ : i + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt pos.index (Nat.lt_trans h.stored.narrow (by decide))
  have small := Nat.lt_trans (Nat.lt_succ_self i) succ
  have limit := Nat.lt_of_le_of_lt pos.bound (pageBound h.toReady)
  rw [LeafBuild.Column.endAt, present] at limit next
  change keyStart d.c d.count + d.budget + w * (i + 1) < 2 ^ 64 at limit
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) base
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafWidth.payload h.toReady live .value present rfl rfl rfl)
    (word_ok fits) rfl rfl ?_
  intro a va payload _
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.toReady (live.extend va payload) rfl rfl rfl)
    rfl rfl rfl ?_
  intro b vb borrow fresh
  have borrowed := payload.trans borrow
  refine LeafCall.invoke (accessible h) (live.extend vb borrowed) (.inr fresh)
    (LeafSection.run h.toReady) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl ?_
  intro c vc returned
  have pastCall := borrowed.trans returned
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.readBudget h.toReady (live.extend vc pastCall)
      rfl rfl rfl) (word_ok h.stored.budget) rfl rfl ?_
  intro y vy budget _
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start h.stored.budget base)) (pair_ok base) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fits) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add small (by decide) succ)) (pair_ok succ) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok succ) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul fits succ product)) (pair_ok product) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add base product limit)) (pair_ok limit) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  exact next y vy (pastCall.trans budget) 24 0 _ _ _ rfl rfl rfl rfl
    rfl rfl (fun _ => rfl)

-- Local 19 starts at the header size plus the row displacement.
-- With variable-width keys, blocks 12 through 15 add four bytes for
-- every reserved key, including those the builder has yet to write.
private abbrev through24 (i off : Nat) : Slots :=
  args i ++ [.dead, empty] ++ fixedSlots ++ [slot (word off),
    .dead, .dead, .dead, empty, empty]

private abbrev testingKeys (i off : Nat) (missing : Bool) : Slots :=
  through24 i off ++ [slot .unit, slot (.bool missing), empty,
    .dead, .dead, .dead, empty, empty] ++ sliceSlots

private theorem skipKeys {off : Nat} (h : Ready d s) (live : Live s x t)
    (limit : off + offsetBytes d.count d.c.keyWidth.isSome < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 5 17 8
        (WriterSlice.offsetSlots .value i
          (off + offsetBytes d.count d.c.keyWidth.isSome)) (tags t))) :
    Runs (api root) tbProgramMeta post (atFrame s stack x 5 11 0
      (testingKeys i off d.c.keyWidth.isNone) (tags t)) := by
  cases present : d.c.keyWidth with
  | some _ =>
    rw [present] at next
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    exact next x live.valid (.refl _)
  | none =>
    rw [present] at limit next
    change off + 4 * d.count < 2 ^ 64 at limit
    have count : d.count < 2 ^ 64 := Nat.lt_trans h.stored.narrow (by decide)
    have small := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
    have bytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafScalar.readCount h live rfl rfl rfl)
      (word_ok count) rfl rfl ?_
    intro y valid grows _
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) count bytes)) (pair_ok bytes) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok bytes) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add small bytes limit)) (pair_ok limit) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok limit) rfl rfl ?_
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 2 rfl ?_
    exact next y valid grows

private theorem locate (h : Ready d s) (live : Live s x t)
    (small : i < 2 ^ 64) (limit : d.layout.values.slot i < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 5 17 8
        (WriterSlice.offsetSlots .value i (d.layout.values.slot i)) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 5 0 3 (tested i false) (tags t)) := by
  change 4 + 4 * i + offsetBytes d.count d.c.keyWidth.isSome < 2 ^ 64 at limit
  have off := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) off
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small product))
    (pair_ok product) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) product off)) (pair_ok off) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok off) rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowKeyWidth h live rfl rfl rfl) rfl rfl rfl ?_
  intro a va borrow fresh
  refine WriterSteps.call (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (LeafWidth.isNone h va .key fresh _)
    rfl rfl ?_
  intro b vb called
  have checked := borrow.trans called
  refine skipKeys (s := s) (i := i) (stack := stack) h
    (live.extend vb checked) limit ?_
  exact fun y valid grows => next y valid (checked.trans grows)

/-- `RawLeafBuilder::value_end` returns the absolute end of the value.
For a written row, `LeafEnds.value` supplies the endpoint from the
initialized prefix. -/
theorem run (h : Backing d s) (pos : LeafEnds.Endpoint d d.layout.values i) :
    Call s 5 body_5 (some i) (word (d.layout.values.endAt d.page i)) .none := by
  have small : i < 2 ^ 64 :=
    Nat.lt_trans pos.index (Nat.lt_trans h.stored.narrow (by decide))
  have limit := Nat.lt_of_le_of_lt pos.bound (pageBound h.toReady)
  refine ⟨by constructor <;> rfl, ?_, SharedReturn.Plain.word limit, ?_⟩
  · intro j eq
    cases eq
    exact small
  intro root x t live stack post next
  refine testWidth (i := i) (stack := stack) h.toReady live ?_
  intro y vy testedWidth
  have ready := live.extend vy testedWidth
  cases present : d.c.valueWidth with
  | some width =>
    refine fixed h ready pos present ?_
    exact fun z vz grows => next z vz (testedWidth.trans grows)
  | none =>
    have field := pos.variableBytes present
    have offset := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (Nat.lt_of_le_of_lt field.bound (pageBound h.toReady))
    refine locate h.toReady ready small offset ?_
    intro z vz located
    refine WriterSlice.readOffset .value h (ready.extend vz located) field ?_
    exact fun w vw more => next w vw ((testedWidth.trans located).trans more)

end LeafValueEnd
