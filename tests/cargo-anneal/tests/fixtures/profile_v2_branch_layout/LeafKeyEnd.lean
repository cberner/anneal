-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafSection
import LeafWidth
import LeafEnds
import WriterSliceOffset

namespace LeafKeyEnd
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput LeafContext LeafCall
open WriterHeap SharedArith
open SharedFrame (Stack)
open WriterSlice (offsetSlots offsetTags)

variable {d : Data} {s : StateTb} {x : Heap} {i t root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

private abbrev empty := LocalSlot.immediate none

private abbrev discriminant (present : Bool) :=
  Val.scalar ⟨.isize, true, BitVec.ofNat 128 present.toNat⟩

private abbrev tested (i : Nat) (present : Bool) : Slots :=
  [empty, slot (.ptr builder), slot (word i), slot .unit,
    slot (discriminant present), .dead, empty] ++
    List.replicate 6 .dead ++ [empty, empty, empty] ++
    List.replicate 4 .dead ++ [empty, empty] ++
    List.replicate 11 .dead ++ [empty, empty]

private theorem checked (b : Bool) :
    checkValV2 (discriminant b) (.int .isize true) = true := by
  cases b <;> rfl

private theorem testWidth (h : Ready d s) (live : Live s x t)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 4 0 3
        (tested i d.layout.keys.width.isSome) (offsetTags .key t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 4 body_4 [.ptr builder, word i] [tag t, .none]) := by
  refine steps 1 rfl ?_
  refine LeafWidth.mention h .key rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafWidth.discriminant h live .key rfl rfl rfl)
    (checked _) rfl rfl ?_
  intro y valid grows _
  exact next y valid grows

private theorem pageOffsetFits {n : Nat} (h : Backing d s)
    (bound : n ≤ d.page.length) : n < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt bound h.stored.small) (by decide)

-- The count bounds i + 1 even for zero-width keys. The endpoint bounds
-- both the section start and the product before the final addition.
private theorem fixed {w : Nat} (h : Backing d s) (live : Live s x t)
    (pos : LeafEnds.Endpoint d d.layout.keys i)
    (width : d.layout.keys.width = some w)
    (next : Resume (api root) tbProgramMeta post s stack x 4 body_4
      (word (d.layout.keys.endAt d.page i)) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 4 0 3 (tested i true) (offsetTags .key t)) := by
  have count : d.count < 2 ^ 64 := Nat.lt_trans h.stored.narrow (by decide)
  have small := Nat.lt_trans pos.index count
  have succ : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt pos.index count
  have fits := h.stored.keyFits w width
  have limit := pageOffsetFits h pos.bound
  have stop : d.layout.keys.endAt d.page i =
      keyStart d.c d.count + w * (i + 1) := by
    unfold Column.endAt
    rw [width]
    rfl
  rw [stop] at limit next
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafWidth.payload h.toReady live .key width rfl rfl rfl)
    (word_ok fits) rfl rfl ?_
  intro y vy xy _
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.toReady (live.extend vy xy) rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz yz fresh
  refine LeafCall.invoke (accessible h) (live.extend vz (xy.trans yz))
    (.inr fresh) (LeafSection.run h.toReady)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro a va za
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fits) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add small (by decide) succ)) (pair_ok succ) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok succ) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul fits succ product)) (pair_ok product) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start product limit)) (pair_ok limit) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok limit) rfl rfl ?_
  refine steps 5 rfl ?_
  exact next a va ((xy.trans yz).trans za) 16 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

-- The key table starts immediately after the four-byte header.
private theorem position (small : i < 2 ^ 64) (pos : 4 + 4 * i < 2 ^ 64)
    (next : Runs (api root) tbProgramMeta post
      (atFrame s stack x 4 9 8
        (offsetSlots .key i (4 + 4 * i)) (offsetTags .key t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 4 0 3 (tested i false) (offsetTags .key t)) := by
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pos
  refine steps 8 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small product)) (pair_ok product)
    rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok product) rfl rfl ?_
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) product pos)) (pair_ok pos) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  exact steps 7 rfl next

/-- The builder returns the absolute key end and preserves the caller's
active tags through both the fixed-width and offset-table paths. -/
theorem run (h : Backing d s) (pos : LeafEnds.Endpoint d d.layout.keys i) :
    LeafCall.Call s 4 body_4 (some i)
      (word (d.layout.keys.endAt d.page i)) .none := by
  have small : i < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans pos.index h.stored.narrow) (by decide)
  have limit := pageOffsetFits h pos.bound
  refine ⟨by constructor <;> rfl, ?_, SharedReturn.Plain.word limit, ?_⟩
  · intro n same
    cases same
    exact small
  intro root x t live stack post next
  refine testWidth h.toReady live ?_
  intro y valid grows
  have active := live.extend valid grows
  have resume : Resume (api root) tbProgramMeta post s stack y 4 body_4
      (word (d.layout.keys.endAt d.page i)) .none :=
    fun z vz yz => next z vz (grows.trans yz)
  cases width : d.layout.keys.width with
  | some w => exact fixed h active pos width resume
  | none =>
    have field : Fields.WordAt d.page (4 + 4 * i) 4
        (d.layout.keys.endAt d.page i) := pos.variableBytes width
    have off := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (pageOffsetFits h field.bound)
    refine position small off ?_
    exact WriterSlice.readOffset .key h active field resume

end LeafKeyEnd
