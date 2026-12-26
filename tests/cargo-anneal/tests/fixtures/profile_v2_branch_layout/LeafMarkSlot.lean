-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafLocals
import LeafOffset
import LeafScalar

namespace LeafMarkSlot
open Trusted.MirAst Trusted.MirSemantics TbTrace SharedArith
open Spec (Entry word offsetBytes)
open LeafContext LeafState LeafPlan LeafLocals LeafOffset WriterHeap
open LeafSlots (blank dead)
open LeafWidth (Field)
open WriterSlice (pick)

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

/-- The key and value starts are in locals 50 and 58. Local 69, shared
by both offset calculations, is still dead. -/
abbrev placed (a : Entry) (k v : Nat) :=
  starts a k v (.dead :: (table ++ (offset ++ (payload ++
    (assertion .dead ++ trailing (List.replicate 4 blank))))))

private abbrev afterTable (c : Field) (d : Data) :=
  pick c [] skip ++ (offset ++ suffix c d blank)

private abbrev tested (c : Field) (d : Data) (a : Entry) (missing : Bool) :=
  beforeTable c d a ([slot .unit, slot (.bool missing), blank] ++
    (dead 4 ++ ([blank, blank] ++ afterTable c d)))

-- Both tables use the four-byte header plus the row displacement.
-- Only the value table needs a further adjustment for the key table.
private theorem locate (c : Field) (p : Attempt d a)
    (limit : 4 + 4 * d.index < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 30 56) 2
      (tableAt c d a (4 + 4 * d.index) (afterTable c d)) (tagList c d .none)) :
    LeafPlan.run d a s x (pick c 26 52) 0
      (tested c d a true) (tagList c d .none) := by
  have product := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
  cases c
  all_goals
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok p.index) rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) p.index product))
      (pair_ok product) rfl rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok product) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add (by decide) product limit))
      (pair_ok limit) rfl rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok limit) rfl rfl ?_
    exact steps 1 rfl next

private abbrev testedKeys (d : Data) (a : Entry) (missing : Bool) :=
  tableAt .value d a (4 + 4 * d.index)
    ([slot .unit, slot (.bool missing), blank,
      .dead, .dead, .dead, blank, blank] ++ (offset ++ suffix .value d blank))

-- For variable-width keys, the value table follows one key slot per
-- planned row. Local 140 loads the full count, including unwritten rows.
private theorem skipKeys (h : Running d (some a) (mid d a) s x)
    (tip : (x.path 1).tip = 2)
    (limit : off .value d < 2 ^ 64)
    (next : ∀ y, Running d (some a) (mid d a) s y → (y.path 1).tip = 2 →
      loaded .value d a s y) :
    LeafPlan.run d a s x 57 0 (testedKeys d a d.c.keyWidth.isNone)
      (budgetTags d) := by
  have pos : off .value d =
      4 + 4 * d.index + offsetBytes d.count d.c.keyWidth.isSome := rfl
  unfold loaded prepared address at next
  rw [pos] at limit next
  cases width : d.c.keyWidth with
  | some _ =>
    rw [width] at next
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    exact next x h tip
  | none =>
    rw [width] at limit next
    change 4 + 4 * d.index + 4 * d.count < 2 ^ 64 at limit
    have count : d.count < 2 ^ 64 := Nat.lt_trans h.stored.narrow (by decide)
    have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
    have bytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafScalar.readCount h.ready (h.live tip) rfl rfl rfl)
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
      (binary rfl rfl (add start bytes limit)) (pair_ok limit) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok limit) rfl rfl ?_
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine steps 2 rfl ?_
    exact next y (h.extend valid grows) ((grows.tip _).trans tip)

-- The fixed-width path bypasses the table write. Its pointer local
-- remains blank and has no tag at the payload checkpoint.
private theorem branch (c : Field) (h : Running d (some a) (page c d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (write : ∀ y, Running d (some a) (page c d a) s y → (y.path 1).tip = 2 →
      c.width d = none → loaded c d a s y)
    (fixed : ∀ n, c.width d = some n →
      LeafPlan.run d a s x (pick c 41 74) 2
        (beforeTable c d a (table ++ afterTable c d)) (tagList c d .none)) :
    LeafPlan.run d a s x (pick c 26 52) 0
      (tested c d a (c.width d).isNone) (tagList c d .none) := by
  cases width : c.width d with
  | some n =>
    have next := fixed n width
    cases c <;> exact steps 6 rfl next
  | none =>
    have bound := tableBound c p width
    have limit : off c d < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small) (by decide))
    have start : 4 + 4 * d.index < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (column c d).skip) limit
    refine locate c p start ?_
    cases c with
    | key => exact write x h tip width
    | value =>
      refine steps 3 rfl ?_
      refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
        rfl rfl (LeafScalar.borrowKeyWidth h.ready (h.live tip) rfl rfl rfl)
        rfl rfl rfl ?_
      intro y valid grows fresh
      refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl
        (LeafWidth.isNone h.ready valid .key fresh _) rfl rfl ?_
      intro z ok more
      have kept := grows.trans more
      refine skipKeys (s := s) (h.extend ok kept) ((kept.tip _).trans tip)
        limit ?_
      exact fun w hw tw => write w hw tw width

/-- Load the row index into local 69. Variable-width keys use the slot
immediately after the header and the preceding key offsets. -/
theorem key (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (p : Attempt d a)
    (write : ∀ y, Running d (some a) d.page s y → (y.path 1).tip = 2 →
      d.c.keyWidth = none → LeafOffset.loaded .key d a s y)
    (fixed : ∀ y n, Running d (some a) d.page s y → (y.path 1).tip = 2 →
      d.c.keyWidth = some n →
      LeafPlan.run d a s y 41 2 (keyData d a) (keyTags d)) :
    LeafPlan.run d a s x 25 1 (placed a (k d) (v d)) := by
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.readWritten h.ready (h.live tip) rfl rfl rfl)
    (word_ok p.index) rfl rfl ?_
  intro y valid grows _
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowKeyWidth h.ready
      ((h.live tip).extend valid grows) rfl rfl rfl) rfl rfl rfl ?_
  intro z ok borrow fresh
  refine WriterSteps.call (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (LeafWidth.isNone h.ready ok .key fresh _)
    rfl rfl ?_
  intro w vw called
  have kept := (grows.trans borrow).trans called
  have hw := h.extend vw kept
  have tw := (kept.tip 1).trans tip
  refine branch (s := s) .key hw tw p write ?_
  intro n width
  have next := fixed w n hw tw width
  change d.c.keyWidth = some n at width
  unfold keyData keyTags keyPtr keyTag at next
  rw [width] at next
  exact next

/-- Select the value table on the page after the key write, retaining
the optional key pointer and its tag across the width test. -/
theorem value (h : Running d (some a) (mid d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (write : ∀ y, Running d (some a) (mid d a) s y → (y.path 1).tip = 2 →
      d.c.valueWidth = none → LeafOffset.loaded .value d a s y)
    (fixed : ∀ y n, Running d (some a) (mid d a) s y → (y.path 1).tip = 2 →
      d.c.valueWidth = some n →
      LeafPlan.run d a s y 74 2 (valueData d a) (valueTags d)) :
    LeafPlan.run d a s x 50 5 (valueTable d a) (budgetTags d) := by
  refine steps 3 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowValueWidth h.ready (h.live tip) rfl rfl rfl)
    rfl rfl rfl ?_
  intro y valid grows fresh
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (LeafWidth.isNone h.ready valid .value fresh _) rfl rfl ?_
  intro z ok called
  have kept := grows.trans called
  have hz := h.extend ok kept
  have tz := (kept.tip 1).trans tip
  refine branch (s := s) .value hz tz p write ?_
  intro n width
  have next := fixed z n hz tz width
  change d.c.valueWidth = some n at width
  unfold valueData valueTags valPtr valTag at next
  rw [width] at next
  exact next

end LeafMarkSlot
