-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawPlace
import RawPure
import RawScalar
import RawIndex
import WriterLive

namespace RawOffset
open SharedHeap hiding Valid
open Trusted.MirAst Trusted.MirSemantics
open RawContext RawState RawFlow RawPlace Spec TbTrace SharedArith
open WriterHeap (Heap Valid Preserves)

-- The width test moved the reference out of local 94 and the switch
-- moved its result out of local 93. Both slots are still live.
abbrev start (a : Args) (d : Data) :=
  fromStart a ([slot .unit, blank, blank, .dead] ++
    (endPos ++ (table ++ rest .offset d blank)))

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {page : Bytes} {ls : List Allocation}

private abbrev calculating (a : Args) (d : Data) (temps : Slots) :=
  fromStart a ([slot .unit, blank, .dead, blank] ++
    (temps ++ (table ++ rest .offset d blank)))

-- The temporary list starts at local 96. The child count replaces the
-- key count in the calculation when the first child is included.
private abbrev counts (a : Args) (d : Data) (childCount keyCount : LocalSlot) :=
  calculating a d ([blank, blank, wordAt 24, .dead, .dead, blank,
    childCount, keyCount, blank, blank, blank] ++ (dead 3 ++ [blank, blank]))

private abbrev counted (a : Args) (d : Data) := counts a d blank (wordAt a.n)

private abbrev children (a : Args) (d : Data) :=
  counts a d (wordAt (a.n + 1)) .dead

private abbrev measured (a : Args) (d : Data) :=
  calculating a d ((endPos.set 0 blank).set 1 (wordAt (24 * (a.n + 1))))

-- Local 96 keeps the table base while locals 107 through 109 compute
-- the byte displacement of this row.
private abbrev tableSlots (a : Args) :=
  endPos.set 0 (wordAt (8 + 24 * (a.n + 1)))

private abbrev ready (a : Args) (d : Data) :=
  calculating a d
    ((((tableSlots a).set 11 blank).set 12 (wordAt 4)).set 13 blank)

private abbrev indexed (a : Args) (d : Data) :=
  calculating a d ((tableSlots a).set 11 (wordAt (4 * a.i)))

private theorem readCount (a : Args) (h : Running d (some a.key) page s x ls)
    (kind : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2) (count : a.n < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      RawPlace.run .offset post s y 38 6 (counted a d) (tags .offset .none)) :
    RawPlace.run .offset post s x 35 0 (start a d) (tags .offset .none) := by
  refine steps 6 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawPure.size (s := s) (c := {id := 1}) h.valid
    rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
  intro y vy size
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok (n := 24) (by decide)) (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.readCount (mode := .mut) h.ready
      ((h.live tip).extend vy size) kind rfl rfl rfl)
    (word_ok count) (LeafSlice.putLive rfl rfl) rfl ?_
  intro z vz read _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next z vz (size.trans read)

private theorem countChildren (a : Args) (d : Data)
    (count : a.n < 2 ^ 64) (fit : a.n + 1 < 2 ^ 64)
    (next : RawPlace.run .offset post s x 39 2 (children a d)
      (tags .offset .none)) :
    RawPlace.run .offset post s x 38 6 (counted a d) (tags .offset .none) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add count (by decide) fit)) (pair_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next

private theorem measureChildren (a : Args) (d : Data)
    (count : a.n + 1 < 2 ^ 64) (fit : 24 * (a.n + 1) < 2 ^ 64)
    (next : RawPlace.run .offset post s x 40 3 (measured a d)
      (tags .offset .none)) :
    RawPlace.run .offset post s x 39 2 (children a d) (tags .offset .none) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) count fit)) (pair_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next

private theorem tableBase (a : Args) (d : Data)
    (childBytes : 24 * (a.n + 1) < 2 ^ 64)
    (base : 8 + 24 * (a.n + 1) < 2 ^ 64)
    (next : RawPlace.run .offset post s x 42 1 (ready a d)
      (tags .offset .none)) :
    RawPlace.run .offset post s x 40 3 (measured a d) (tags .offset .none) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) childBytes base)) (pair_ok base)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact steps 5 rfl next

private theorem readRow (a : Args) (d : Data) (k : Kept (some a.row) ls s x)
    (valid : Valid s.mem x) (fit : a.i < 2 ^ 64)
    (rowBytes : 4 * a.i < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      RawPlace.run .offset post s y 43 3 (indexed a d) (tags .offset .none)) :
    RawPlace.run .offset post s x 42 1 (ready a d) (tags .offset .none) := by
  refine RawIndex.read (k.active a.row rfl).2 valid fit (k.readable a.row rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
  intro u vu spill
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) fit rowBytes)) (pair_ok rowBytes)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok rowBytes)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next u vu spill

private theorem locate (a : Args) (d : Data)
    (offset : 8 + 24 * (a.n + 1) + 4 * a.i < 2 ^ 64)
    (next : before .offset a d post s x) :
    RawPlace.run .offset post s x 43 3 (indexed a d) (tags .offset .none) := by
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) offset
  have rowBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) offset
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add base rowBytes offset)) (pair_ok offset)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok offset)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next

/-- Execute the offset calculation in `write_nth_key` after the width
test selects the variable-width path. The table follows `n + 1` checksums
and `n + 1` page numbers. The row index is still in the spilled argument. -/
theorem run (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (kind : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → (y.path 1).tip = 2 →
      before .offset a d post s y) :
    RawPlace.run .offset post s x 35 0 (start a d) (tags .offset .none) := by
  have fields := h.stored.fields
  rw [kind] at fields
  have narrow : a.n < 65536 := fields.2.1
  have count : a.n < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have children : a.n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt narrow (by decide)
  have row : a.i < a.n := fields.2.2.1
  have fit := Nat.lt_trans row count
  have rowBound := Nat.le_of_lt (Nat.lt_trans row narrow)
  have offset : 8 + 24 * (a.n + 1) + 4 * a.i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 24 narrow) 8)
      (Nat.mul_le_mul_left 4 rowBound)) (by decide)
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) offset
  have childBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) base
  have rowBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) offset
  refine readCount a h kind tip count ?_
  intro y vy measuredCount
  refine countChildren a d count children ?_
  refine measureChildren a d children childBytes ?_
  refine tableBase a d childBytes base ?_
  refine readRow a d (k.extend measuredCount) vy fit rowBytes ?_
  intro z vz read
  refine locate a d offset ?_
  have grows := measuredCount.trans read
  exact next z (h.extend vz grows) (k.extend grows) ((grows.tip 1).trans tip)

end RawOffset
