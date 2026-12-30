-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawIncrement
import RawIndex
import RawPure
import WriterLive

namespace RawAddress
open SharedHeap hiding Valid
open Trusted.MirAst Trusted.MirSemantics
open RawContext RawState RawPlace SharedArith TbTrace
open RawFlow (Kept)
open WriterHeap (Heap Valid Preserves)
open Spec (Bytes)

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {page : Bytes} {ls : List Allocation}

private theorem bounds {a : Args} (h : Running d (some a.key) page s x ls)
    (kind : d.kind = .branch a.width a.n (a.i + 1)) :
    a.i < a.n ∧ a.n < 65536 := by
  have fields := h.stored.fields
  rw [kind] at fields
  exact ⟨fields.2.2.1, fields.2.1⟩

private theorem checksumBounds {i : Nat} (small : i < 65536) :
    i < 2 ^ 64 ∧ i + 1 < 2 ^ 64 ∧ 8 + 16 * (i + 1) < 2 ^ 64 :=
  ⟨Nat.lt_trans small (by decide), Nat.lt_of_le_of_lt small (by decide),
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 16 small) 8)
      (by decide)⟩

theorem checksum (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (kind : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → (y.path 1).tip = 2 →
      before .nthSum a d post s y) :
    run .nthSum post s x 5 1 (RawIncrement.enter a) (tags .nthSum .none) := by
  let ⟨lt, count⟩ := bounds h kind
  let ⟨fit, child, offset⟩ := checksumBounds (Nat.lt_trans lt count)
  have skip := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) offset

  refine steps 6 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawIndex.read (k.active a.row rfl).2 h.valid fit (k.readable a.row rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro y valid grows

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add fit (by decide) child)) (pair_ok child) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok child) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) child skip)) (pair_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) skip offset)) (pair_ok offset) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok offset) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next y (h.extend valid grows) (k.extend grows) ((grows.tip 1).trans tip)

private abbrev atSize (a : Args) (d : Data) :=
  let base := wordAt (BranchBuild.checksumAt (a.n + 1))
  let slots := (done .nthSum a d).set 53 blank
  ((slots.set 54 base).set 62 blank).set 63 blank

private theorem pageSlot (a : Args) (d : Data)
    (valid : Valid s.mem x) (k : Kept (some a.row) ls s x)
    (row : a.i < 65536) (count : a.n < 65536)
    (next : ∀ y, Valid s.mem y → Preserves x y → before .nthPage a d post s y) :
    run .nthPage post s x 18 4 (atSize a d) (tags .nthPage .none) := by
  let ⟨fit, child, _⟩ := checksumBounds row
  have offset : 8 + 16 * (a.n + 1) + 8 * (a.i + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 16 count) 8)
      (Nat.mul_le_mul_left 8 row)) (by decide)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) offset
  have skip := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) offset

  refine RawPure.size (s := s) (c := {id := 1}) valid
    rfl rfl rfl rfl rfl rfl rfl ?_
  intro y vy size
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  have kept := k.extend size
  refine RawIndex.read (kept.active a.row rfl).2 vy fit
    (kept.readable a.row rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z vz read

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add fit (by decide) child)) (pair_ok child) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok child) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) child skip)) (pair_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start skip offset)) (pair_ok offset) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok offset) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next z vz (size.trans read)

theorem pointer (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (kind : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → (y.path 1).tip = 2 →
      before .nthPage a d post s y) :
    after .nthSum a d post s x := by
  let ⟨lt, count⟩ := bounds h kind
  let ⟨fit, children, start⟩ := checksumBounds count
  have sums := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) start

  refine steps 7 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.readCount (mode := .mut) h.ready (h.live tip) kind
      rfl rfl rfl) (word_ok fit) rfl rfl ?_
  intro y valid grows _

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add fit (by decide) children)) (pair_ok children)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok children) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) children sums)) (pair_ok sums) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok sums) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) sums start)) (pair_ok start) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine pageSlot (s := s) a d valid (k.extend grows)
    (Nat.lt_trans lt count) count ?_
  intro z ok more
  have keep := grows.trans more
  exact next z (h.extend ok keep) (k.extend keep) ((keep.tip 1).trans tip)

end RawAddress
