-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchBuildSpec
import RawCall
import RawPure
import RawScalar
import RawWidth

namespace RawSection
open SharedHeap hiding Valid
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open RawContext RawMir WriterHeap SharedArith
open SharedFrame (Stack)

private abbrev empty := LocalSlot.immediate none

private abbrev widthLocals (pos : Nat) (test ref : LocalSlot) : Slots :=
  [empty, slot (.ptr LeafInput.builder), slot (word pos),
    .dead, .dead, .dead, .dead, empty, .dead, .dead, empty, empty, empty,
    slot .unit, test, ref, .dead, .dead, .dead, empty, empty]

private abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 19 .none

variable {d : Data} {s : StateTb} {w : Option Nat} {n i : Nat} {root t : Nat}
  {x : Heap} {stack : Stack} {post : TerminalOut → Prop}

private theorem reserveOffsets {pos : Nat} (h : Ready d s)
    (kind : d.kind = .branch w n i) (live : Live s x t)
    (count : n < 2 ^ 64) (limit : pos + 4 * n < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post
        (atFrame s stack y 8 13 0
          (widthLocals (pos + offsetBytes n w.isSome) empty .dead) (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 8 7 0
        (widthLocals pos (slot (.bool w.isNone)) empty) (tags t)) := by
  cases w with
  | some _ =>
    refine steps 4 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    exact next x live.valid (.refl _)
  | none =>
    have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
    have offsets := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit
    refine steps 6 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (RawScalar.readCount h live kind rfl rfl rfl) (word_ok count)
      rfl rfl ?_
    intro y valid grows _
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) count offsets))
      (pair_ok offsets) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok offsets) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add base offsets limit)) (pair_ok limit) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok limit) rfl rfl ?_
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    exact next y valid grows

theorem call (h : Ready d s) (kind : d.kind = .branch w n i) :
    RawCall.Call ty_2 s 8 body_8 none
      (word (BranchBuild.dataStart w n)) .none := by
  have stored : RawShape.Stored (.branch w n i) d.page d.bs := kind ▸ h.stored
  let ⟨_, narrow, _⟩ := stored.fields
  have count : n < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have children : n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt narrow (by decide)
  have limit : 8 + 24 * (n + 1) + 4 * n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 24 narrow) 8)
      (Nat.mul_le_mul_left 4 (Nat.le_of_lt narrow))) (by decide)
  have base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have childBytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) base
  have start : BranchBuild.dataStart w n < 2 ^ 64 := by
    cases w
    · exact limit
    · exact base
  refine ⟨by constructor <;> rfl, (fun _ e => nomatch e),
    SharedReturn.Plain.word start, ?_⟩

  intro root x t live stack post next
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawPure.size (s := s) (c := stack) live.valid
    rfl rfl rfl rfl rfl rfl rfl ?_
  intro a va size
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok (n := 24) (by decide)) rfl rfl ?_
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.readCount h (live.extend va size) kind rfl rfl rfl)
    (word_ok count) rfl rfl ?_
  intro b vb read _
  have prior := size.trans read

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add count (by decide) children))
    (pair_ok children) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok children) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) children childBytes))
    (pair_ok childBytes) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok childBytes) rfl rfl ?_
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) childBytes base)) (pair_ok base) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok base) rfl rfl ?_

  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.borrowKeyWidth h (live.extend vb prior) kind rfl rfl rfl)
    rfl rfl rfl ?_
  intro c vc borrow reader
  refine WriterSteps.call (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (RawWidth.isNone h vc kind reader _)
    rfl rfl ?_
  intro u vu test
  have kept := prior.trans (borrow.trans test)
  refine reserveOffsets (s := s) (stack := stack) h kind (live.extend vu kept)
    count limit ?_
  intro v vv reserve

  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next v vv (kept.trans reserve) 13 4 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end RawSection
