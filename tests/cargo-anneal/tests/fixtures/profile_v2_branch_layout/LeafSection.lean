-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafCall
import LeafWidth
import LeafScalar

namespace LeafSection
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open LeafContext LeafInput LeafMir LeafCall WriterHeap SharedArith
open LeafWidth (Field)
open SharedFrame (Stack)

private abbrev empty := LocalSlot.immediate none

private abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 17 .none

-- Each column has eight temporaries. Only the two overflow tuples
-- remain live outside the column's calculation.
private abbrev locals (field : Field) (pos : Nat) (active : Slots) : Slots :=
  let idle := List.replicate 6 LocalSlot.dead ++ [empty, empty]
  [empty, slot (.ptr builder), slot (word pos)] ++
    match field with
    | .key => active ++ idle
    | .value => idle ++ active

private abbrev switchBlock (field : Field) : Nat :=
  match field with
  | .key => 1
  | .value => 8

private abbrev tested (field : Field) (pos : Nat) (missing : Bool) :=
  locals field pos ([slot .unit, slot (.bool missing), empty] ++
    List.replicate 3 .dead ++ [empty, empty])

private abbrev joined (field : Field) (pos : Nat) :=
  locals field pos ([slot .unit, empty] ++ List.replicate 4 .dead ++
    [empty, empty])

variable {d : Data} {s : StateTb} {root t : Nat} {x : Heap} {stack : Stack}
  {post : TerminalOut → Prop}

-- A fixed column needs no table. Otherwise the builder reserves a u32
-- for every row, including those it has yet to write.
private theorem table (field : Field) {pos : Nat} (h : Ready d s)
    (live : Live s x t) (bound : pos + 4 * d.count < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta post
        (atFrame s stack y 3 (switchBlock field + 6) 0
          (joined field (pos + offsetBytes d.count (field.width d).isSome))
          (tags t))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 3 (switchBlock field) 0
        (tested field pos (field.width d).isNone) (tags t)) := by
  cases eq : field.width d with
  | some _ =>
    rw [eq] at next
    cases field <;> refine steps 4 rfl ?_ <;> exact next x live.valid (.refl _)
  | none =>
    rw [eq] at next
    have count : d.count < 2 ^ 64 := Nat.lt_trans h.stored.narrow (by decide)
    have small := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
    have bytes := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
    cases field <;> (
      refine steps 6 rfl ?_
      refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
        rfl rfl (LeafScalar.readCount h live rfl rfl rfl) (word_ok count)
        rfl rfl ?_
      intro y valid grows _
      refine TbTrace.assign rfl rfl rfl rfl rfl
        (binary rfl rfl (mul (by decide) count bytes))
        (pair_ok bytes) rfl rfl ?_
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
        (word_ok bytes) rfl rfl ?_
      refine steps 2 rfl ?_
      refine TbTrace.assign rfl rfl rfl rfl rfl
        (binary rfl rfl (add small bytes bound)) (pair_ok bound) rfl rfl ?_
      refine steps 1 rfl ?_
      dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
      refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
        (word_ok bound) rfl rfl ?_
      refine steps 3 rfl ?_
      exact next y valid grows
    )

private theorem offsetBound (n : Nat) (fixed : Bool) :
    offsetBytes n fixed ≤ 4 * n := by
  cases fixed
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem run (h : Ready d s) :
    Call s 3 body_3 none (word (keyStart d.c d.count)) .none := by
  -- The 16-bit count leaves room in usize even for two full offset tables.
  have bytes : 4 * d.count ≤ 4 * 65536 :=
    Nat.mul_le_mul_left 4 (Nat.le_of_lt h.stored.narrow)
  have keyLimit : 4 + 4 * d.count < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left bytes 4) (by decide)
  have valueLimit :
      4 + offsetBytes d.count d.c.keyWidth.isSome + 4 * d.count < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.le_trans (offsetBound _ _) bytes) 4) bytes)
      (by decide)
  have start : keyStart d.c d.count < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (offsetBound _ _) _) valueLimit
  refine ⟨by constructor <;> rfl, (fun _ e => nomatch e),
    SharedReturn.Plain.word start, ?_⟩
  intro root x t live stack post next
  refine steps 5 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowKeyWidth h live rfl rfl rfl) rfl rfl rfl ?_
  intro a va borrowKey keyTag
  refine WriterSteps.call (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (LeafWidth.isNone h va .key keyTag _)
    rfl rfl ?_
  intro b vb testKey
  have toKey := borrowKey.trans testKey
  refine table (s := s) (stack := stack) (pos := 4) .key h
    (live.extend vb toKey) keyLimit ?_
  intro c vc reserveKey
  have pastKey := toKey.trans reserveKey
  refine steps 5 rfl ?_
  refine WriterSteps.read (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowValueWidth h (live.extend vc pastKey) rfl rfl rfl)
    rfl rfl rfl ?_
  intro u vu borrowValue valueTag
  refine WriterSteps.call (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (LeafWidth.isNone h vu .value valueTag _)
    rfl rfl ?_
  intro v vv testValue
  have toValue := pastKey.trans (borrowValue.trans testValue)
  refine table (s := s) (stack := stack) .value h
    (live.extend vv toValue) valueLimit ?_
  intro w vw reserveValue
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start) rfl rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact next w vw (toValue.trans reserveValue) 14 4 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end LeafSection
