-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderWidth

namespace ValueCheck
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith

open ReaderBounds

abbrev empty := LocalSlot.immediate none
abbrev disc (present : Bool) := slot
  (.scalar ⟨.isize, true, BitVec.ofNat 128 present.toNat⟩)
abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 71 .none
abbrev args (i : Nat) : Slots := [empty, slot (.ptr addr), slot (word i)]
abbrev tailSlots : Slots :=
  List.replicate 9 .dead ++ [empty, .dead, empty, .dead, .dead, empty,
    .dead, empty] ++ List.replicate 6 .dead ++ [empty, empty, empty] ++
    List.replicate 4 .dead ++ [empty, empty] ++ List.replicate 6 .dead ++
    [empty, empty] ++ List.replicate 14 .dead ++
    [empty, empty, .dead, empty, .dead, .dead, .dead, empty]
abbrev options (i : Nat) (present : Bool) : Slots :=
  args i ++ [empty, .dead, .dead, .dead, slot .unit, disc present,
    .dead, empty] ++ tailSlots

variable {s : StateTb} {x : Loans} {d : Data} {t i root : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

noncomputable abbrev api (root : Nat) := entryProgForBody program root

private theorem checked (b : Bool) :
    checkValV2 (.scalar ⟨.isize, true, BitVec.ofNat 128 b.toNat⟩)
      (.int .isize true) = true := by cases b <;> rfl

theorem check (h : Ready d s) (live : Live s x t) (hi : i < d.rows.length)
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 2 3 5
        (options i d.c.valueWidth.isSome) (tags t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 2 body_2 [.ptr addr, word i] [tag t, .none]) := by
  have small := h.index hi
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok small) rfl rfl ?_
  refine steps 2 rfl ?_
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y ok g fresh
  refine invoke h (live.extend ok g) fresh (count h)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z valid more
  refine steps 1 rfl ?_
  have cmp := ge small h.read.small
  rw [decide_eq_false (Nat.not_le_of_gt hi)] at cmp
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl cmp) rfl rfl rfl ?_
  refine steps 4 rfl ?_
  have fits := h.fields.values.fixedWidth
  refine ReaderWidth.mention h fits (.inr rfl) rfl h.stored.value
    rfl rfl rfl rfl rfl rfl rfl rfl ?_
  have keep := g.trans more
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WidthEffects.discriminant valid (keep.keep _ _ live.self)
      h.mem h.stored.length fits (.inr rfl) rfl h.stored.value rfl rfl rfl)
    (checked _) rfl rfl ?_
  intro w good ext _
  exact next w good (keep.trans ext)

end ValueCheck
