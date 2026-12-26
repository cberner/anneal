-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCall
import ReaderBounds
import SharedWord

namespace KeyStart
open Trusted.MirAst Trusted.MirSemantics ReaderCall ReaderContext SharedHeap
open Spec SharedUse SharedReturn SharedFrame SharedArith TbTrace ReadMir

variable {s : StateTb} {d : Data}

private abbrev empty := LocalSlot.immediate none

private abbrev locals (i : Nat) (test copy : LocalSlot) : Slots :=
  [empty, slot (.ptr Count.ptr), slot (word i), test, copy,
    .dead, .dead, .dead, .dead, .dead, empty]

private abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 9 .none

-- Both branches discard the temporary copy of the index before the
-- receiver is reborrowed. The original index remains in local 2.
private theorem dispatch {root t i : Nat} {stack : Stack} {x : Loans}
    {post : TerminalOut → Prop} (small : i < 18446744073709551616)
    (next : Runs (entryProgForBody program root) tbProgramMeta post
      (atFrame s stack x 9 (if i = 0 then 1 else 3) 1
        (locals i empty .dead) (tags t))) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (first s stack x 9 body_9 [.ptr Count.ptr, word i] [tag t, .none]) := by
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (SharedArith.eq (n := 0) small (by decide)))
    rfl rfl rfl ?_
  change Runs (entryProgForBody program root) tbProgramMeta post
    (atFrame s stack x 9 0 4
      (locals i (slot (.bool (decide (i = 0)))) empty) (tags t))
  cases i <;> exact steps 2 rfl next

-- Row zero wraps the section offset in `Some`. Every later row forwards
-- its predecessor's `key_end` result, including the tag on `Some`.
theorem run (h : Ready d s) {i : Nat} (hi : i < d.rows.length)
    (startCall : Call s 7 body_7 none usize
      (word (keyStart d.c d.rows.length)) .none)
    (ends1 : ∀ j, j < d.rows.length → Call s 1 body_1 (some j) opt
      (.optionVal (some (word (Fields.boundary d.page d.c.keyWidth 4
        (keyStart d.c d.rows.length) (j + 1))))) (.some .none)) :
    Call s 9 body_9 (some i) opt
      (.optionVal (some (word (Fields.boundary d.page d.c.keyWidth 4
        (keyStart d.c d.rows.length) i)))) (.some .none) := by
  have start := KeySection.start_bound d.c h.len
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ReaderBounds.fits (h.index hi), ?_, ?_⟩
  · cases i with
    | zero => exact Plain.someWord start
    | succ j => exact (ends1 j (Nat.lt_of_succ_lt hi)).plain
  intro root x t live stack post next
  refine dispatch (h.index hi) ?_
  cases i with
  | zero =>
    refine steps 2 rfl ?_
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
    intro y ok grows fresh
    refine ReaderCall.invoke h (live.extend ok grows) fresh startCall
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro z valid more
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateOption start rfl) (SharedWord.option_ok start)
      rfl rfl ?_
    refine steps 3 rfl ?_
    exact next z valid (grows.trans more) 6 1 _ _ _ rfl rfl rfl rfl rfl rfl
      (fun _ => rfl)
  | succ j =>
    have prev := Nat.lt_of_succ_lt hi
    have small := h.index prev
    refine steps 1 rfl ?_
    refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
    intro y ok grows fresh
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok (h.index hi)) rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (sub (n := 1) (h.index hi) (by decide) (Nat.succ_pos j)))
      (pair_ok small) rfl rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok small) rfl rfl ?_
    refine steps 1 rfl ?_
    refine ReaderCall.invoke h (live.extend ok grows) fresh (ends1 j prev)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro z valid more
    refine steps 4 rfl ?_
    exact next z valid (grows.trans more) 6 1 _ _ _ rfl rfl rfl rfl rfl rfl
      (fun _ => rfl)

end KeyStart
