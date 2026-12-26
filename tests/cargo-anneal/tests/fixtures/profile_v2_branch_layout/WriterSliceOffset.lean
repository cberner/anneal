-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterSlice
import LeafSlice
import LeafCall
import LeafWidth

namespace WriterSlice
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open WriterHeap LeafInput LeafMir PageInput LeafContext LeafCall SharedArith
open LeafWidth (Field)
open Spec (word)

abbrev pick {α : Type} (c : Field) (key value : α) : α :=
  match c with
  | .key => key
  | .value => value

private abbrev empty := LocalSlot.immediate none

-- In both bodies the next statement copies the page reference from the
-- builder. The offset is in local 16 for keys and local 19 for values.
abbrev offsetSlots (c : Field) (i off : Nat) : Slots :=
  [empty, slot (.ptr builder), slot (word i), .dead, empty, .dead, empty] ++
  pick c (List.replicate 6 .dead) (List.replicate 4 .dead ++ [empty] ++
    List.replicate 4 .dead) ++
  [empty, empty, empty, slot (word off), .dead, .dead, .dead, empty, empty] ++
  pick c [] (List.replicate 6 .dead ++ [empty, empty]) ++
  List.replicate 6 empty ++ List.replicate 5 .dead ++ [empty, empty]

abbrev offsetTags (c : Field) (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate (pick c 33 44) .none

variable {s : StateTb} {x : Heap} {d : Data} {t off n i root : Nat}
  {stack : SharedFrame.Stack} {post : TerminalOut → Prop}

-- After the offset calculation, both accessors index the page, reborrow
-- the returned slice and decode its four bytes as a little-endian u32.
theorem readOffset (c : Field) (h : Backing d s) (live : Live s x t)
    (field : Fields.WordAt d.page off 4 n)
    (next : Resume (api root) tbProgramMeta post s stack x (pick c 4 5)
      (pick c body_4 body_5) (word n) .none) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x (pick c 4 5) (pick c 9 17) 8
        (offsetSlots c i off) (offsetTags c t)) := by
  have data : PageBacking d.page s := ⟨h.page, h.stored.small⟩
  have stop : off + 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt field.bound h.stored.small) (by decide)
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have fits : n < 2 ^ 32 := field.fits
  have small : n < 2 ^ 64 := Nat.lt_trans fits (by decide)
  have page := LeafSlice.pageRef h.toReady h.page rfl
  cases c
  all_goals
    refine LeafSlice.copy h.toReady live page rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl ?_
    intro a va xa
    refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (refDeref data va (xa.keep live.page)
        (Nat.le_of_eq (Nat.zero_add _)) rfl rfl rfl) rfl rfl rfl ?_
    intro y ok ay firstTag
    have xy := xa.trans ay
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok pos) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok pos) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add pos (by decide) stop)) (pair_ok stop) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok stop) rfl rfl ?_
    refine steps 2 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange pos stop rfl rfl) rfl rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSlice.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (sliceIndex data ok firstTag field.bound) rfl ?_
    intro z u vz yz active
    refine ⟨_, _, rfl, ?_⟩
    refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (refDeref data vz active field.bound rfl rfl rfl) rfl rfl rfl ?_
    intro w vw zw fresh
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSteps.call (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl (copyWord data vw fresh field (by decide) _)
      (SharedArray.result_ok 4 n) rfl ?_
    intro q vq wq
    refine steps 1 rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.unwrapWord _ _ 4 n) rfl (SharedArray.array_ok 4 n) rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.intFromLeBytes _ _ .i32 field.fits) rfl
      (SharedArray.int_ok .i32 field.fits) rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (cast_u32 fits rfl)
      (word_ok small) rfl rfl ?_
    refine steps 4 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  · exact next q vq (((xy.trans yz).trans zw).trans wq) 16 0 _ _ _ rfl rfl
      rfl rfl rfl rfl (fun _ => rfl)
  · exact next q vq (((xy.trans yz).trans zw).trans wq) 24 0 _ _ _ rfl rfl
      rfl rfl rfl rfl (fun _ => rfl)

end WriterSlice
