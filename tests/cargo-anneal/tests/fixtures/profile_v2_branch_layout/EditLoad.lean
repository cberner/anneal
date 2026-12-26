-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCell

namespace EditAdjust
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)
open EditCell

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {n m u : Nat}

abbrev sliceTag (c : Site) (u : Nat) :=
  (tags c (tag 2) .none).set (dst c - 16) (tag u)

noncomputable abbrev decoded (c : Site) (a : Args) (d : Data) (n : Nat) :=
  firstSlots c a ++
    [slot (EditSigned.u32 n), blank, .dead, .dead,
      slot (WriterSlice.subslice (off c a) 4), .dead] ++
    (dead 5 ++ [blank] ++ (dead 7 ++ [blank] ++ (dead 9 ++ [blank] ++
      (dead 5 ++ tail c d (page d) blank))))

-- The MIR converts the old end from u32 to isize, adds the signed delta,
-- then checks the conversion back to u32. Both Result values must be Ok.
theorem adjust (c : Site) (a : Args) (hx : n < 4294967296)
    (hd : -(2 ^ 63) ≤ a.delta ∧ a.delta < 2 ^ 63)
    (hy : m < 4294967296) (sum : Int.ofNat n + a.delta = Int.ofNat m)
    (next : run c post s x (pc c + 11) 7 (adjusted c a d m)
      (tags c (tag 2) .none)) :
    run c post s x (pc c + 6) 0 (decoded c a d n) (sliceTag c u) := by
  cases c
  all_goals
    refine steps 8 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (EditSigned.u32_ok hx)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (EditSigned.tryIsize _ _ hx rfl rfl) rfl
      (EditSigned.result_ok (EditSigned.signed_ok _))
      (LeafSlice.putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (EditSigned.resultUnwrap _ _ (EditSigned.signed_ok _) rfl) rfl
      (EditSigned.signed_ok _) (LeafSlice.putLive rfl rfl) ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (EditSigned.signed_ok _)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (EditSigned.addRvalue rfl rfl (EditSigned.add hx hd hy sum))
      (EditSigned.pair_ok _) (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (EditSigned.signed_ok _)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (EditSigned.tryU32 _ _ hy rfl rfl) rfl
      (EditSigned.result_ok (EditSigned.u32_ok hy))
      (LeafSlice.putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (EditSigned.resultUnwrap _ _ (EditSigned.u32_ok hy) rfl) rfl
      (EditSigned.u32_ok hy) (LeafSlice.putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (EditSigned.u32_ok hy)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 5 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    exact next

end EditAdjust

namespace EditLoad
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)
open EditCell EditAdjust

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {n : Nat}

noncomputable abbrev before (c : Site) (a : Args) (d : Data) :=
  firstSlots c a ++ List.replicate 6 blank ++ (dead 5 ++ [blank] ++
      (dead 7 ++ [blank] ++ (dead 9 ++ [blank] ++
        (dead 5 ++ tail c d blank blank))))

private noncomputable abbrev indexed (c : Site) (a : Args) (d : Data) :=
  firstSlots c a ++ [blank, blank, blank, blank,
    slot (WriterSlice.subslice (off c a) 4), blank, blank] ++
    (dead 4 ++ [blank] ++ (dead 7 ++ [blank] ++ (dead 9 ++ [blank] ++
      (dead 5 ++ tail c d (page d) blank))))

private theorem decode {z : Heap} {u : Nat} (c : Site) (a : Args)
    (backing : WriterSlice.PageBacking d.page s)
    (field : Fields.WordAt d.page (off c a) 4 n)
    (vz : Valid s.mem z) (part : (z.path 1).active u)
    (next : ∀ y, Valid s.mem y → Preserves z y →
      run c post s y (pc c + 6) 0 (decoded c a d n) (sliceTag c u)) :
    run c post s z (pc c + 3) 0 (indexed c a d) (sliceTag c u) := by
  unfold run at next ⊢
  cases c
  all_goals
    refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterSlice.refDeref backing vz part field.bound rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro b vb zb bytes
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSteps.call (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
      (WriterSlice.copyWord backing vb bytes field (by decide) _)
      (SharedArray.result_ok 4 n) rfl ?_
    intro q vq bq

    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.unwrapWord _ _ 4 n) rfl (SharedArray.array_ok 4 n) rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (SharedArray.intFromLeBytes _ _ .i32 field.fits) rfl
      (SharedArray.int_ok .i32 field.fits) rfl ?_
    exact next q vq (zb.trans bq)

-- Keep the stored page tag for the writes. The earlier shared borrow of
-- the four-byte slice is discarded in the next block.
theorem readWord (c : Site) (a : Args) (h : Backing d s) (live : Live s x 3)
    (field : Fields.WordAt d.page (off c a) 4 n)
    (next : ∀ y u, Valid s.mem y → Preserves x y →
      run c post s y (pc c + 6) 0 (decoded c a d n) (sliceTag c u)) :
    run c post s x (pc c) 8 (before c a d) (tags c .none .none) := by
  have limit : off c a + 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt field.bound h.stored.small) (by decide)
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have page := EditSlice.pageRef h.toReady h.page rfl
  have backing : WriterSlice.PageBacking d.page s := ⟨h.page, h.stored.small⟩
  have read {z u} := @decode d s post n z u c a backing field
  unfold run at next ⊢
  cases c
  all_goals
    refine EditSlice.copy (mode := .mut) h.toReady live page rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro v va xa
    refine WriterSteps.read (x := v) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (EditSlice.borrow (live.extend va xa) page rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y vy ay whole

    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok pos) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok pos) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add pos (by decide) limit)) (pair_ok limit) rfl rfl ?_
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok limit) rfl rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange pos limit (moved rfl rfl rfl rfl)
        (moved rfl rfl rfl rfl)) rfl (LeafSlice.putLive rfl rfl) rfl ?_
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
    refine WriterSlice.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (WriterSlice.sliceIndex backing vy whole field.bound) rfl ?_
    intro z u vz yz part
    refine ⟨_, _, LeafSlice.putLive rfl rfl, ?_⟩
    refine read vz part ?_
    intro q vq zq
    exact next q u vq (((xa.trans ay).trans yz).trans zq)

end EditLoad
