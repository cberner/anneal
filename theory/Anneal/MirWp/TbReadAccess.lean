-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadFrames
public import Anneal.MirWp.TbReadTree

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

variable {s u : StateTb} {aid t id off size : Nat} {a : Allocation} {p : PtrVal} {tv : TbTagVal}

theorem read (h : Tag s aid t) (find : findAllocation aid s.mem.allocations = some a)
    (bound : off + size ≤ a.bytes.length) :
    ∃ v, tbAccessMem s (some aid) (some t) off size .read = .ok v ∧ Stable s v := by
  let ⟨_, r, tree, found, _, ok, tag, smaller, _⟩ := h
  rw [find] at found
  cases found
  let ⟨st, step, live, frames⟩ := ReadTree.read ok tag bound
  let v := {s with tbState := st}
  refine ⟨v, ?_, ⟨⟨?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, frames⟩⟩
  · dsimp only [tbAccessMem]
    rw [step]
  · intro i n child old
    exact transfer (u := v) find ok live rfl (Nat.le_refl _) smaller (fun _ t' => t')
      (fun i ne => (miriPerformRangedAccess_preserves_other_alloc _ _ _ i _ _ _ _ _
        (no_beq (Ne.symm ne)) step).2) old
  · intro i out
    exact (miriPerformRangedAccess_preserves_other_alloc _ _ _ i _ _ _ _ _
      (no_beq (Ne.symm (out.ne ok))) step).2
  · exact moveOrigins (u := v) find ok live fun i ne =>
      (miriPerformRangedAccess_preserves_other_alloc _ _ _ i _ _ _ _ _
        (no_beq (Ne.symm ne)) step).2

theorem reborrow {fid : Option Nat} {mode : MiriRetagMode}
    (h : Tag s aid t) (alloc : p.allocId = some aid) (parent : tbExtractPtrTag? tv = some t)
    (find : findAllocation aid s.mem.allocations = some a)
    (bound : p.offsetBytes.toNat + size ≤ a.bytes.length)
    (frame : miriCheckFrameOpt fid s.tbState.frames = .ok ())
    (kind : mode = if fid.isSome then .fnEntry else .default_) (writes : Bool) :
    ∃ v, tbReborrowOnePtr s fid mode writes .shared false p tv { isFreeze := true } size =
        .ok (v, .ptrTag (some s.nextTag)) ∧ Preserve s v ∧ Tag v aid s.nextTag true ∧
      v.tbState.frames = (miriRegisterProtectorOpt s.tbState fid aid s.nextTag).frames := by
  let ⟨_, r, tree, found, live, ok, tag, smaller, _⟩ := h
  rw [find] at found
  cases found
  have fresh : ¬Known tree s.nextTag := fun known => Nat.lt_irrefl _ (smaller _ known)
  let ⟨st, step, valid, frames⟩ := ReadTree.reborrow ok tag fresh bound find live frame mode kind writes
  let v := {s with tbState := st, nextTag := s.nextTag + 1}
  have next := child_bounds smaller t
  refine ⟨v, ?_, ⟨?_, Nat.le_refl _, Nat.le_succ _, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩,
    ⟨a, r, _, find, live, valid, new_known _ _ _, next,
      fun _ => Ne.symm (Nat.ne_of_lt (smaller r ok.1.known))⟩, frames⟩
  · unfold tbReborrowOnePtr
    rw [alloc]
    dsimp only
    rw [parent]
    dsimp only
    rw [step]
    dsimp only
    rw [Nat.beq_refl]
    rfl
  · intro i n child old
    exact transfer (u := v) find ok valid rfl (Nat.le_succ _) next (fun _ t' => t'.old _ _)
      (fun i ne => miriReborrowTagRanged_preserves_other_alloc _ _ _ _ _ i _ _ _ _ _ _ _ _ _ _
        (no_beq (Ne.symm ne)) step) old
  · intro i out
    exact miriReborrowTagRanged_preserves_other_alloc _ _ _ _ _ i _ _ _ _ _ _ _ _ _ _
      (no_beq (Ne.symm (out.ne ok))) step
  · exact moveOrigins (u := v) find ok valid fun i ne =>
      miriReborrowTagRanged_preserves_other_alloc _ _ _ _ _ i _ _ _ _ _ _ _ _ _ _
        (no_beq (Ne.symm ne)) step

end Anneal.MirWp.ReadState
