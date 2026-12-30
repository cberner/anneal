-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocStopClient
import AllocFailureProof
import GrowDispatchProof

namespace MVCC.AllocStop

theorem legal {a : Request} (ready : Ready a) :
    AllocFailure.Legal (ClaimGrid.geometry a.format) a.bytes .grow := by
  have le := Nat.le_trans ready.fits.math.fits ready.fits.capacity
  have order : a.order ≤ 20 := by
    apply Nat.le_of_not_gt
    intro high
    exact Nat.not_le_of_lt (by decide : 1048576 < 2 ^ 21)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) high) le)
  have size := ready.fits.math.positive
  have fit := (GrantSize.law.2.2 a.format.size a.bytes size order).1.fits
  have span := (GrowMath.law _ _ _ ready.fits.math).bounds.request
  rw [Nat.mul_comm] at fit
  exact ⟨size, Nat.lt_of_le_of_lt fit span, order⟩

theorem stopped {a : Request} (ready : Ready a) (e : GrowOps.Failure) :
    ∃ log, Stopped a e log := by
  have attempts := RegionCalls.law a.bits (GrantFrames.low a.method) a.order none a.hints
  obtain ⟨log, retry⟩ := attempts.1.mp ready.exhausted
  have seen := attempts.2 log retry
  have storage := LayoutStack.law _ _ _ ready.fits ready.stride
  have allocation := AllocFailure.law _ _ _ (legal ready) a.method (tag e)
  refine ⟨log, seen, seen.checked.excluded, ?_, ?_⟩
  · obtain ⟨t, start⟩ := allocation.available
    obtain ⟨s, value, entered⟩ := storage.available (some e)
    exact ⟨t, s, value, start, entered⟩
  · intro M N P t s value outer child
    have report := storage.records _ _ _ _ _ child
    refine ⟨allocation.records _ _ outer, report, ?_⟩
    intro other changed
    have mismatch := (storage.records _ _ _ _ _ changed).returned.symm.trans report.returned
    exact Option.some.inj (GrowOps.Cell.reply.inj mismatch)

theorem law : Law := by
  refine ⟨fun _ => stopped, ?_⟩
  intro f h x a b pool input
  have grant := GrantImage.bitmap input
  obtain ⟨_, _, sound⟩ := input.writer
  have valid := input.aligned.ready sound
  have fresh := (BitmapPool.law.2 _ _ _ valid input.aligned.contents _ _ _).1 grant
  exact ⟨grant, fresh.2.1, (input.aligned.grant sound grant).2, fun e =>
    AllocFailure.law _ _ (.write a.p a.grow) (PageWord.law.2 _ _ _ _ input.located).1
      a.method e⟩

end MVCC.AllocStop
