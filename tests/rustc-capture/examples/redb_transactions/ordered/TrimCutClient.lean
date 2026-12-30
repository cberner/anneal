-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimCut
import TrimWithdrawClient

namespace MVCC.TrimCut.Client
open MergePlan.Client TrimWithdraw.Client FileSpace

def region : TrimPolicy.Layout := ⟨0, 4, 4, 2⟩

example : strict region (TrimPolicy.smaller region 1) := .inr ⟨rfl, Nat.lt_succ_self _⟩

theorem exact (law : Law) (d s xs) (ok : Ready d s region)
    (bits : s.alloc.bitmap = both)
    (out : BitmapPool.Contents (halve third) xs) :
    let y := s.resized (halve third) xs
    Ready d y ⟨0, 3, 4, 2⟩ ∧ unused y.alloc.free 0 2 ∧ ¬unused y.alloc.free 0 3 := by
  have k : reduction false s region = 1 := by
    unfold reduction TrimPolicy.trailing
    rw [bits]
    rfl
  have go := (law d s region ok).2 false (halve third) xs
  dsimp only at go
  rw [k] at go
  have step := go (Nat.succ_ne_zero _) ⟨bits.symm ▸ last, out⟩
  have left : unused s.alloc.free 0 2 :=
    ⟨pair, (ok.bits _).mp (by rw [bits]; rfl), rfl, Nat.le_refl _, Nat.lt_succ_of_le
      (Nat.le_succ _)⟩
  refine ⟨step.ready, (step.retains 0 2).mpr ⟨left, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩, ?_⟩
  intro free
  rcases ((step.retains _ _).mp free).2 with less | ⟨_, lt⟩
  · exact Nat.lt_irrefl 0 less
  · exact Nat.lt_irrefl 3 lt

end MVCC.TrimCut.Client
