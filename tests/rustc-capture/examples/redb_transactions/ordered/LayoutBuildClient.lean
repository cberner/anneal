-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutBuild
import DeviceCallClient

namespace MVCC.LayoutBuild.Client
open FileGrowth GrowMath LayoutOps DeviceCall

theorem exactly (law : Law) {f} (ok : LayoutMath.Input f ⟨1, 0⟩) :
    ∃ i : Sample State, Started (query f ⟨1, 0⟩ (region f) .exactFit) i ∧
      (i.view.read i.input.after).calls = [.create (full f)] ∧
      (i.view.read i.input.after).get 0 = .built ⟨full f, 1, none⟩ := by
  have got := (law.1 _ _ ok).1
  have size : current f ⟨1, 0⟩ = region f := by
    change (1 * f.capacity + 0) * f.size = _
    rw [Nat.one_mul, Nat.add_zero]
    rfl
  rw [size] at got
  obtain ⟨i, began⟩ := got.available
  have done := DeviceCall.Client.outcome got began
  exact ⟨i, began, done.2.1, done.1⟩

end MVCC.LayoutBuild.Client
