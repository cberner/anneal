-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotChoice

namespace MVCC.SlotChoice.Client
open MirEvidenceTxReadMir TypedCalls

theorem secondary (law : Law) (primary unflushed : Bool) :
    ∃ t vs f, Uses body_latestSlot [1] t ∧
      TypedPath.Admitted body_latestSlot (invocation ⟨primary, true, unflushed⟩ vs f) ∧
      f 0 = some (.slot (Slots.bit (!primary))) ∧ t.state 0 = .result 1 := by
  obtain ⟨⟨t, ok⟩, seen⟩ := law ⟨primary, true, unflushed⟩
  obtain ⟨vs, f, active⟩ := (seen t ok).supplied
  obtain ⟨_, slot, call, _⟩ := (seen t ok).every vs f active.run
  exact ⟨t, vs, f, ok, active, slot, call⟩

-- Turning off the pending flag while retaining the successful
-- secondary selection would require different machine operands.
theorem swapped (law : Law) (primary unflushed : Bool) {t}
    (old : Uses body_latestSlot [1] t) :
    ¬Selected ⟨primary, false, unflushed⟩ t := by
  intro checked
  obtain ⟨_, _, raw⟩ := checked.supplied
  have later := ((checked.every _ _ raw.run).1.used).2
  obtain ⟨⟨u, ok⟩, supplied⟩ := law ⟨primary, false, unflushed⟩
  have before := (((supplied u ok).every _ _ raw.run).1.used).2
  have different : [1] = [0] := old.2.symm.trans (later.trans (before.symm.trans ok.2))
  cases different

end MVCC.SlotChoice.Client
