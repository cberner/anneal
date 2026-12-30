-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MarkFrames

namespace MVCC.MarkFrames.Client
open TypedCalls MirEvidenceBuddyMir

-- A two-level merge clears the previously unavailable larger
-- orders. A single-turn trace cannot report that result.
theorem hint (law : Law) (region : Nat) :
    ∃ t, Uses body_mark [1, 1, 1, 0] t ∧ ¬Uses body_mark [1, 0] t ∧
      Marked region 2 t ∧ (2, region) ∈ updates region 2 ∧
      (3, region) ∉ updates region 2 := by
  obtain ⟨⟨t, ok⟩, done⟩ := law.1 region 2
  have seen := done t ok
  refine ⟨t, ok, ?_, seen, (seen.2.2 _ _).mpr ⟨Nat.le_refl _, rfl⟩, ?_⟩
  · intro short
    have bad : [1, 1, 1, 0] = [1, 0] := ok.2.symm.trans short.2
    cases bad
  · intro mem
    exact Nat.not_succ_le_self 2 ((seen.2.2 _ _).mp mem).1

end MVCC.MarkFrames.Client
