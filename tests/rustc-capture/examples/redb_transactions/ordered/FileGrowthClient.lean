-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FileGrowth

namespace MVCC.FileGrowth.Client

def fmt : Format := ⟨4096, 8, 1⟩

-- Four free pages left for a request of two. Three used pages
-- stay on the fill path. Four used pages force the extra region.
theorem strict :
    route fmt ⟨1, 3⟩ 1 = .fill ∧ after fmt ⟨1, 3⟩ 1 = ⟨2, 0⟩ ∧
    route fmt ⟨1, 4⟩ 1 = .extra ∧ after fmt ⟨1, 4⟩ 1 = ⟨3, 0⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ends :
    after fmt ⟨0, 1⟩ 0 = ⟨0, 3⟩ ∧ after fmt ⟨0, 4⟩ 0 = ⟨1, 0⟩ ∧
    after fmt ⟨0, 7⟩ 2 = ⟨1, 7⟩ ∧ after fmt ⟨1, 0⟩ 3 = ⟨2, 0⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem crosses (law : Law) :
    ∃ p, p.order = 2 ∧ Extension fmt ⟨0, 7⟩ ⟨1, 7⟩ p :=
  (law.2 fmt ⟨0, 7⟩ 2 (by decide) (by unfold Layout.proper; decide)
    (by decide)).aligned ⟨2, rfl⟩

end MVCC.FileGrowth.Client
