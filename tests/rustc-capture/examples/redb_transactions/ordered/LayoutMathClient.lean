-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutMath

namespace MVCC.LayoutMath.Client
open FileGrowth GrowMath

-- An exact multiple is read back with a full last region and
-- no trailing entry. The region header is counted exactly once.
theorem exactRegion (law : Law) (f : Format) (ok : Input f ⟨1, 0⟩) :
    let x : Layout := ⟨1, 0⟩
    quotient f x = 1 ∧ remainder f x = 0 ∧
      x.len f = f.size + row f f.capacity := by
  have got := law.1 _ _ ok
  have tail : portion f ⟨1, 0⟩ = 0 := Nat.zero_mul _
  refine ⟨got.parts.1, got.parts.2.trans tail, got.length.symm.trans ?_⟩
  change f.size + 0 * row f f.capacity + row f f.capacity = _
  rw [Nat.zero_mul, Nat.add_zero]

end MVCC.LayoutMath.Client
