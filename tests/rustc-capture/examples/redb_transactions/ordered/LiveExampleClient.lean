-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveExample

namespace MVCC.LiveExample.Client
open Isolation PublicMap LiveDriver
open GuardOps (State)

-- Read the destructor call in the recorded continuation itself.
theorem finalDrop (law : Law) :
    ∃ f x s xs y t c h g stack z,
      Retained f x s c h y t xs ∧ h.kind = .value ∧
      Checked f ⟨y, t, .release 0 g h (some stack), z, t⟩ ∧
      GuardOps.references y 0 = some 1 ∧ GuardOps.references z 0 = none := by
  obtain ⟨f, x, s, _, _, _, _, _, _, _, _, rest⟩ := law
  obtain ⟨xs, y, t, c, h, keep, _, _, value, one, g, calls, z, _, _, seen, _, gone⟩ := rest
  exact ⟨f, x, s, xs, y, t, c, h, g, calls, z, keep, value, seen, one, gone⟩

end MVCC.LiveExample.Client
