-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedSteps

namespace MVCC.TypedSteps.Client
open MirView TypedCalls

-- An execution ending partway through a chunk still gives an
-- accepted return. It cannot be submitted at another branch vector.
theorem bound (law : Law) {b ds n} {t : Call}
    (ran : blocks b n (entry 0 ds) = t.exit) :
    Accepted b t ∧ ∀ other, Uses b other t → ds = other := by
  have steps := (law b).1 (entry 0 ds) n
  rw [ran] at steps
  have ok := (((law b).2 ds).1 t).mp steps
  exact ⟨ok.1, fun _ second => ok.2.symm.trans second.2⟩

end MVCC.TypedSteps.Client
