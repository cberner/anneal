-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastVersions
import LastCheck

namespace Last
open Hit (engine)
open Update.Machine Update.Descent

theorem inspected : Checked := by
  unfold Checked reader task test Hit.readingWith Hit.engine
  rw [← SlotScan.engine]
  redb_kernel_refl

example : ∃ out, Caller.ReturnSlot.CanRead 11 engine reader resume input out :=
  Versioned.Slot.readable (w := task) (m := method) (init := init) (reader := reader)
    rfl .ordinary inspected

end Last
