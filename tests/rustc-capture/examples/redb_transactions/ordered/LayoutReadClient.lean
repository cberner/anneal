-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutRead
import DeviceCallClient

namespace MVCC.LayoutRead.Client
open FileGrowth LayoutOps DeviceCall LayoutMath

-- In a two-region file with one trailing page the final addition
-- uses a one-page layout. The stride still spans a full region.
theorem singleTail (law : Law) {f} (ok : Input f ⟨1, 1⟩) :
    ∃ i : Sample State, Started (length f ⟨1, 1⟩) i ∧
      (i.view.read i.input.after).calls = [.length (part f 1),
        .select f ⟨1, 1⟩ 1, .base f ⟨1, 1⟩ 1, .count f ⟨1, 1⟩] := by
  have valid := (law _ _ ok).size
  obtain ⟨i, began⟩ := valid.available
  exact ⟨i, began, (DeviceCall.Client.outcome valid began).2.1⟩

end MVCC.LayoutRead.Client
