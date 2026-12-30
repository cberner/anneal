-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCall

namespace MVCC.DeviceCall.Client

theorem outcome {M D} {q : Request D} (valid : Valid q) {i : Invocation M D}
    (start : Started q i) : q.post (i.view.read i.input.after) := by
  obtain ⟨t, used⟩ := valid.records
  exact (valid.bound _ i start t used).result

theorem path {M D} {q : Request D} (valid : Valid q) {i : Invocation M D}
    (start : Started q i) : ControllerPath.decisions i.input.blocks = q.path := by
  obtain ⟨t, used⟩ := valid.records
  exact (valid.bound _ i start t used).checked.used.2.symm.trans used.2

end MVCC.DeviceCall.Client
