-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CeilRun
import DeviceCallClient

namespace MVCC.CeilRun.Client
open DeviceCall

theorem zero (law : Law) {M} (i : Invocation M State)
    (start : Started (request 0) i) :
    ControllerPath.decisions i.input.blocks = [0] ∧
    (i.view.read i.input.after).zeros = some 1 :=
  ⟨DeviceCall.Client.path (law 0 (by decide)).1 start,
   ((law 0 (by decide)).2 _ i start).2.1⟩

theorem four (law : Law) {M} (i : Invocation M State)
    (start : Started (request 4) i) :
    ControllerPath.decisions i.input.blocks = [1] ∧
    (i.view.read i.input.after).locals 0 = .scalar 2 :=
  ⟨DeviceCall.Client.path (law 4 (by decide)).1 start,
   ((law 4 (by decide)).2 _ i start).1⟩

end MVCC.CeilRun.Client
