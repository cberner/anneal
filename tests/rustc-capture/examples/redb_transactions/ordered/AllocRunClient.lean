-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocRun
import DeviceCallClient

namespace MVCC.AllocRun.Client
open AllocCells DeviceCall

variable {g : Geometry} {n p : Nat} {low grow : Bool} {M : Type}

theorem reply (checked : Checked g n p low grow)
    {i : Invocation M State} (start : Started (request g n p low grow) i) :
    (i.view.read i.input.after).locals 0 = .ok (value g p) ∧
    (i.view.read i.input.after).effects = effects g n p low grow := by
  have out := DeviceCall.Client.outcome checked.helper start
  exact ⟨out.1, out.2.1⟩

theorem noRetry (checked : Checked g n p low false)
    (retry : Checked g n p low true)
    {i : Invocation M State} (start : Started (request g n p low false) i) :
    ¬ Started (request g n p low true) i := by
  intro other
  have wrong := (DeviceCall.Client.path checked.helper start).symm.trans
    (DeviceCall.Client.path retry.helper other)
  cases wrong

end MVCC.AllocRun.Client
