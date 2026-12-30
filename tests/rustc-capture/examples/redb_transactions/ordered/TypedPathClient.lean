-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedPath
import ControllerPathClient

namespace MVCC.TypedPath.Client
open MirView TypedCalls
open ControllerPath.Client (machine holds accepted model run)

def actual : Input ControllerPath.Client.Memory :=
  ⟨machine, holds, ⟨0, 0, 0, 0⟩, accepted, ⟨0, 17, 1, 1⟩⟩

theorem bound (law : Law) :
    ∃ t, Uses MirView.Client.exampleBody [0] t ∧
      ControllerPath.erase t.log = ControllerPath.trace accepted ∧
      Applies actual.op actual.before t.log actual.after := by
  have raw : Admitted MirView.Client.exampleBody actual :=
    ⟨model, ⟨rfl, .inl rfl⟩, run⟩
  obtain ⟨t, ok⟩ := (law _ _ _ MirView.client _ actual raw).1
  exact ⟨t, ok.used, ok.raw.effects, ok.raw.applied⟩

end MVCC.TypedPath.Client
