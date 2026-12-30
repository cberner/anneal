-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceImage
import MirEvalClient

namespace MVCC.DeviceImage.Client
open MirEval.Client MirView.Client

def counters : View Nat Nat := ⟨id, fun _ => True⟩

theorem same : Local exampleBody (counter 0).machine (counter 0) counters :=
  ⟨fun _ _ _ _ _ _ _ _ step => ⟨step, trivial⟩, fun _ _ _ _ _ _ _ _ _ _ read => read⟩

-- Both executions finish and the switch itself changes no counter.
-- Mapping a successful registration to the skip path fails locally.
theorem wrongBranch : ¬Local exampleBody (counter 0).machine (counter 1) counters := by
  intro mapping
  let code : MirView.Block :=
    ⟨[.live 3, .assign ⟨0, []⟩ (.use (.copy arg) false)], .switch (.copy arg) [(0, 1)] 2⟩
  have wrong := mapping.scalar 0 code (.copy arg) 7 7 0 rfl rfl trivial rfl rfl
  cases wrong

-- A device that takes the right path but loses the registration
-- cannot supply the effect of the call.
theorem skipped : ¬Local exampleBody (counter 0).machine
    { counter 0 with execute := fun _ _ n => some n } counters := by
  intro mapping
  let code : MirView.Block := ⟨[], .call ⟨"register", 7⟩ [.copy arg] 0 (some 2)⟩
  have wrong := (mapping.effect 1 code (.edge code.edge) 7 8 rfl rfl trivial rfl).1
  cases wrong

end MVCC.DeviceImage.Client
