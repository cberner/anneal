-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveCounter
import DeviceCallClient

namespace MVCC.SaveCounter.Client
open DeviceCall

-- With one ordinary reader and one persistent reference,
-- conversion keeps the active lock. Deletion removes only the
-- persistent entry. The live count is still positive.
theorem separate (law : Law) {M N} {i : Invocation M State} {j : Invocation N State}
    (first : Started (convert 1 0) i) (second : Started (remove 1 0) j) :
    (i.view.read i.input.after).unlock = false ∧
    (j.view.read j.input.after).pins = none ∧
    (j.view.read j.input.after).total = 1 ∧
    ¬Started (remove 0 1) j := by
  have before := DeviceCall.Client.outcome ((law 1 0).1 (by decide)) first
  have after := DeviceCall.Client.outcome (law 1 0).2 second
  exact ⟨before.2.2.2.2.2.1, after.2.2.2.1, after.2.1, fun bad => by
    have other := DeviceCall.Client.outcome (law 0 1).2 bad
    cases after.2.2.1.symm.trans other.2.2.1⟩

theorem last (law : Law) {M N} {i : Invocation M State} {j : Invocation N State}
    (first : Started (convert 0 1) i) (second : Started (remove 0 1) j) :
    (i.view.read i.input.after).unlock = true ∧
    (j.view.read j.input.after).pins = some 1 ∧
    (j.view.read j.input.after).unlock = false :=
  let before := DeviceCall.Client.outcome ((law 0 1).1 (by decide)) first
  let after := DeviceCall.Client.outcome (law 0 1).2 second
  ⟨before.2.2.2.2.2.1, after.2.2.2.1, after.2.2.2.2⟩

end MVCC.SaveCounter.Client
