-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveGuard
import DeviceCallClient

namespace MVCC.SaveGuard.Client
open DeviceCall

-- The two destructors must agree about whether the guard still
-- holds the memory. In particular a transferred handle cannot be
-- paired with a new drop record that requests another decrement.
theorem compatible (law : Law) {name b c M N}
    {i : Invocation M State} {j : Invocation N State}
    (first : Started (handle name b) i) (second : Started (guard c) j)
    (same : field (i.view.read i.input.after) = .guard (Slots.bit c)) :
    c = b ∧ (j.view.read j.input.after).events = if b then [.decrement] else [] := by
  have a := DeviceCall.Client.outcome (((law.2 name).2 b).2.1) first
  have z := DeviceCall.Client.outcome (((law.2 name).2 c).2.2) second
  have eq : c = b := by
    have value := same.symm.trans a.1
    cases b <;> cases c <;> cases value <;> rfl
  subst c
  exact ⟨rfl, z⟩

theorem sameName (law : Law) {name M} {i : Invocation M State}
    (first : Started (handle name true) i) {other}
    (wrong : Started (handle other true) i) : name = other := by
  have a := DeviceCall.Client.outcome (((law.2 name).2 true).2.1) first
  have b := DeviceCall.Client.outcome (((law.2 other).2 true).2.1) wrong
  have eq := a.2.symm.trans b.2
  cases eq
  rfl

end MVCC.SaveGuard.Client
