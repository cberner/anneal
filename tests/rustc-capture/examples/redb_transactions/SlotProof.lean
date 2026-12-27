-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Slots

namespace MVCC

theorem selectors : Slots.Law SlotMir.program := by
  refine ⟨⟨SlotMir.body_0, rfl, rfl, rfl, rfl⟩,
    ⟨SlotMir.body_1, rfl, rfl, rfl, rfl⟩,
    ⟨SlotMir.body_2, rfl, rfl, rfl, rfl⟩,
    ⟨SlotMir.body_3, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

theorem load_latest {Map} (h : Header Map) : load h = some (latest h) := by
  unfold load
  rw [(selectors.2.2.2.2 _).1]
  rfl

end MVCC
