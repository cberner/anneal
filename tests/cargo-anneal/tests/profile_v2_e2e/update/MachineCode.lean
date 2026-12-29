-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineCall

namespace Update.Machine

-- The two programs can differ in their Tree Borrows metadata. Check
-- all wrapper blocks and the projected controller in each program.
theorem fixed : Connected true
    Direct.Calls.insertWord Direct.Calls.deleteWord := by
  constructor
  · intro c before k v
    constructor
    · exact bridge ⟨rfl, ⟨WriteSeq.body_7, rfl, rfl⟩,
        ⟨WriteSeq.body_34, rfl, rfl⟩, ⟨WriteSeq.body_84, rfl, rfl⟩⟩
    · exact bridge ⟨rfl, ⟨WriteMir.body_7, rfl, rfl⟩,
        ⟨WriteMir.body_34, rfl, rfl⟩, ⟨WriteMir.body_84, rfl, rfl⟩⟩
  · intro c before k
    constructor
    · exact bridge ⟨rfl, ⟨WriteSeq.body_11, rfl, rfl⟩,
        ⟨WriteSeq.body_37, rfl, rfl⟩, ⟨WriteSeq.body_86, rfl, rfl⟩⟩
    · exact bridge ⟨rfl, ⟨WriteMir.body_11, rfl, rfl⟩,
        ⟨WriteMir.body_37, rfl, rfl⟩, ⟨WriteMir.body_86, rfl, rfl⟩⟩

theorem variableWidth : Connected false
    Direct.Calls.insertBytes Direct.Calls.deleteBytes := by
  constructor
  · intro c before k v
    constructor
    · exact bridge ⟨rfl, ⟨WriteSeq.body_6, rfl, rfl⟩,
        ⟨WriteSeq.body_31, rfl, rfl⟩, ⟨WriteSeq.body_46, rfl, rfl⟩⟩
    · exact bridge ⟨rfl, ⟨WriteMir.body_6, rfl, rfl⟩,
        ⟨WriteMir.body_31, rfl, rfl⟩, ⟨WriteMir.body_46, rfl, rfl⟩⟩
  · intro c before k
    constructor
    · exact bridge ⟨rfl, ⟨WriteSeq.body_10, rfl, rfl⟩,
        ⟨WriteSeq.body_36, rfl, rfl⟩, ⟨WriteSeq.body_85, rfl, rfl⟩⟩
    · exact bridge ⟨rfl, ⟨WriteMir.body_10, rfl, rfl⟩,
        ⟨WriteMir.body_36, rfl, rfl⟩, ⟨WriteMir.body_85, rfl, rfl⟩⟩

end Update.Machine
