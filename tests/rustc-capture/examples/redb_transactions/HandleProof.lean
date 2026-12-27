-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableHandles

namespace MVCC.Handles

theorem opened : Open := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closed : Close := ⟨rfl, rfl, rfl, rfl⟩

theorem table : Table := ⟨rfl, rfl, rfl⟩

theorem point : Point := ⟨rfl, rfl, rfl, rfl⟩

theorem range : Range := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem core : Core :=
  ⟨opened, closed, table, point, range, ⟨rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem rawTables : Raw :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem multi : Multi := ⟨rfl, rfl, rfl⟩

theorem clones : Clones := ⟨rfl, rfl⟩

theorem values : Values := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem pairs : Pairs := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem directions : Directions :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem code : Law := ⟨core, rawTables, multi, clones, values, pairs, directions⟩

end MVCC.Handles
