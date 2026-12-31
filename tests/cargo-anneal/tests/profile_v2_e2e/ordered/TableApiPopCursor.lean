-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopCursorSpec

namespace TableApi.Pop
open Spec Dispatch Point

theorem ready (c p sum n last page leaf) : Ready c p sum n last page leaf := by
  exact ⟨rfl, ⟨_, _, rfl, rfl, rfl⟩, fun _ => ⟨⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩⟩⟩

theorem empty (c last) : Empty c last := by
  cases last <;> exact ⟨rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem taken (c root last page i n hs) (bound : inBounds last i n) :
    Taken c root last page i n hs := by
  cases last with
  | false =>
    exact ⟨rfl, rfl, fun _ => ⟨rfl, .done 30 rfl⟩, fun _ => ⟨rfl, .done 30 rfl⟩⟩
  | true =>
    have positive : 0 < i := bound
    have safe := Nat.not_lt_of_ge positive
    exact ⟨rfl, rfl, fun _ => ⟨rfl, .no 10 rfl safe (.done 4 rfl)⟩,
      fun _ => ⟨rfl, .no 10 rfl safe (.done 4 rfl)⟩⟩

theorem wrapper (name c root last) : outer name c root last := by
  cases last <;> exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem cursorLaw : CursorLaw :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, wrapper, empty, ready, taken⟩

end TableApi.Pop
