-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessFrames
import ProcessLinesClient

namespace MVCC.ProcessFrames.Client
open ProcessLines.Client (pool rows)

def data : List Isolation.Driver.Row :=
  [⟨⟨8, 0⟩, [4]⟩, ⟨⟨9, 0⟩, [3, 5]⟩, ⟨⟨10, 0⟩, [8]⟩, ⟨⟨11, 0⟩, [6]⟩]

theorem middle (law : Law) :
    ∃ a, Bound pool 9 11 rows a ∧
      MirView.fold step (start pool rows) (a.process.events.filter relevant) =
        some (.ready [] [9, 10] ⟨[3, 8], [[5], []], (ProcessLines.result pool rows).state⟩) := by
  obtain ⟨_, ⟨a, ok⟩, seen⟩ := law pool 9 11 data
  exact ⟨a, ok, (seen _ ok).result⟩

theorem shorter {a} (run : Bound pool 9 11 rows a) :
    ¬Bound pool 9 10 (ProcessLines.selected 9 10 data) a := by
  intro other
  have diff : [1, 1, 0] = [1, 0] := run.process.2.symm.trans other.process.2
  cases diff

end MVCC.ProcessFrames.Client
