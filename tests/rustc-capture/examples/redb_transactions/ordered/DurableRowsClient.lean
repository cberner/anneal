-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableRows

namespace MVCC.DurableRows.Client
open Reclaim Isolation Isolation.Driver QueueIndex

-- A persisted row is not in the detached map. The next two keys
-- have independent pagination counters.
def data : List Row := [⟨⟨5, 0⟩, [1]⟩, ⟨⟨7, 0⟩, [3, 6]⟩, ⟨⟨9, 0⟩, [8]⟩]

example : store [(7, [3, 6]), (9, [8])] = some (recent 5 data) := rfl

example : store [(7, [3, 6])] ≠ some (recent 5 data) := by
  intro h
  cases h

example : store [(8, [3, 6]), (9, [8])] ≠ some (recent 5 data) := by
  intro h
  cases h

example : store [(7, 400 :: List.range 400)] =
    some [⟨⟨7, 0⟩, List.range 400⟩, ⟨⟨7, 1⟩, [400]⟩] := by
  rw [store, chunks, List.length_cons, List.length_range]
  change (QueueStore.write 400 (400 :: List.range 400) [[], []]).bind _ = _
  rw [QueueStore.write]
  simp only [List.append_nil, List.length_cons, List.length_range]
  rfl

example (law : Law) {M : Type} (x : World M) (a : Input) (rs admin : List Row)
    (read : Loaded x .immediate a rs admin) (ok : Bound x a rs) (p : Nat) :
    locations (vectors a.memory) p = (expected x .deferred .data p).toList :=
  (law.2 M x a rs admin read ok).2 p

end MVCC.DurableRows.Client
