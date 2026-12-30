-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableDeviceClient

namespace MVCC.DurableDevice
open DurableTurns Segments

variable {b : Batch} {r : Replies} {s : Memory}

-- On a storage error, the still-live system guard must be dropped.
-- On an epilogue error that guard was already dropped at block 101.
def Locked (b : Batch) (r : Replies) (s : Memory) :=
  Returned b r s ∧ s.data.tags.locals 231 = .scalar 1 ∧ s.env 231 = .lit 1

theorem unlock (h : Locked b r s) :
    Returns (request b r) (some 125) s [1, 0] := by
  obtain ⟨⟨⟨result, empty, saved, direct, freed⟩, moved⟩, flag, origin⟩ := h
  let ss : List MirView.Statement := [.dead 89]
  let t := (afterStatements (request b r) 125 s ss).getD s
  refine Segments.branch (ss := ss) (t := t) (a := .copy ⟨231, []⟩)
    (arms := [(0, 126)]) (other := 151) rfl rfl ?_ ?_ rfl ?_ rfl
  · change TagRun.scalar t.data.tags _ = _
    unfold TagRun.scalar
    have read : TagRun.operand t.data.tags.locals (.copy ⟨231, []⟩) = .scalar 1 := flag
    rw [read]
  · change Flow.possible (s.env 231) 1 = true
    rw [origin]
    rfl
  · refine before (xs := []) (ds := [0]) (next := some 159) (pred := Returned b r)
      4 ?_ (fun _ x => skip x)
    exact ⟨rfl, rfl, ⟨result, empty, saved, direct, freed⟩, moved⟩

theorem published {q d post} (h : Held b s) :
    Returns (request b ⟨q, d, false, post⟩) (some 143) s (clearing b.direct (finish post)) := by
  obtain ⟨⟨empty, saved⟩, ⟨direct, freed⟩, moved, _, _⟩ := h
  refine before (xs := []) (ds := clearing b.direct (finish post)) (next := some 93)
    (pred := Draining b b.direct) 12 ?_ (fun _ x => drain x)
  have start : s.data.freed.reverse ++ b.direct = b.direct := by rw [freed]; rfl
  exact ⟨rfl, rfl, direct, start, ⟨empty, saved⟩, moved⟩

theorem publish (r : Replies) (h : Held b s) :
    Returns (request b r) (some 69) s (0 :: closing b r.io r.post) := by
  obtain ⟨⟨empty, saved⟩, ⟨direct, freed⟩, moved, flag, lit⟩ := h
  obtain ⟨q, d, io, post⟩ := r
  cases io with
  | true =>
    refine pause (xs := [0, 1]) (ds := [1, 0]) (next := some 80)
      9 ⟨rfl, rfl, trivial⟩ ?_
    refine pause (xs := []) (ds := [1, 0]) (next := some 146) 2 ⟨rfl, rfl, trivial⟩ ?_
    refine before (xs := []) (ds := [1, 0]) (next := some 125)
      (pred := Locked b ⟨q, d, true, post⟩) 4 ?_ (fun _ x => unlock x)
    exact ⟨rfl, rfl, ⟨⟨rfl, empty, saved, direct, congrArg List.reverse freed⟩, moved⟩,
      flag, lit⟩
  | false =>
    refine pause (xs := [0, 0]) (ds := clearing b.direct (finish post)) (next := some 79)
      9 ⟨rfl, rfl, trivial⟩ ?_
    refine before (xs := []) (ds := clearing b.direct (finish post)) (next := some 143)
      (pred := Held b) 1 ?_ (fun _ x => published x)
    exact ⟨rfl, rfl, ⟨empty, saved⟩, ⟨direct, freed⟩, moved, flag, lit⟩

end MVCC.DurableDevice
