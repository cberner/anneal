-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessLines
import CallbackClient

namespace MVCC.ProcessLines.Client

def pool := Callbacks.Client.initial
def rows : Rows := [(9, [3, 5]), (10, [8])]

theorem mixed (law : Law) :
    let out := result pool rows
    out.released = [3, 8] ∧ out.kept = [[5], []] ∧
    replacement [5] = some [5] ∧ replacement [] = none ∧
    ∃ ts, Bound pool rows ts ∧ Seen pool rows ts := by
  obtain ⟨⟨ts, ok⟩, checked, _⟩ := (law pool).2 rows
  exact ⟨rfl, rfl, rfl, rfl, ts, ok, checked ts ok⟩

-- The first row retains a durable page. Swapping in a fresh removal
-- for the empty second row would delete that page from the queue.
theorem wrong {t rest} (run : Bound pool rows (t :: rest)) :
    ¬TypedCalls.Uses MirEvidenceUnpersistedMir.body_replaceData (path []) t.replace := by
  intro swap
  have eq : [0, 0] = [1, 1] := run.2.2.1.2.symm.trans swap.2
  cases eq

end MVCC.ProcessLines.Client
