-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonFrames

namespace MVCC.HorizonFrames.Client
open Reclaim

-- Two guards have id five. The older pending entry pins the durable
-- ancestor but does not have a work hint. The work lookup must not
-- change the reader cutoff.
def held : Window := ⟨3, 10, [10, 5, 5], [5, 10], [8, 4]⟩

theorem two (law : Law) :
    argument held (.durable 11) = some 4 ∧ argument held (.deferred 11) = some 6 ∧
      low held 6 = 4 := by
  obtain ⟨⟨a, ran⟩, durable⟩ := law held (.durable 11)
  obtain ⟨⟨b, got⟩, deferred⟩ := law held (.deferred 11)
  exact ⟨(durable a ran).endPoint, (deferred b got).endPoint, (deferred b got).beginAt⟩

-- With no live reader, map_or must not invoke the successor closure.
theorem noneLeft {s} (call : Bound ⟨3, 3, [], [], []⟩ (.durable 17) s) :
    s.add = none ∧ ceiling ⟨3, 3, [], [], []⟩ (.durable 17) = 17 := by
  have choice := call.2
  cases test : s.add with
  | none => exact ⟨rfl, rfl⟩
  | some t => rw [test] at choice; cases choice

theorem swapped {s} (call : Bound held (.deferred 11) s) : ¬Bound held (.durable 11) s := by
  intro other
  have h := call.1
  have k := other.1
  cases test : s.source <;> rw [test] at h k
  · cases h
  · cases k
  · cases h

end MVCC.HorizonFrames.Client
