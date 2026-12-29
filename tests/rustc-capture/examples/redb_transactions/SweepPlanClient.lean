-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepPlan
import CutoffClient
import CallbackClient

namespace MVCC.SweepPlan.Client
open Isolation.Driver

-- The deferred range is [8, 10). Only 8 is in the work set.
-- A gap stops system gets but leaves the reported id intact.
def data : List Row := [⟨⟨8, 0⟩, [3, 5]⟩, ⟨⟨9, 0⟩, [7]⟩]
def system : List Row :=
  [⟨⟨8, 0⟩, [8]⟩, ⟨⟨8, 2⟩, [11]⟩, ⟨⟨9, 0⟩, [13]⟩]

def test := both Cutoff.Client.w 15 .deferred data system

def releaseSome (n : Nat) :=
  test.bind fun p => perform .deferred Callbacks.Client.initial
    (prefixJobs .deferred p.1 p.2 n)

theorem sweep :
    test.map (fun p => p.1.ids ++ p.2.ids) = some [8, 9, 8] ∧
    (releaseSome 0).map Output.released = some [3] ∧
    (releaseSome 1).map Output.released = some [3, 8] ∧
    (releaseSome 2).map Output.kept = some [[5], [7], [], []] :=
  ⟨rfl, rfl, rfl, rfl⟩

end MVCC.SweepPlan.Client
