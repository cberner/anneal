-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveDriver

namespace MVCC.Materialize
open Reclaim Isolation Isolation.Driver QueueIndex PublicMap
open GuardOps (State)

def old (d : Nat) (k : Key) := decide (k.id ≤ d)

-- The persisted prefix and the map in memory are separate inputs.
-- Determine all parts in the remaining suffix by running the writer.
-- Demand the same shape checks as the durable reader on the result.
structure Input (x : State) (vs : Vectors) (rs : List Row) : Prop where
  prior : ∀ p, (locations rs p).filter (old x.window.durable) =
    (expected x .immediate .data p).toList.filter (old x.window.durable)
  detached : Matches x .deferred .data (DurableRows.vectors vs)
  write : DurableRows.store vs = some (DurableRows.recent x.window.durable rs)
  valid : check x.now .data rs = true

def numbered (x : State) (rs : List Row) := x.paginate (PhysicalDriver.part rs)

-- No enqueue, release or change to the physical service occurs at
-- this internal step. In particular, a retained iterator sees the
-- same store. The old journal need not predict a pagination counter.
def Law :=
  ∀ x vs rs, Input x vs rs →
    let z := numbered x rs
    Matches z .immediate .data rs ∧
    Matches z .deferred .data (DurableRows.vectors vs) ∧
    (∀ (a : QueueIndex.Input) sys, a.memory = vs → QueueIndex.load a.data = some rs →
      QueueIndex.load a.system = some sys → Matches x .immediate .system sys →
        Loaded z .immediate a rs sys ∧ DurableRows.Bound z a rs) ∧
    ∀ f s w, x.active w → LiveDriver.Invoke f x s z s (.service .admin)

end MVCC.Materialize
