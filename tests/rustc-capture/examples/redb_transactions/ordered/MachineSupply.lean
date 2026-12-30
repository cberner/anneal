-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineSnapshot

namespace MVCC.MachineSupply
open PublicMap Isolation
open GuardOps (State)

-- Construct sample returning machines for a legal record history.
-- Counts must fit the tracker. On a latched I/O error no resize
-- is attempted, so the unused reply must be absent. These checks
-- are only for this direction of the theorem.
def Fits (x y : State) : LiveDriver.Record → Prop
  | .acquire _ a => ReadService.Fits x a
  | .release _ g _ (some _) =>
    ReleaseLive.active y g.snap.id + (GuardOps.others x).persistent g.snap.id <
      18446744073709551615
  | .cancel _ r => r.io = true → r.resize = none
  | _ => True

def FitsAll (xs : List LiveDriver.Item) :=
  ∀ v, v ∈ xs → Fits v.before v.after v.call

-- This supplies non-vacuity for the local service models, not an
-- assertion that an arbitrary Rust memory admits those projections.
def Step (f : File) (x : State) (s : ServiceOps.State)
    (y : State) (t : ServiceOps.State) (record : LiveDriver.Record) :=
  ∃ op, ReturningCall.input x op = LiveDriver.input x record ∧
    ReturningCall.Admitted f x s y t op

def Supply (f : File) (x : State) (s : ServiceOps.State)
    (xs : List LiveDriver.Item) (y : State) (t : ServiceOps.State) (c d : RangeLog.Ledger) :=
  ∃ ops, ops.map MachineHistory.Item.op = xs.map LiveDriver.Item.op ∧
    MachineHistory.Run f x s ops y t c d

def Law :=
  (∀ f x s y t record, LiveDriver.Invoke f x s y t record → Fits x y record →
    Step f x s y t record) ∧
  ∀ f x s xs y t c d, LiveDriver.Run f x s xs y t c d → FitsAll xs →
    Supply f x s xs y t c d

end MVCC.MachineSupply
