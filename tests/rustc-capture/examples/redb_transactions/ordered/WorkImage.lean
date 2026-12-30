-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonDevice
import NativeSweep

namespace MVCC.WorkImage
open Reclaim Isolation Driver.Loops

-- Durable processing submits one joined vector. The non-durable
-- worker calls the tracker separately for each id. Neither marks
-- anything if either fallible scan stopped short.
def batches (m : Durability) (ids : List Nat) : Option Nat → List (List Nat)
  | some _ => []
  | none => match m with
    | .immediate => [ids]
    | .deferred => ids.map fun i => [i]

abbrev Call (M : Type) := DeviceCall.Invocation M HorizonDevice.State
abbrev Sample := Call (ReplayDevice.Tracked HorizonDevice.State)

variable {M : Type}

def Entered : List (List Nat) → List (Call M) → Prop
  | [], [] => True
  | xs :: more, i :: rest =>
    DeviceCall.Started (HorizonDevice.mark xs) i ∧ Entered more rest
  | _, _ => False

def Checked : List (List Nat) → List (Call M) → List TypedCalls.Call → Prop
  | [], [], [] => True
  | xs :: more, i :: rest, t :: ts =>
    DeviceCall.Bound (HorizonDevice.mark xs) i t ∧ Checked more rest ts
  | _, _, _ => False

def removed (is : List (Call M)) :=
  is.flatMap fun i => (i.view.read i.input.after).log.removed.reverse

-- Model BTreeSet::remove at every iteration, including duplicates.
def remaining (xs : List Nat) : List Nat → List Nat
  | [] => xs
  | i :: ids => remaining (xs.filter fun k => !(k == i)) ids

def keep (id : Nat) (more : Bool) (left : List Nat) : Durability → List Nat
  | .immediate => left
  | .deferred => if more then id :: left else left

structure Applied (m : Durability) (d s : Batch) (stop : Option Nat)
    (is : List (Call M)) : Prop where
  checked : ∃ ts, Checked (batches m (d.ids ++ s.ids) stop) is ts
  ids : removed is = NativeSweep.marked d s stop
  work : ∀ A (t : Tracker A) id more,
    (t.publish id m more (NativeSweep.marked d s stop)).work =
      keep id more (remaining t.work (removed is)) m
  interrupted : stop ≠ none → is = []

def Law :=
  ∀ m (d s : Batch) stop, let inputs := batches m (d.ids ++ s.ids) stop
    (∃ is : List Sample, Entered inputs is) ∧
    ∀ M (is : List (Call M)), Entered inputs is → Applied m d s stop is

end MVCC.WorkImage
