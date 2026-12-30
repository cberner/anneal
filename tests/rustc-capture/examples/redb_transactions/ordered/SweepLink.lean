-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepDevice
import SweepImage

namespace MVCC.SweepLink
open Reclaim Isolation Driver Driver.Loops SweepImage

-- The table service can fail after a prefix of either extraction.
-- Deferred data callbacks cannot fail. Count only complete page
-- lists and reject a prefix longer than the selected table.
inductive Site where
  | complete
  | data (count : Nat)
  | system (count : Nat)

def Site.Valid (m : Durability) (d u : Batch) : Site → Prop
  | .complete => True
  | .data n => m = .immediate ∧ n ≤ d.chunks.length
  | .system n => n ≤ u.chunks.length

def stop (m : Durability) (d : Batch) : Site → Option Nat
  | .complete => none
  | .data n => some n
  | .system n => some (match m with
    | .immediate => d.chunks.length + n
    | .deferred => n)

def failure : Site → Option Family
  | .complete => none
  | .data _ => some .data
  | .system _ => some .system

variable {M R T C W A : Type}

abbrev Input (R : Type) := DeviceCall.Invocation R SweepDevice.State

def request (x : World M) (d u : Batch) (f : Site) :
    Durability → DeviceCall.Request SweepDevice.State
  | .immediate => SweepDevice.durable (SweepRecords.hi x .immediate) d.ids u.ids (failure f)
  | .deferred => SweepDevice.deferred (HorizonFrames.work x.window).head?
      (SweepRecords.hi x .deferred) d.ids u.ids (failure f).isSome

def output (i : Input R) := i.view.read i.input.after

def groups (i : Calls T C W A) :=
  i.marks.map fun j => (j.view.read j.input.after).log.removed.reverse

def Forwarded (i : Calls T C W A) (d : Batch) (s : SweepDevice.State) : Durability → Prop
  | .immediate => i.process = none
  | .deferred => ∃ p, i.process = some p ∧
    let log := (p.process.view.read p.process.input.after).state
    d.ids = log.processed.reverse ∧
    s.log.data = log.queried.map (fun q => (some q.1, q.2))

def system (x : World M) (m : Durability) (f : Site) :=
  match f with
  | .data _ => none
  | _ => some (SweepRecords.hi x m)

structure Checked (x : World M) (m : Durability) (s : ServiceOps.State)
    (a : Tables) (d u : Batch) (f : Site) (i : Calls T C W A) (r : Input R) : Prop where
  worker : ∃ t, DeviceCall.Bound (request x d u f m) r t
  complete : ∃ out h p, SweepImage.Applied x m s (stop m d f) a i d u out h p
  result : (output r).locals 0 = .returned (failure f).isSome
  data : Forwarded i d (output r) m
  admin : (output r).log.system = system x m f
  ids : (output r).log.marks.reverse = groups i
  fixed : ∀ g, Site.Valid m d u g → DeviceCall.Started (request x d u g m) r →
    failure g = failure f

def Law :=
  ∀ M (x : World M) m (s : ServiceOps.State) (a : Tables),
    a.Loaded x m → Unpersisted.Matches x.window.durable x.disk s.pending →
    ∀ d u, SweepPlan.both x.window x.db.clock m a.data a.system = some (d, u) →
    ∀ f, Site.Valid m d u f →
    (∃ i : SweepImage.Sample, Entered x m s (stop m d f) a i ∧
      ∃ r : DeviceCall.Sample SweepDevice.State, DeviceCall.Started (request x d u f m) r) ∧
    ∀ T C W A R (i : Calls T C W A) (r : Input R),
      Entered x m s (stop m d f) a i → DeviceCall.Started (request x d u f m) r →
        Checked x m s a d u f i r

end MVCC.SweepLink
