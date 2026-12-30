-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimDevice
import RecycleRun

namespace MVCC.ClaimImage
open Unpersisted DeviceCall

-- One invocation of the iterator filter, including the nested
-- release and claim. Outer code supplies the physical nesting and
-- the projection of individual collection operations.
abbrev Input (M : Type) := Invocation M ClaimDevice.State

structure Calls (M : Type) where
  claim : Input M
  attempt : Input M
  callback : Input M
  keep : Input M

abbrev Sample := Calls (ReplayDevice.Tracked ClaimDevice.State)

variable {M : Type}

def take (s : State) (p : Nat) :=
  ClaimDevice.claim p (s.pages p) (s.allocation p) (tracking s p).2

def value (i : Input M) := (i.view.read i.input.after).tags.locals 0

structure Started (s : State) (p : Nat) (i : Calls M) : Prop where
  claim : DeviceCall.Started (take s p) i.claim
  attempt : DeviceCall.Started (ClaimDevice.attempt p (s.pages p)) i.attempt
  callback : DeviceCall.Started (ClaimDevice.callback p (s.pages p)) i.callback
  keep : DeviceCall.Started (ClaimDevice.keep p (s.pages p)) i.keep

-- Connect the ignored page tracker, region and cache effects to
-- one free_helper invocation. The allocator supplies the bitmap
-- and its nested merge and region records.
def Recycled (p : Nat) (t : ClaimFrames.Visit) :=
  ∀ x a, MarkFrames.Bound x false p a →
    t.nested.release = some a.pool.helper ∧ MarkFrames.Seen x false p a ∧
    ∀ grid q, MergeFrames.execute x.bitmap (Pages.page p) a.localFree.steps = some (grid, q) →
      ∀ g, RecycleRun.Fits g p →
        let req := RecycleRun.request g p q.order
        RecycleRun.Checked g p q.order ∧
        ∀ W (i : Invocation W AllocCells.State), DeviceCall.Started req i →
          Bound req i a.pool.helper

structure Applied (s : State) (p : Nat) (i : Calls M) (t : ClaimFrames.Visit) : Prop where
  claim : Bound (take s p) i.claim t.nested.take
  attempt : Bound (ClaimDevice.attempt p (s.pages p)) i.attempt t.nested.attempt
  callback : Bound (ClaimDevice.callback p (s.pages p)) i.callback t.callback
  keep : Bound (ClaimDevice.keep p (s.pages p)) i.keep t.keep
  same : value i.claim = value i.attempt ∧ value i.attempt = value i.callback ∧
    value i.keep = ClaimDevice.bit (!(s.pages p))
  input : ClaimFrames.Filter s p t
  result : ClaimFrames.Applied s p t
  miss : s.pages p = false → t.nested.release = none
  hit : s.pages p = true → Recycled p t
  journal : ∀ base d, Matches base d s →
    (value i.claim = .scalar 1 ↔ ∃ a, d.journal p = some a ∧ base < a.born) ∧
    (value i.claim = .scalar 1 → Matches base (Reclaim.release d p) (ClaimFrames.after s p))

def Law :=
  (∀ s p, ∃ i : Sample, Started s p i) ∧
  ∀ s p M (i : Calls M), Started s p i →
    (∃ t, Applied s p i t) ∧
    ∀ other q, Started other q i → q = p ∧ other.pages q = s.pages p

end MVCC.ClaimImage
