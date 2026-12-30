-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonDeviceClient
import HorizonFramesClient
import NativeWitness

namespace MVCC.HorizonDevice
open Segments

variable {ks all acc ids : List Nat} {m : Memory}

theorem loop (xs : List Nat) (h : Head xs acc m)
    (picked : PendingScan.first ks all = PendingScan.first ks xs)
    (tried : (visits ks xs).reverse ++ acc = (visits ks all).reverse) :
    Returns (pending ks all) (some 6) m (PendingScan.path ks xs) := by
  induction xs generalizing m acc with
  | nil => exact endOfKeys h picked tried
  | cons i xs ih =>
    rw [visits, List.reverse_cons, List.append_assoc, List.singleton_append] at tried
    rw [show PendingScan.first ks (i :: xs) =
      (if ks.contains i then some i else PendingScan.first ks xs) from by
        unfold PendingScan.first
        rw [List.filter_cons]
        split <;> rfl] at picked
    rw [PendingScan.path]
    cases hit : ks.contains i with
    | true =>
      rw [hit] at tried picked
      refine before (ds := [1]) 4 (probe h) ?_
      intro t test
      rw [hit] at test
      exact choose test (found test picked tried)
    | false =>
      rw [hit] at tried picked
      refine before (ds := 0 :: PendingScan.path ks xs) 4 (probe h) ?_
      intro t test
      rw [hit] at test
      apply choose test
      exact before (xs := []) (ds := PendingScan.path ks xs)
        (next := some 6) (pred := Head xs (i :: acc)) 1
        ⟨rfl, rfl, test.1⟩ fun _ state => ih state picked tried

theorem marking (xs : List Nat) (h : m.data.log = ⟨xs, [], acc⟩)
    (tried : xs.reverse ++ acc = ids.reverse) :
    Returns (mark ids) (some 4) m (turns xs) := by
  induction xs generalizing m acc with
  | nil =>
    obtain ⟨⟨input, values, log⟩, origins⟩ := m
    change log = _ at h
    cases h
    exact last 5 ⟨rfl, rfl, tried, rfl⟩
  | cons i xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at tried
    exact before (ds := turns xs) 5 (advanceMark h) fun _ seen => ih seen tried

theorem law : Law := by
  have links := Links.law.allHorizonMir
  constructor
  · intro xs
    exact DeviceCall.law _ _ _ links.link_oldest 8 ⟨rfl, rfl, rfl⟩
  · intro xs
    exact DeviceCall.law _ _ _ links.link_oldWork 8 ⟨rfl, rfl, rfl⟩
  · intro i
    exact DeviceCall.law _ _ _ links.link_active 4 ⟨rfl, rfl⟩
  · intro xs i
    exact DeviceCall.law _ _ _ links.link_pendingWork 6 ⟨rfl, rfl, rfl⟩
  · intro p i
    cases p with
    | durable n => exact DeviceCall.law _ _ _ links.link_durableNext 2 ⟨rfl, rfl⟩
    | deferred n => exact DeviceCall.law _ _ _ links.link_volatileNext 2 ⟨rfl, rfl⟩
    | after n => exact DeviceCall.law _ _ _ links.link_afterNext 2 ⟨rfl, rfl⟩
  · intro ks xs
    apply valid links.link_oldPending
    exact before (ds := PendingScan.path ks xs) (xs := []) (next := some 6)
      (pred := Head xs []) 6 ⟨rfl, rfl, rfl, rfl, rfl⟩
      fun _ h => loop xs h rfl (List.append_nil _)
  · intro ids
    apply valid links.link_markWork
    exact before (ds := turns ids) (xs := []) (next := some 4)
      (pred := fun m => m.data.log = ⟨ids, [], []⟩) 4 ⟨rfl, rfl, rfl⟩
      fun _ h => marking ids h (List.append_nil _)

namespace Client
open HorizonFrames.Client (held)
open HorizonFrames (referenced)

theorem probes (M) (i : DeviceCall.Invocation M State)
    (start : DeviceCall.Started (pending (PendingScan.table held) (referenced held)) i) :
    let s := i.view.read i.input.after
    s.locals 0 = .option (some 5) ∧ s.log.probes = [5, 3] ∧
      ¬DeviceCall.Started (pending (HorizonFrames.work held) (referenced held)) i := by
  have h := DeviceCall.Client.outcome (law.pending _ _) start
  refine ⟨h.1, h.2, ?_⟩
  intro bad
  have other := DeviceCall.Client.outcome (law.pending _ _) bad
  cases h.1.symm.trans other.1

-- A transaction can occur in both queues. Repeated removals must
-- still pass the actual id and cannot be replaced by one removal.
theorem duplicate (M) (i : DeviceCall.Invocation M State)
    (start : DeviceCall.Started (mark [5, 8, 5]) i) :
    ¬DeviceCall.Started (mark [5, 8]) i := by
  intro other
  have a := DeviceCall.Client.outcome (law.mark _) start
  have b := DeviceCall.Client.outcome (law.mark _) other
  cases a.1.symm.trans b.1

end Client
end MVCC.HorizonDevice
