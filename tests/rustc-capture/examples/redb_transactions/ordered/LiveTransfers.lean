-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveDriverProof

namespace MVCC.LiveTransfers
open Isolation PublicMap LiveDriver
open GuardOps (State)

variable {f : File} {x y : State} {s t : ServiceOps.State}

-- Lift the reader and abort part of a fixture. Acquisition and
-- publication use separate records that inspect the slot and queues.
def supported : Driver.Input Rows → Bool
  | .commit .. | .client (.finish ..) | .client (.read (.begin ..))
  | .client (.read (.failed ..)) => false
  | _ => true

theorem service {e} (op : PublicDriver.Invoke f x s (.client e) y t) (ordinary : Ordinary e) :
    ∃ r, Invoke f x s y t r ∧ input x r = .client e :=
  ⟨.service e, ⟨ordinary, op⟩, rfl⟩

theorem read {a} (call : ReaderEvents.Invoke f x a y)
    (ok : supported (.client (.read a)) = true) :
    ∃ r, Invoke f x s y s r ∧ input x r = .client (.read a) := by
  have op : PublicDriver.Invoke f x s (.client (.read a)) y s := .read call
  cases call with
  | start a =>
    cases a with
    | early why => cases why <;> cases ok
    | build good =>
      rw [GuardOps.attempt] at ok
      split at ok <;> cases ok
  | @drop i g h found live =>
    cases last : (Readers.rest g h).isEmpty with
    | false => exact ⟨.release i g h none, ⟨found, live, rfl, rfl, last⟩, rfl⟩
    | true =>
      let y := ReleaseLive.released x i g h
      obtain ⟨v, uses⟩ := (ReleaseLive.release (ReleaseLive.active y g.snap.id)
        ((GuardOps.others x).persistent g.snap.id)).1
      exact ⟨.release i g h (some v), ⟨found, live, rfl, rfl, last, uses⟩, rfl⟩
  | _ => exact service op trivial

theorem one {i} (op : PublicDriver.Invoke f x s i y t)
    (ok : supported i = true) : ∃ r, Invoke f x s y t r ∧ input x r = i := by
  cases i with
  | commit => cases ok
  | cancel w r =>
    cases op with
    | cancel close =>
      obtain ⟨a, u, legal, rfl, rfl, rfl⟩ := CancelLive.submitted.mp close
      exact ⟨.cancel a r, ⟨u, legal, rfl, rfl⟩, rfl⟩
  | client e =>
    cases e with
    | finish => cases ok
    | read action =>
      cases op with
      | read access => exact read access ok
    | _ => exact service op trivial

theorem records {xs c d} (run : PublicDriver.Run f x s xs y t c d)
    (ok : xs.all supported = true) :
    ∃ vs, Run f x s vs y t c d ∧ vs.map Item.op = xs := by
  induction run with
  | nil => exact ⟨[], .nil, rfl⟩
  | snoc _ step tick ih =>
    rw [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at ok
    obtain ⟨vs, past, same⟩ := ih ok.1
    obtain ⟨r, call, eq⟩ := one step ok.2
    rw [← eq] at tick
    refine ⟨_, past.snoc call tick, ?_⟩
    simp only [List.map_append, List.map_cons, List.map_nil, same, Item.op, eq]

theorem cancelled {vs : List Item} {w r} (mem : Driver.Input.cancel w r ∈ vs.map Item.op) :
    ∃ before source a r after target,
      Item.mk before source (.cancel a r) after target ∈ vs := by
  obtain ⟨⟨x, s, call, y, t⟩, yes, eq⟩ := List.mem_map.mp mem
  cases call with
  | cancel a r => exact ⟨_, _, a, r, _, _, yes⟩
  | _ => cases eq

end MVCC.LiveTransfers
