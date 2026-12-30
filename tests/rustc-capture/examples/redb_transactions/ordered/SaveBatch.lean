-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveCounter
import ReleaseImage
import LivePins

namespace MVCC.SaveBatch
open Reclaim ReaderCounts
open LivePins (other saved)

-- n is the number of other active references at this id. k is
-- the number of other persistent ones. Use the same pair at entry
-- to the guard routines and when interpreting their nested calls.
def Register (n k : Nat) (persistent : Bool) :=
  (∃ i : LockImage.Invocation LockImage.Memory, LockImage.Started i .acquire n k) ∧
  (∀ M (i : LockImage.Invocation M), LockImage.Started i .acquire n k →
    ∃ t, LockImage.Bound i .acquire n k t) ∧
  (persistent = true → DeviceCall.Valid (SaveCounter.convert n k))

def Active (n k : Nat) :=
  (∃ i : ReleaseImage.Sample, ReleaseImage.Started i n k) ∧
  ∀ M N E (i : ReleaseImage.Calls M N E), ReleaseImage.Started i n k →
    ∃ t, ReleaseImage.Bound i n k t

def Persistent (n k : Nat) :=
  DeviceCall.Valid (SaveCounter.remove n k) ∧
  (∃ j : EntryImage.Invocation EntryImage.Memory, EntryImage.Started j (some (n + k + 1))) ∧
  ∀ M N (i : DeviceCall.Invocation M SaveCounter.State) (j : EntryImage.Invocation N),
    DeviceCall.Started (SaveCounter.remove n k) i →
    EntryImage.Started j (i.view.read i.input.after).decrement →
    ∃ t u, DeviceCall.Bound (SaveCounter.remove n k) i t ∧ EntryImage.Bound j (n + k) u ∧
      (j.view.read j.input.after).entry = present (i.view.read i.input.after).total

-- A batch removes one reference per freed name. At offset d
-- from the end there are exactly d further decrements to run.
def Batch (step : Nat → Nat → Prop)
    (n k m l count : Nat) (persistent : Bool) :=
  (if persistent then n = m ∧ k = l + count else n = m + count ∧ k = l) ∧
  ∀ d, d < count → step (if persistent then m else m + d) (if persistent then l + d else l)

variable {M : Type}
def active (r : Readers M) (x : Other) (id : Nat) := r.count id + x.active id

structure Effects (r : Readers M) (s : Saves M) (base : Nat) (keys : List Nat) : Prop where
  counts : LivePins.Released r base keys s
  register : ∀ v own, let x := other s base keys
    let y := other (s.add v own) base keys
    total r x v.id < 18446744073709551615 →
      Register (active r x v.id) (x.persistent v.id) own ∧
      total r y v.id = total r x v.id + 1 ∧
      ReadCode.activeLocks (total r y v.id) (y.persistent v.id) =
        some (active r x v.id + if own then 0 else 1)
  drop : ∀ name id, let x := other s base keys
    let y := other (s.drop name) base keys
    let gone := s.live.filter fun p => !(p.persistent || p.name != name)
    total r x id ≤ 18446744073709551615 →
      Batch Active (active r x id) (x.persistent id)
        (active r y id) (y.persistent id) (saved id false gone) false
  settle : ∀ commit id, let x := other s base keys
    let y := other (s.settle commit) base keys
    let gone := s.live.filter fun p => !(s.kept commit p)
    Batch Persistent (active r x id) (x.persistent id)
      (active r y id) (y.persistent id) (saved id true gone) true

-- Staged deletion and restore change eligibility but must retain
-- the physical counts until settlement. In particular a failed
-- late registration contributes no reference to these batches.
structure At (x : GuardOps.State) : Prop where
  pins : Effects x.db.readers x.tracker.saves x.window.durable (GuardOps.physical x).pending
  delete : ∀ name,
    GuardOps.references (x.savepoints (x.tracker.saves.delete name)) = GuardOps.references x
  restore : ∀ w p root j,
    GuardOps.references (x.restore w p root j) = GuardOps.references x
  add : ∀ own,
    pin (GuardOps.others x) x.current.user.id (GuardOps.references x) =
      some (GuardOps.references (x.savepoints (x.tracker.saves.add x.current.user own)))

def Law :=
  (∀ M (r : Readers M) s base keys, Effects r s base keys) ∧
  ∀ x, At x

end MVCC.SaveBatch
