-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueIndex
import DeferredQueue
import Unpersisted

namespace MVCC.QueueStore
open Reclaim Isolation

-- One element of additions per successful insert_reserve. It includes
-- all pages appended since the previous drain, including those retired
-- by opening or growing the table. Drain the last min(len, cap) in
-- vector order. Reject an extra reservation or a nonempty residual.
abbrev Chunks := List (List Nat)

def write (cap : Nat) (ps : List Nat) : Chunks → Option Chunks
  | [] => if ps.isEmpty then some [] else none
  | extra :: rest =>
    if ps.isEmpty then none
    else
      let current := ps ++ extra
      let start := current.length - min current.length cap
      (write cap (current.take start) rest).map fun out => current.drop start :: out

structure Feed where
  initial : List Nat
  additions : Chunks

def Feed.input (r : Feed) := r.initial ++ r.additions.flatten

def Feed.store (r : Feed) := write 200 r.initial r.additions

-- Keep the empty rows left by diversion. They affect the next point
-- lookup even though they do not set stored_system_freed_pages.
def retained (mem : Unpersisted.State) (rows : Chunks) :=
  rows.map (List.filter fun p => !mem.pages p)

def defer (r : Feed) (mem : Unpersisted.State) :=
  let waiting := r.initial.filter fun p => !mem.pages p
  (write 200 waiting r.additions).map fun rows =>
    (DeferredQueue.mk r.initial r.additions.flatten rows.flatten, retained mem rows)

structure Retry where
  feed : Feed
  removed : Nat

def inputs (last : Feed) : List Retry → List Nat
  | [] => last.input
  | r :: rs => r.feed.input ++ inputs last rs

def retries : List Retry → Option (List RepairCode.Retry)
  | [] => some []
  | r :: rs =>
    r.feed.store.bind fun pages =>
      (retries rs).map fun later => ⟨pages.flatten, r.removed⟩ :: later

-- Keep both the system-tree input and the queue left after the last
-- allocator snapshot. A damaged allocator skips the entire snapshot.
structure Durable where
  requested : Bool
  failures : List Retry
  last : Feed
  direct : List Nat

def Durable.queued (r : Durable) (damaged : Bool) :=
  if r.requested && !damaged then inputs r.last r.failures ++ r.direct
  else r.direct

def Durable.run (r : Durable) (damaged : Bool) : Option Queues :=
  if r.requested then
    if damaged then some ⟨.damaged, r.direct⟩
    else
      (retries r.failures).bind fun rs =>
        r.last.store.map fun last => ⟨.snapshot last.flatten rs, r.direct⟩
  else some ⟨.disabled, r.direct⟩

def Law :=
  QueueCode.Law ∧ RepairCode.Law ∧
  (∀ cap ps extra rows, write cap ps extra = some rows →
    rows.flatten.Perm (ps ++ extra.flatten) ∧ (ps = [] → extra = [])) ∧
  (∀ feed mem q rows, defer feed mem = some (q, rows) →
    q.initial = feed.initial ∧ q.added = feed.additions.flatten ∧
    q.callbacks.Perm (q.waiting mem.pages ++ q.added) ∧
    (q.waiting mem.pages = [] → q.added = []) ∧
    rows.flatten = q.saved mem.pages ∧
    q.execute mem.pages = some (q.direct mem.pages)) ∧
  ∀ r damaged q, Durable.run r damaged = some q →
    q.pages.Perm (r.queued damaged) ∧
    q.repair.path = (ReturnCode.policy r.requested damaged).ds ∧
    (match q.repair with | .disabled => false | _ => true) = r.requested ∧
    ∀ id, q.routed id

end MVCC.QueueStore
