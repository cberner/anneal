-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HorizonCode
import Readers

namespace MVCC
namespace Readers

-- A finite enumeration, allowing duplicates. The least key depends
-- only on which registrations have positive counts, so it is insensitive
-- to the enumeration order and to sharing between equal snapshots.
def readerKeys {M} (a : Book M) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let previous := readerKeys a n
    match a n with
    | none => previous
    | some g => g.snap.id :: previous

def keys {M} (r : Readers M) := readerKeys r.active r.next

def Accounted {M} (r : Readers M) :=
  ∀ id, (id ∈ keys r ↔ 0 < count r id) ∧
    (id ∈ keys r ↔ ∃ s, Holds r s ∧ s.id = id)

end Readers

namespace Reclaim

-- The pin for each deferred commit is its durable ancestor. Its own
-- id is a key in pending. Work is a separate set of transactions with
-- possibly unprocessed frees and can contain stale hints.
structure Window where
  durable : Nat
  latest : Nat
  refs : List Nat
  pending : List Nat
  work : List Nat

def window {M} (header : Header M) (r : Readers M) (saved : List (Snapshot M))
    (pending work : List Nat) : Window :=
  ⟨(durable header).user.id, (latest header).user.id,
    r.keys ++ saved.map Snapshot.id, pending, work⟩

def Window.pins (w : Window) :=
  w.refs ++ w.pending.map (fun _ => w.durable)

def Window.secondary (w : Window) :=
  w.pins.filter fun id => w.pending.contains id

structure Ready (w : Window) : Prop where
  ordered : w.durable ≤ w.latest
  registered : w.durable < w.latest → w.latest ∈ w.pending
  bounds : ∀ id, id ∈ w.refs → id ≤ w.latest
  known : ∀ id, id ∈ w.refs → w.durable < id → id ∈ w.pending

-- Equivalent to taking the first key in BTreeMap/BTreeSet order.
-- The default is used only when the iterator yields nothing. It need
-- not be the successor of the last published id, since aborts leave gaps.
def least (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => min x (least y ys)

def first (fallback : Nat) : List Nat → Nat
  | [] => fallback
  | x :: xs => least x xs

def limit (fallback : Nat) : List Nat → Nat
  | [] => fallback
  | x :: xs => least x xs + 1

def sentinel := 18446744073709551615

inductive Phase where
  | durable (writer : Nat)
  | deferred (writer : Nat)
  | after (purge : Nat)

def high (w : Window) : Phase → Nat
  | .durable tx => limit tx w.pins
  | .deferred tx => limit tx w.secondary
  | .after purge =>
    let endId := limit (w.latest + 1) w.pins
    if purge = sentinel then endId else min endId (purge + 1)

-- Decode the arguments arriving at the actual drain sites. The three
-- map_or closures are checked against TransactionId::next by HorizonCode.
-- Assume the standard map, set, iterator, comparison and Option contracts.
-- All executed increments, including the epilogue id, must fit in u64.
open Flow in
def argument (w : Window) : Phase → Option Nat
  | .durable tx =>
    match sectionEvents CommitMir.durableCommit 0 33 [0, 0, 0] [22, 24, 30, 31] with
    | some [.call 22 _ _, .call 24 _ [_, .result 22, _],
        .call 30 _ [.field (.result 25) 0, .field (.input 1) 4, _],
        .call 31 _ [_, .result 30], .stopped 33] => some (limit tx w.pins)
    | _ => none
  | .deferred tx =>
    match sectionEvents CommitMir.volatileCommit 0 5 [] [1, 2, 3] with
    | some [.call 1 _ _, .call 2 _ [.result 1, .field (.input 1) 4, _],
        .call 3 _ [_, .result 2], .stopped 5] => some (limit tx w.secondary)
    | _ => none
  | .after purge =>
    let test := if purge = sentinel then 0 else 1
    let localLimit := limit (w.latest + 1) w.pins
    match sectionEvents CommitMir.epilogue 0 17 [test] [0, 2, 3, 5, 6, 7, 15] with
    | some [.call 0 _ _, .call 2 _ _, .call 3 _ [.result 2, .result 0, _],
        .call 15 _ [_, _, .result 3, _], .stopped 17] => some localLimit
    | some [.call 0 _ _, .call 2 _ _, .call 3 _ [.result 2, .result 0, _],
        .call 5 _ [.input 4], .call 6 _ [.result 5], .call 7 _ [.result 3, .result 6],
        .call 15 _ [_, _, .result 7, _], .stopped 17] =>
      some (min localLimit (purge + 1))
    | _ => none

structure Key where
  id : Nat
  part : Nat

def Key.before (k bound : Key) :=
  k.id < bound.id ∨ k.id = bound.id ∧ k.part < bound.part

def Key.between (k : Key) (a b : Nat) :=
  ¬k.before ⟨a, 0⟩ ∧ k.before ⟨b, 0⟩

-- For either freed table, id is the first commit in which a retired
-- page is absent. Thus a pin at id allows that row, even though the
-- upper *key* bound excludes all pagination ids of the next epoch.
def Allows (ids : List Nat) (fallback e : Nat) :=
  (ids = [] → e < fallback) ∧ ∀ id, id ∈ ids → e ≤ id

def Bounds :=
  (∀ n xs, (xs = [] → first n xs = n) ∧
    (xs ≠ [] → first n xs ∈ xs) ∧ ∀ x, x ∈ xs → first n xs ≤ x) ∧
  (∀ n ids e, e < limit n ids ↔ Allows ids n e) ∧
  (∀ k : Key, ∀ a b, (k.before ⟨b, 0⟩ ↔ k.id < b) ∧
    (k.between a b ↔ a ≤ k.id ∧ k.id < b)) ∧
  ∀ w mode, argument w mode = some (high w mode)

def Laws :=
  (∀ M (r : Readers M), r.Valid → r.Accounted) ∧ Bounds ∧
  ∀ w, Ready w →
    (∀ x, x ∈ w.pins → x ≤ w.latest) ∧
    (w.durable < w.latest → w.durable ∈ w.pins) ∧
    (∀ id, id ∈ w.refs → w.durable < id → id ∈ w.secondary) ∧
    (∀ tx, w.latest < tx → high w (.durable tx) ≤ tx ∧
      high w (.deferred tx) ≤ tx) ∧
    (∀ purge, high w (.after purge) ≤ w.latest + 1 ∧
      (purge ≠ sentinel → high w (.after purge) ≤ purge + 1))

end Reclaim
end MVCC
