-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LivePins
import ControllerRun

namespace MVCC.Cutoff
open Reclaim MirEvidenceHorizonMir

-- Enumerate a finite BTreeMap by its strictly increasing keys. Equal
-- transaction ids generate one key, regardless of reference count.
def enter (n : Nat) : List Nat → List Nat
  | [] => [n]
  | i :: is =>
    if n < i then n :: i :: is
    else if n = i then i :: is else i :: enter n is

def keys : List Nat → List Nat
  | [] => []
  | i :: is => enter i (keys is)

-- oldPending holds the same guard and advances the same Keys iterator
-- on every lap. Interpret each returned key, test and back edge from
-- its arguments. A hit tests pending, not the optional work flag.
def probe (hit : Bool) :=
  if hit then MirView.resume body_oldPending none (MirView.entry 6 [1, 1])
  else MirView.turn body_oldPending 6 [1, 0]

open Flow in
def pending (table : List Nat) : List Nat → Option (Option Nat)
  | [] =>
    match MirView.resume body_oldPending none (MirView.entry 6 [0]) with
    | some [.call 6 _ [.input 11], .branch _ 0, .drop (.input 2), .returned _] =>
      some none
    | _ => none
  | i :: rest =>
    match probe (table.contains i) with
    | some [.call 6 _ [.input 11], .branch _ 1, .call 9 _ [.input 2],
        .call 11 _ [.field (.result 9) 8, .field (.result 6) 0],
        .branch (.result 11) 0, .stopped 6] => pending table rest
    | some [.call 6 _ [.input 11], .branch _ 1, .call 9 _ [.input 2],
        .call 11 _ [.field (.result 9) 8, .field (.result 6) 0],
        .branch (.result 11) 1, .drop (.input 2),
        .returned (.op "core::prelude::v1::Some" [.field (.result 6) 0])] =>
      some (some i)
    | _ => none

def successor (fallback : Nat) (id : Option Nat) :=
  (id.map Nat.succ).getD fallback

def query (w : Window) : Phase → Option Nat
  | .durable tx => some (successor tx (keys w.pins).head?)
  | .deferred tx =>
    (pending ((rows w.durable w.pending).map Prod.fst) (keys w.pins)).map (successor tx)
  | .after purge =>
    let endId := successor (w.latest + 1) (keys w.pins).head?
    some (if purge = sentinel then endId else min endId (purge + 1))

def lower (w : Window) (hi : Nat) := (keys w.work).head?.getD hi

variable {M : Type}

-- The tracker iterates valid_savepoints in SavepointId order. It
-- excludes staged deletions before mapping the first result to a
-- transaction id. In particular this need not be the oldest live pin.
def registered (s : Saves M) := (s.live.filter Savepoint.valid).reverse

def purge (s : Saves M) :=
  let first := (registered s).find? fun p => !(s.deleted.contains p.name)
  (first.map fun p => p.snap.id).getD sentinel

def Law :=
  HorizonCode.Tracker ∧ HorizonCode.Work ∧ HorizonCode.Purge ∧
  (∀ (M : Type) (db : Database M) (t : Tracker M),
    let w := t.window db
    let live := LivePins.refs db.readers t.saves w.durable t.pending
    (keys w.pins).Pairwise Nat.lt ∧ (∀ id, id ∈ keys w.pins ↔ live id ≠ none) ∧
      (t.saves.Ordered →
        (registered t.saves).Pairwise (fun p q => p.name < q.name) ∧
        purge t.saves = t.saves.horizon)) ∧
  ∀ w, (∀ phase, query w phase = argument w phase) ∧
    (∀ hi, lower w hi = low w hi) ∧
    ∀ id, (keys w.work).contains id = w.work.contains id

end MVCC.Cutoff
