-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedSteps
import Cutoff

namespace MVCC.PendingScan
open Reclaim Flow ReclaimCode TypedCalls MirEvidenceHorizonMir

-- oldPending walks the positive-count keys in ascending order. The
-- tested table is the pending map, even for an id with no remaining
-- work. The first match stops the iterator without an exhaustion call.
def path (ks : List Nat) : List Nat → List Nat
  | [] => [0]
  | i :: xs => if ks.contains i then [1, 1] else 1 :: 0 :: path ks xs

def beginScan := HorizonCode.live ++ [iterator 4 (.result 3)]
def read := next 6 (.result 4)
def check := [read, arm 6 1, deref 9 (.result 1), HorizonCode.test]
def again := check ++ [.branch (.result 11) 0]
def found := check ++ [.branch (.result 11) 1, .drop (.result 1), .returned (just (payload 6))]

def turns (ks : List Nat) : List Nat → List Event
  | [] => [read, arm 6 0, .drop (.result 1), .returned nothing]
  | i :: xs => if ks.contains i then found else again ++ turns ks xs

inductive Scan where
  | pending (ids : List Nat)
  | candidate (i : Nat) (ids : List Nat)
  | checked (i : Nat) (ids : List Nat) (member : Bool)
  | done (id : Option Nat)

def relevant : Event → Bool
  | .call 6 .. | .call 11 .. | .branch (.result 11) _ => true
  | _ => false

def reply (ks : List Nat) : MirView.Service Scan
  | .pending [], .call 6 _ [.result 4] => some (.done none)
  | .pending (i :: xs), .call 6 _ [.result 4] => some (.candidate i xs)
  | .candidate i xs, .call 11 _ [.field (.result 9) 8, .field (.result 6) 0] =>
    some (.checked i xs (ks.contains i))
  | .checked i _ true, .branch (.result 11) 1 => some (.done (some i))
  | .checked _ xs false, .branch (.result 11) 0 => some (.pending xs)
  | _, _ => none

def first (ks xs : List Nat) := (xs.filter ks.contains).head?

def Bound (ks xs : List Nat) (t : Call) := Uses body_oldPending (path ks xs) t

structure Seen (ks xs : List Nat) (t : Call) : Prop where
  trace : t.events = beginScan ++ turns ks xs
  computed : MirView.fold (reply ks) (.pending xs) (t.events.filter relevant) =
    some (.done (first ks xs))
  effect : Effect t relevant (reply ks) (.pending xs) (fun s => s = .done (first ks xs))
  result : Cutoff.pending ks xs = some (first ks xs)

def table (w : Window) := (rows w.durable w.pending).map Prod.fst

def Law :=
  (∀ ks xs, (∃ t, Bound ks xs t) ∧ ∀ t, Bound ks xs t → Seen ks xs t) ∧
  ∀ w tx, let ks := table w
    let pins := Cutoff.keys w.pins
    Cutoff.query w (.deferred tx) = some (Cutoff.successor tx (first ks pins)) ∧
    argument w (.deferred tx) = some (Cutoff.successor tx (first ks pins))

end MVCC.PendingScan
