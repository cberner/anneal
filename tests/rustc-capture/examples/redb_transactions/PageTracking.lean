-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapOps
import BuddyCode

namespace MVCC.PageTracking
open Flow MirEvidenceBitmapMir

def store (i n : Nat) :=
  Event.call i "core::sync::atomic::Atomic::<bool>::store"
    [member 1 0, .lit n, .op "core::sync::atomic::Ordering::Relaxed" []]

def closed := Value.op "tree_store::page_store::base::PageTrackerPolicy::Closed" []

def Paths :=
  BuddyCode.Tracking ∧
  MirView.trace body_trackingNew [] = some [.call 0 "core::default::Default::default" [],
    .returned (.op "tree_store::page_store::base::PageTrackerPolicy::Track"
      [.result 0])] ∧
  MirView.trace body_trackPagesNew [] = some [
    .call 0 "core::sync::atomic::Atomic::<bool>::new" [.lit 1],
    .call 1 body_trackingNew.func.path [],
    .call 2 "sync::spin::Mutex::<T>::new" [.result 1],
    .returned (.op "tree_store::page_store::base::PageTracker"
      [.result 0, .result 2])] ∧
  MirView.trace MirEvidenceDraftMir.body_disable [] = some [
    locked 0 (member 1 1), unwrap 1 0, derefMut 2 (.result 1),
    .drop (.result 2), .store (.result 2)
      (.op "tree_store::page_store::base::PageTrackerPolicy::Ignore" []),
    .drop (.result 1), store 5 0, .returned unit] ∧
  MirView.trace body_closePages [0] = some [store 0 1, locked 1 (member 1 1),
    .call 2 "error::LockResultExt::or_poisoned" [.result 1],
    tried 3 2, arm 3 0, derefMut 6 (payload 3),
    .call 9 body_closeSet.func.path [.result 6], .drop (payload 3),
    ok (.result 9)] ∧
  MirView.trace body_closeSet [1] = some [
    .call 0 "core::mem::replace" [.input 1, closed], arm 0 1,
    .returned (payload 0)] ∧
  MirView.trace body_closeSet [0] = some [
    .call 0 "core::mem::replace" [.input 1, closed], arm 0 0,
    .call 5 "core::default::Default::default" [], .returned (.result 5)] ∧
  MirView.trace MirEvidenceBuddyMir.body_resetPolicy [0, 1] = some [
    .branch (.tag (.input 1)) 0, .branch (.lit 1) 1,
    .call 4 "core::default::Default::default" [], .returned (.result 4)]

-- The data tracker is optional. It is distinct from the private ledger
-- shared by every table. During metadata work Rust passes an independent
-- Ignore tracker, with no authority to release a tracked data page.
inductive Policy where
  | ignore
  | track (xs : List Nat)
  | closed

def entries : Policy → List Nat
  | .track xs => xs
  | _ => []

def reset : Policy → Option (List Nat × Policy)
  | .track xs => some (xs, .track [])
  | .ignore => some ([], .ignore)
  | .closed => none

def close : Policy → Option (List Nat × Policy)
  | .track xs => some (xs, .closed)
  | .ignore => some ([], .closed)
  | .closed => none

def update (data add : Bool) (p : Nat) (policy : Policy) : Option Policy :=
  if data then
    match policy with
    | .closed => none
    | .ignore => some .ignore
    | .track xs =>
      if xs.contains p == add then none
      else some (.track (if add then p :: xs else xs.filter fun q => q != p))
  else some policy

def Tracks (t : Policy) (ps : List Nat) :=
  (entries t).Nodup ∧ ∀ p, p ∈ entries t → p ∈ ps

def Law :=
  Paths ∧ ∀ t ps, Tracks t ps →
    (∀ result, reset t = some result ∨ close t = some result →
      result.1 = entries t ∧ result.1.Nodup ∧
        (∀ p, p ∈ result.1 → p ∈ ps) ∧ entries result.2 = []) ∧
    ∀ p data t',
      (update data true p t = some t' → p ∉ ps → Tracks t' (p :: ps)) ∧
      (update data false p t = some t' → (data = false → p ∉ entries t) →
        Tracks t' (ps.filter fun q => q != p))

end MVCC.PageTracking
