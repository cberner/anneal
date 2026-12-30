-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Unpersisted
import AllocatorCalls
import ControllerRun

namespace MVCC.Callbacks
open Flow Reclaim ReclaimCode MirEvidenceUnpersistedMir MirEvidenceTableMir

-- The copied vector must reach the concrete predicate with the same
-- free_page environment. Replace under a NEW acquisition, then report
-- the transaction even if all calls returned false.
def Loop :=
  MirView.turn body_process 9 [1] = some [
    next 9 (.input 20), arm 9 1, iterator 12 (component 9 1),
    .call 14 "core::iter::Iterator::filter"
      [.result 12, .op body_keep.func.path [.input 4]],
    .call 15 "core::iter::Iterator::collect" [.result 14],
    locked 16 (member 1 0), unwrap 17 16, derefMut 18 (.result 17),
    .call 19 body_replaceData.func.path [.result 18, component 9 0, .result 15],
    .drop (.result 17), push 21 (.input 14) (component 9 0), .stopped 9] ∧
  MirView.trace body_keep [] = some [
    .call 0 "core::ops::FnMut::call_mut" [member 1 0, .op "tuple" [.input 2]],
    .returned (.op "Not" [.result 0])] ∧
  MirView.trace body_volatileRelease [] = some [
    deref 0 (member 1 0), trackNone 1, tryFree 2 (.result 0) (.input 2) 1,
    .drop (.result 1), .returned (.result 2)] ∧
  MirView.turn body_extractBoth 47 [1] = some [next 47 (.input 97), arm 47 1,
    .call 49 "core::ops::FnMut::call_mut" [.input 4, .op "tuple" [payload 47]],
    .stopped 47]

-- Return the predicate used to retain this page in the replacement.
-- In particular the callback's true return removes the page.
def keep (f : Family) (removed : Bool) : Option Bool :=
  match f with
  | .data =>
    match MirView.trace body_keep [], MirView.trace body_volatileRelease [] with
    | some [.call 0 _ [.field (.input 1) 0, .op "tuple" [.input 2]],
        .returned (.op "Not" [.result 0])],
      some [_, _, .call 2 _ [.result 0, .input 2, .result 1], _, .returned (.result 2)] =>
      some (!removed)
    | _, _ => none
  | .system => TableCode.keepPage removed

def test (m : Durability) (s : Unpersisted.State) (p : Nat) :=
  match m with
  | .immediate => true
  | .deferred => s.pages p

def call (m : Durability) (f : Family) (s : Unpersisted.State) (p : Nat) :=
  match m with
  | .immediate =>
    match MirView.turn body_extractBoth 47 [1], MirView.trace body_durableRelease [0] with
    | some [_, _, .call 49 _ [.input 4, .op "tuple" [.field (.result 47) 0]],
         .stopped 47],
      some [_, _, .call 8 _ [_, .input 2, .result 7], _, _] => some (false, s)
    | _, _ => none
  | .deferred =>
    (Unpersisted.claim s p).bind fun out =>
      (keep f out.1).map fun kept => (kept, out.2)

structure RowResult where
  freed : List Nat
  kept : List Nat
  state : Unpersisted.State

-- The actual flags, including removal of the last allocation for an
-- epoch, are recomputed from the state left by the previous call.
def row (m : Durability) (f : Family) (s : Unpersisted.State) :
    List Nat → Option RowResult
  | [] => some ⟨[], [], s⟩
  | p :: ps =>
    (call m f s p).bind fun out =>
      (row m f out.2 ps).map fun rest =>
        if out.1 then { rest with kept := p :: rest.kept }
        else { rest with freed := p :: rest.freed }

def Cleared (m : Durability) (s : Unpersisted.State) (ps : List Nat)
    (r : RowResult) :=
  r.freed = ps.filter (test m s) ∧ r.kept = ps.filter (fun p => !(test m s p)) ∧
    (∀ p, p ∉ ps → r.state.pages p = s.pages p) ∧
    (m = .deferred → ∀ p, p ∈ ps → r.state.pages p = false) ∧
    (m = .deferred → ∀ base d, Unpersisted.Matches base d s →
      Unpersisted.Matches base (r.freed.foldl release d) r.state)

def Law :=
  AllocatorCalls.Callbacks ∧ Loop ∧
  ∀ m f s ps, ps.Nodup → ∃ r, row m f s ps = some r ∧
    Cleared m s ps r ∧
    (m = .deferred → f = .system → TableCode.Complete ps r.kept) ∧
    Isolation.Driver.Loops.drain m f (test m s) (Unpersisted.tracking s) ps =
      some r.freed

end MVCC.Callbacks
