-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessLines
import TypedSteps

namespace MVCC.ProcessFrames
open Flow ReclaimCode TypedCalls MirEvidenceUnpersistedMir ProcessLines

def path : Rows → List Nat
  | [] => [0]
  | _ :: rs => 1 :: path rs

def head := TrackingCode.read ++ [
  .call 3 UnpersistedMir.rangeData.path [.result 2, .input 2, .input 3], .drop (.result 1),
  ReclaimCode.length 5 (.result 3),
  .call 6 "alloc::vec::Vec::<T>::with_capacity" [.result 5], iterator 7 (.result 3)]

def lap (x freePage ids it : Value) :=
  [next 9 it, arm 9 1, iterator 12 (component 9 1),
    .call 14 "core::iter::Iterator::filter" [.result 12, .op UnpersistedMir.keep.path [freePage]],
    .call 15 "core::iter::Iterator::collect" [.result 14],
    locked 16 (.field x 0), unwrap 17 16, derefMut 18 (.result 17),
    .call 19 UnpersistedMir.replaceData.path [.result 18, component 9 0, .result 15],
    .drop (.result 17), push 21 ids (component 9 0)]

def stop (freePage ids it : Value) :=
  [next 9 it, arm 9 0, .drop it, .drop freePage, Event.returned ids]

def turns : Rows → List Event
  | [] => stop (.input 4) (.result 6) (.result 7)
  | _ :: rest => lap (.input 1) (.input 4) (.result 6) (.result 7) ++ turns rest

-- The allocator state crosses both loop levels. The callback for
-- each page in one snapshot row precedes its replacement. The id
-- enters the return vector after the second guard has been dropped.
inductive Cursor where
  | ready (input : Rows) (ids : List Nat) (out : SweepPlan.Output)
  | filtered (id : Nat) (rest : Rows) (ids : List Nat) (out : SweepPlan.Output)
  | replaced (id : Nat) (rest : Rows) (ids : List Nat) (out : SweepPlan.Output)

def relevant : Event → Bool
  | .call 15 .. | .call 19 .. | .call 21 .. => true
  | _ => false

def step : MirView.Service Cursor
  | .ready ((id, ps) :: rows) ids out, .call 15 _ [.result 14] =>
    let r := collect out.state ps
    some (.filtered id rows ids
      ⟨out.released ++ r.freed, out.kept ++ [r.kept], r.state⟩)
  | .filtered id rows ids out,
    .call 19 _ [.result 18, .field (.field (.result 9) 0) 0, .result 15] =>
    some (.replaced id rows ids out)
  | .replaced id rows ids out, .call 21 _ [.result 6, .field (.field (.result 9) 0) 0] =>
    some (.ready rows (ids ++ [id]) out)
  | _, _ => none

def start (s : Unpersisted.State) (rs : Rows) := Cursor.ready rs [] ⟨[], [], s⟩
def finish (s : Unpersisted.State) (rs : Rows) :=
  Cursor.ready [] (batch rs).ids (result s rs)

structure Stack where
  process : Call
  range : Call
  lines : List Line

def rangePath (lo hi : Nat) := [Slots.bit (decide (hi ≤ lo))]

structure Bound (s : Unpersisted.State) (lo hi : Nat) (rs : Rows) (a : Stack) : Prop where
  process : Uses body_process (path rs) a.process
  range : Uses body_rangeData (rangePath lo hi) a.range
  lines : ProcessLines.Bound s rs a.lines

structure Seen (s : Unpersisted.State) (lo hi : Nat) (rs : Rows) (a : Stack) : Prop where
  trace : a.process.events = head ++ turns rs
  range : MirView.trace body_rangeData (rangePath lo hi) = some a.range.events
  lines : ProcessLines.Seen s rs a.lines
  result : MirView.fold step (start s rs) (a.process.events.filter relevant) = some (finish s rs)
  effect : Effect a.process relevant step (start s rs) (fun v => v = finish s rs)

-- Run the range query on exactly the decoded rows. If the lower
-- bound reaches the exclusive upper bound no predicate can run.
def Law :=
  ∀ s lo hi data, let rs := selected lo hi data
    (hi ≤ lo → rs = []) ∧ (∃ a, Bound s lo hi rs a) ∧
    ∀ a, Bound s lo hi rs a → Seen s lo hi rs a

end MVCC.ProcessFrames
