-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterCalls
import ReaderCounts
import Pins
import PostCode

namespace MVCC.WriterPins
open Reclaim MirEvidencePublishMir ReturnCode

-- Values in the pending map are durable ancestors. The work set need
-- not be a subset of the pending keys. Count all references to this
-- ancestor, including readers and persistent savepoints unrelated to
-- the writer. No other reference count is touched by these two calls.
structure Physical where
  entries : List (Nat × Nat)
  work : List Nat
  refs : Nat

def initial (base : Nat) (keys work : List Nat) (n k : Nat) : Physical :=
  ⟨rows base keys, work, n + k + keys.length⟩

def choices (more : Bool) : Pin → List Nat
  | .lock => [1]
  | .add => [0, 1]
  | .done => [0, 0, 1, Slots.bit more]

-- Interpret the actual arguments to addRef, insert and the optional
-- work-set insertion. A failed add performs its own compensation.
def register (base id k : Nat) (old : Physical) (more : Bool) (pin : Pin) :
    Option (Physical × Bool) :=
  (MirView.trace body_register (choices more pin)).bind fun log =>
    (Flow.reply log).bind fun failed =>
      match log.filter (Flow.focus [9, 15, 22]) with
      | [.returned _] => if failed then some (old, true) else none
      | [.call 9 _ [_, _, .input 4, _], .returned _] =>
        if failed then
          (ReaderCounts.compensate old.refs).map fun n => ({ old with refs := n }, true)
        else none
      | .call 9 _ [_, _, .input 4, _] ::
        .call 15 _ [.field (.result 31) 8, .input 3, .input 4] :: rest =>
        let marked := match rest with
          | [.returned _] => some old.work
          | [.call 22 _ [.field (.result 20) 9, .input 3], .returned _] =>
            some (id :: old.work)
          | _ => none
        if failed then none else
          marked.bind fun work => (ReaderCounts.add k old.refs).map fun n =>
            (⟨(id, base) :: old.entries, work, n⟩, false)
      | _ => none

-- One decrement per value of the map taken from the tracker. Recheck
-- each release, including the final transition to no active references.
def remove (base k n : Nat) : List Nat → Option Nat
  | [] => some n
  | i :: is =>
    if i = base then
      (ReaderCounts.remove k n).bind fun m => remove base k m is
    else none

def clear (base k : Nat) (old : Physical) : Option Physical :=
  (CommitCode.unpin old.entries).bind fun ids =>
    (remove base k old.refs ids).map fun n => ⟨[], old.work, n⟩

-- Work is the set *at this call*. A sweep can separately have removed
-- old hints. Failed registrations retain the actual previous state.
-- The safety journal in Isolation.install conservatively records an
-- ancestor even on error. The allocator latch then excludes writers.
def Law :=
  (∀ p more, MirView.trace body_register (choices more p) = p.log more) ∧
  ∀ base now id keys work n k, Pending base now keys → base ≤ now → now < id →
    let old := initial base keys work n k
    id ∉ keys ∧ Pending base id (id :: keys) ∧
    clear base k old = some ⟨[], work, n + k⟩ ∧
    ∀ more pin, register base id k old more pin =
      if pin.failed then some (old, true) else
        some (initial base (id :: keys) (if more then id :: work else work) n k,
          false)

end MVCC.WriterPins
