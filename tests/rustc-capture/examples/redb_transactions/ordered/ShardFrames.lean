-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderFrames
import MemoryOps

namespace MVCC.ShardFrames
open TypedCalls Shards ReaderFrames MirEvidenceOwnershipMir

-- Use the descriptor passed as argument two throughout. The loaded
-- bit chooses whether to lock the exact set. Even a positive bit can
-- be stale or belong to another page.
def marked (x : State) (p : Nat) := BitmapOps.atBit x.filter (hash p)
def miss (x : State) (p : Nat) := Slots.bit (!marked x p)

def probe (x : State) (p : Nat) : MirView.Service Bool
  | _, .call 2 _ _ => some (marked x p)
  | b, .branch _ n => if Slots.bit (!b) = n then some b else none
  | _, .call 9 _ [.result 8, .input 2] => some (has x p)
  | _, .returned (.lit 0) => some false
  | b, .returned (.result 9) => some b
  | _, .returned _ => none
  | b, _ => some b

-- fetch_or changes only the filter. The set insertion happens
-- under the shard lock and must report a new key.
def record (p : Nat) : MirView.Service State
  | x, .branch (.result 12) n => if n = 1 then some x else none
  | x, .branch _ n => if miss x p = n then some x else none
  | x, .call 5 _ _ => some { x with filter := flag x.filter (hash p) }
  | x, .call 12 _ [.result 11, .input 2] =>
    if has x p then none
    else some { x with rows := fun k => if k = shard p then p :: x.rows k else x.rows k }
  | x, _ => some x

-- Removal reads the exact set irrespective of the filter and
-- leaves the filter unchanged.
def forget (p : Nat) : MirView.Service (Bool × State)
  | (_, x), .call 4 _ [.result 3, .input 2] => some (remove x p)
  | s, .returned (.result 4) => some s
  | _, .returned _ => none
  | s, _ => some s

def lookup (x : State) (p : Nat) := [miss x p]
def add (x : State) (p : Nat) := [miss x p, 1]

def Law :=
  ∀ x p,
    Checked body_contains (lookup x p) (probe x p) false (contains x p) ∧
    Checked body_forget [] (forget p) (false, x) (remove x p) ∧
    (has x p = false → Checked body_record (add x p) (record p) x (insert x p)) ∧
    ∀ l, Matches x l →
      contains x p = (remove x p).1 ∧ ((remove x p).1 = true ↔ p ∈ l.members)

end MVCC.ShardFrames
