-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardFrames

namespace MVCC.EditFrames
open TypedCalls Gates ReaderFrames
open MirEvidenceTxEditMir MirEvidencePathMir MirEvidenceAllocationMir
open MemoryOps (State)

-- Execute each ownership test on its captured blocks. Stop after
-- the final decision to observe the successor with its typed trail.
structure Branch where
  body : MirView.Body
  start : Nat
  edit : Nat

def branch : Site → Branch
  | .insert => ⟨body_insert, 49, 54⟩
  | .insertParent => ⟨body_insert, 324, 327⟩
  | .remove => ⟨body_deleteOne, 8, 14⟩
  | .removeMany => ⟨body_deleteMany, 23, 29⟩
  | .replaceChild => ⟨body_replaceChild, 13, 15⟩
  | .root => ⟨body_rootMut, 3, 5⟩
  | .descend => ⟨body_descend, 22, 24⟩
  | .replaceOnly => ⟨body_replaceInPlace, 0, 3⟩
  | .checksumRoot => ⟨body_checksum, 1, 3⟩
  | .checksum => ⟨body_sealTree, 0, 2⟩
  | .checksumChild => ⟨body_sealTree, 25, 27⟩
  | .subtreeChecksum => ⟨MirEvidencePackMir.body_sealValues, 19, 21⟩
  | .visitRoot => ⟨body_visitor, 2, 4⟩
  | .visit => ⟨body_visit, 0, 2⟩
  | .visitChild => ⟨body_visit, 29, 31⟩

def advance (b : MirView.Body) : Nat → MirView.State → MirView.State
  | 0, _ => .refused
  | _ + 1, .next pc e [] log => .next pc e [] log
  | n + 1, .next pc e ds log => advance b n (MirView.step b none pc e ds log)
  | _ + 1, _ => .refused

def path (site : Site) (own fit : Bool) :=
  let check := if own then [1, Slots.bit fit] else [0]
  match site with
  | .insert => check
  | .remove | .removeMany => 1 :: check
  | _ => [Slots.bit own]

def finish (site : Site) (own fit : Bool) :=
  let b := branch site
  advance b.body 10 (MirView.entry b.start (path site own fit))

def destination : MirView.State → Option Nat
  | .next pc _ [] _ => some pc
  | _ => none

structure Stack where
  query : Call
  test : Call
  gate : MirView.State
  edit : Call
  write : Call
  address : Call

-- The cache returns a writable page only on a successful order
-- check, address calculation and file write. The allocator lookup
-- uses the same page number as the ownership gate.
structure Bound (x : State) (p : Nat) (site : Site) (fit : Bool) (s : Stack) : Prop where
  query : Uses body_uncommitted [] s.query
  test : Uses MirEvidenceOwnershipMir.body_contains (ShardFrames.lookup x.privateSet p) s.test
  gate : finish site (Shards.contains x.privateSet p) fit = s.gate
  target : destination s.gate = some (branch site).edit
  edit : Uses body_mutable [] s.edit
  write : Uses body_writeAccess [0, 0] s.write
  address : Uses MirEvidenceOwnershipMir.body_address [0] s.address

structure Seen (x : State) (p : Nat) (site : Site) (fit : Bool) (s : Stack) : Prop where
  test : Completed s.test (ShardFrames.probe x.privateSet p) false (Shards.contains x.privateSet p)
  returned : s.query.events.getLast? = some (.returned (.result 1))
  privatePage : Shards.contains x.privateSet p = true
  allowed : MemoryOps.allowed x p site fit = some .edit
  caller : MirView.trace body_mutable [] = some s.edit.events
  write : MirView.trace body_writeAccess [0, 0] = some s.write.events
  address : MirView.trace MirEvidenceOwnershipMir.body_address [0] = some s.address.events

def Law :=
  (∀ site own fit, destination (finish site own fit) = some (branch site).edit ↔
    gate site own fit = some .edit) ∧
  ∀ x p site fit,
    ((∃ s, Bound x p site fit s) ↔ MemoryOps.allowed x p site fit = some .edit) ∧
    ∀ s, Bound x p site fit s → Seen x p site fit s

end MVCC.EditFrames
