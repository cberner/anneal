-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StageCode
import Slots

namespace MVCC.FlushCode
open Flow StageMir

def next := Event.call 3 "core::iter::Iterator::next" [.input 7]

def take := [Event.call 0 "core::mem::take" [member 1 3],
  .call 1 "core::iter::IntoIterator::into_iter" [.result 0]]

def iteration (ds : List Nat) :=
  resume updates none (.next 3 .input ds id)

def Init :=
  trace flush [0] = some [.call 0 updates.path [.input 1], tried 1 0, arm 1 0,
    .call 4 finalize.path [payload 1], .returned (.result 4)] ∧
  trace flush [1] = some [.call 0 updates.path [.input 1], tried 1 0, arm 1 1,
    errorExit 5 1, .returned (.result 5)] ∧
  trace finalize [] = some [
    .call 0 "tree_store::btree::BtreeMut::<K, V>::finalize_dirty_checksums" [member 1 0],
    .returned (.result 0)] ∧
  slice updates 0 3 [] = some (take ++ [.stopped 3]) ∧
  origins updates 0 3 [] [1, 7] = some [.input 1, .result 1] ∧
  iteration [0] = some [next, arm 3 0, .drop (.input 7), ok (.input 1)]

def name := component 3 0
def pending (i : Nat) := Value.field (component 3 1) i

def asStr (i : Nat) := Event.call i "alloc::string::String::as_str" [name]

def fetchName := [next, arm 3 1, asStr 6,
  .call 8 "tree_store::btree::BtreeMut::<K, V>::get" [member 1 0, .result 6],
  tried 9 8]

def loaded := fetchName ++ [arm 9 0,
  .call 11 "core::option::Option::<T>::unwrap" [payload 9],
  .call 14 "tree_store::btree_base::AccessGuard::<'a, V>::value" [.result 11],
  .drop (.result 11)]

def compared (kind eq : Nat) := loaded ++ [.branch (pending 2) 0, arm 14 kind,
  .call 19 "core::cmp::PartialEq::eq" [payload 14, pending 0], .branch (.result 19) eq]

def start (multi dirty : Bool) :=
  let kind := Slots.bit multi
  (if dirty then loaded ++ [.branch (pending 2) 1] else compared kind 0) ++
    [arm 14 kind]

def checksum (multi : Bool) :=
  if multi then [cloned 25 (member 1 2),
    .call 36 "tree_store::multimap_btree::finalize_tree_and_subtree_checksums"
      [pending 0, field 14 2, field 14 3, .result 25], tried 37 36]
  else [cloned 26 (member 1 2), cloned 27 (member 1 4),
    .call 28 "tree_store::btree::UntypedBtreeMut::new"
      [pending 0, .result 26, .result 27, field 14 2, field 14 3],
    .call 29 "tree_store::btree::UntypedBtreeMut::finalize_dirty_checksums"
      [.result 28], tried 30 29]

def result (multi : Bool) : Nat := if multi then 37 else 30

def destroy (multi : Bool) :=
  if multi then [] else [Event.drop (.result 28)]

def saved (multi : Bool) :=
  let i := result multi
  checksum multi ++ [arm i 0, .store (payload 14) (payload i),
    .store (field 14 1) (pending 1)] ++ destroy multi ++ [asStr 42,
    .call 43 "tree_store::btree::BtreeMut::<K, V>::insert" [member 1 0, .result 42, .result 14],
    tried 44 43]

def done := [Event.drop (.result 14), .drop name]

def choices (multi dirty : Bool) :=
  let kind := Slots.bit multi
  if dirty then [1, 0, 1, kind] else [1, 0, 0, kind, 0, kind]

-- One successful back edge preserves the directory and iterator
-- bindings for the next iteration. The map and tree services supply
-- the entry, lookup, comparison, checksum and insert results.
def loop (ds : List Nat) (body : List Event) :=
  match run updates (some 3) (step updates none 3 .input ds id) with
  | .done log env => log = body ++ [Event.stopped 3] ∧
    env 1 = Value.input 1 ∧ env 7 = Value.input 7
  | _ => False

def Skip (multi : Bool) :=
  loop [1, 0, 0, Slots.bit multi, 1] (compared (Slots.bit multi) 1 ++ done)

def Write (multi dirty : Bool) :=
  let ds := choices multi dirty
  let begin := start multi dirty
  let err := if multi then 40 else 33
  loop (ds ++ [0, 0]) (begin ++ saved multi ++ [arm 44 0, .drop (payload 44)] ++ done) ∧
  iteration (ds ++ [1]) = some (begin ++ checksum multi ++ [arm (result multi) 1,
    errorExit err (result multi)] ++ destroy multi ++ done ++
    [.drop (.input 7), .returned (.result err)]) ∧
  iteration (ds ++ [0, 1]) = some (begin ++ saved multi ++ [arm 44 1,
    errorExit 47 44] ++ done ++ [.drop (.input 7), .returned (.result 47)])

-- Interpret closing and reopening against the same pending map.
-- A pending empty root is authoritative, just like a nonempty one.
def reopened (current : Root) (staged : Option Root) : Option Root :=
  match staged with
  | none =>
    match trace StageMir.readStaged [0, 0, 1, 0] with
    | some log =>
      match log.getLast? with
      | some (.returned (.result 22)) => some current
      | _ => none
    | _ => none
  | some r =>
    match sectionEvents readStaged 0 19 [0, 0, 1, 1] [13, 15] with
    | some [.call 13 _ [.field (.input 1) 3, .input 2],
        .call 15 _ [_, .field (.field (.result 13) 0) 0,
          .field (.field (.result 13) 0) 1], .stopped 19] => some r
    | _ => none

def Law :=
  StageCode.Law ∧ Init ∧
  iteration [1, 1] = some (fetchName ++ [arm 9 1, errorExit 12 9,
    .drop name, .drop (.input 7), .returned (.result 12)]) ∧
  (∀ multi, Skip multi ∧ ∀ dirty, Write multi dirty) ∧
  ∀ current staged, reopened current staged = some (staged.getD current)

end MVCC.FlushCode
