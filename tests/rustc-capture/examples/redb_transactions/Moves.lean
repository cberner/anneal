-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveCode
import Subtrees

namespace MVCC.Moves
open Pages Cow

abbrev Plan := Nat → Option Nat

def assign (m : Plan) (p q : Nat) : Plan :=
  fun x => if x = p then some q else m x

inductive Route where
  | tree
  | multimap

-- Resolve the map operand, source key and destination for each
-- get_page_mut. On a miss the ordinary helper returns None, while
-- relocate_subtrees returns its original (number, checksum) pair.
open Flow TxMoveMir in
def target (route : Route) (m : Plan) (p : Nat) : Option (Option Nat) :=
  match route, m p with
  | .tree, none =>
    match events movePage [0, 0] [61, 8] with
    | some [.call 61 _ [.input 3, .input 2],
        .returned (.op "core::prelude::v1::Ok"
          [.op "core::prelude::v1::None" []])] => some none
    | _ => none
  | .tree, some q =>
    match sectionEvents movePage 0 11 [0, 1, 0] [61, 8] with
    | some [.call 61 _ [.input 3, .input 2],
        .call 8 _ [.field (.input 1) 0, .field (.result 61) 0], .stopped 11] =>
      some (some q)
    | _ => none
  | .multimap, none =>
    match events moveMulti [0, 0] [117, 8] with
    | some [.call 117 _ [.input 6, .field (.input 1) 0],
        .returned (.op "core::prelude::v1::Ok" [.input 1])] => some none
    | _ => none
  | .multimap, some q =>
    match sectionEvents moveMulti 0 11 [0, 1, 0] [117, 8] with
    | some [.call 117 _ [.input 6, .field (.input 1) 0],
        .call 8 _ [.input 4, .field (.result 117) 0], .stopped 11] => some (some q)
    | _ => none

-- Compaction selects live pages from the two trees and their ancestors.
-- allocate_lowest must return a fresh allocation of the requested
-- whole-page size. Its contents are unconstrained. Copy only the tag
-- before comparing positions and possibly abandoning the candidate.
structure Candidate (c : Scope) (s : Store) (h : Heap) where
  src : Nat
  dest : Nat
  kind : UInt8
  old : Blob
  unused : UInt8
  rest : Blob
  source : s src = some (kind :: old)
  space : Fresh h.store dest
  order : (page src).order = (page dest).order
  shape : Shape c.size dest (unused :: rest)

variable {c : Scope} {s : Store} {h : Heap}

def Candidate.tagged (a : Candidate c s h) :=
  overwrite (reserve c h a.dest (a.unused :: a.rest)) a.dest (a.kind :: a.rest)

def Candidate.discard (a : Candidate c s h) := release a.tagged a.dest

-- Overapproximate traversal order and the lower-address test. Rejection
-- must still roll back the allocation. Repeated parent visits and skipped
-- candidates do not extend the map. Thus this also covers partial moves.
inductive PlanSteps (c : Scope) (base : Heap) : Heap → Plan → Prop where
  | empty : PlanSteps c base base (fun _ => none)
  | accept {h m} (earlier : PlanSteps c base h m)
      (a : Candidate c base.store h) (missing : m a.src = none) :
      PlanSteps c base a.tagged (assign m a.src a.dest)
  | reject {h m} (earlier : PlanSteps c base h m)
      (a : Candidate c base.store h) :
      PlanSteps c base a.discard m

-- M3 (#172) supplies the walk, computation of child pointers,
-- checksums and resulting tree. For the permission proof the walk may
-- perform *any* sequence of writes through successful map lookups.
-- In particular neither exclusivity nor a membership test is a premise.
inductive Work (c : Scope) (m : Plan) (start : Heap) : Heap → Prop where
  | nil : Work c m start start
  | write {h p q} (route : Route) (earlier : Work c m start h)
      (hit : target route m p = some (some q)) (raw : Blob)
      (sized : capacity c.size p = raw.length) :
      Work c m start (overwrite h q raw)
  | free {h p q} (route : Route) (earlier : Work c m start h)
      (hit : target route m p = some (some q))
      (removed : h.ledger.retire p = some .freed) :
      Work c m start (release h p)

def Reserved (c : Scope) (s : Store) (h : Heap) (m : Plan) :=
  (∀ p q, m p = some q →
    Live s p ∧ Fresh s q ∧ (page p).order = (page q).order ∧ Exclusive c h q) ∧
  ∀ p q r, m p = some r → m q = some r → p = q

def Accounted (before after : Heap) (m : Plan) :=
  ∀ q, q ∈ after.ledger.members →
    q ∈ before.ledger.members ∨ ∃ p, m p = some q

def Law :=
  (∀ route m p, target route m p = some (m p)) ∧
  ∀ c base plan m h, Safe c base → PlanSteps c base plan m → Work c m plan h →
    Run c base h ∧ Safe c h ∧ Reserved c base.store h m ∧ Accounted base h m ∧
    Preserves c.links c.roots base.store h.store

end MVCC.Moves
