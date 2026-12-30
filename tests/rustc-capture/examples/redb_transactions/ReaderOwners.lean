-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCounts

namespace MVCC.ReaderOwners

open MirEvidenceTxReadMir Readers

-- The guard clone in ReadOnlyTable::new has a different FnDef from
-- clones of the memory, the resolver, and the iterator's cursor. Use
-- the instantiated item from capture to distinguish the Arc operations.
-- Handles checks the source of the clone and its use in the result.
def guardItem := (MirView.target body_readTable 0).map fun p => p.1.item

def count (b : MirView.Body) : MirView.Service Nat
  | n, .call pc "core::clone::Clone::clone" [_] =>
    match MirView.target b pc, guardItem with
    | some (f, 1), some guard => some (if f.item = guard then n + 1 else n)
    | _, _ => none
  | n, _ => some n

def clones (b : MirView.Body) (ds : List Nat) :=
  (MirView.trace b ds).bind (MirView.fold (count b) 0)

def plus (x y : Option Nat) := x.bind fun i => y.map fun j => i + j

def allocated :=
  match MirView.trace body_transaction [0] with
  | some (.call 0 "alloc::sync::Arc::<T>::new" [.input 2] :: _) => some 1
  | _ => none

def created (k : Kind) : Option Nat :=
  match k.role with
  | .transaction => allocated
  | .table => plus (clones body_openTable [0, 0, 0, 0]) (clones body_readTable [0])
  | .range => clones body_wrapRange []
  | .ownedRange => plus (clones body_wrapRange []) (clones body_ownedRange [0])
  | .cursor => clones body_lower [0]
  | .value => clones body_ownResult []
  | .untyped => clones body_openRaw [0, 0, 0]
  | .multimap => plus (clones body_openMulti [0, 0, 1, 0]) (clones body_multi [0])
  | .groups => clones body_multiBounded [0]
  | .ownedGroups => plus (clones body_multiBounded [0]) (clones body_multiOwnedRange [0])
  | .values => clones body_multiGet [0, 1, 0]
  | .ownedValues => plus (clones body_multiInner [0, 1, 0]) (clones body_multiOwnedGet [0])
  | _ => none

-- Both components of the result may retain references. In the group
-- case the nested iterator already carries one before being wrapped.
def produced : Output → Option Nat
  | .point => clones body_ownResult []
  | .row back => clones (if back then body_yieldBack else body_yieldNext) []
  | .group back => plus
      (clones (if back then body_multiBack else body_multiNext) [0, 0])
      (clones (if back then body_pairsBackBuild else body_pairsNextBuild) [])
  | .item back => clones (if back then body_setBackBuild else body_setNextBuild) []

def Law :=
  (∀ n k, created k = some (strong [⟨n, k⟩])) ∧
  (∀ n op, produced op = some (strong (results n op.kinds))) ∧
  clones body_upper [0] = created .cursor ∧
  clones body_cloneRange [] = created .range ∧
  plus (clones body_cloneRange []) (clones body_cloneOwned []) = created .ownedRange ∧
  clones body_openMultiRaw [0, 0, 1] = created .untyped ∧
  clones body_multiGet [0, 0, 0] = created .values ∧
  plus (clones body_multiInner [0, 0, 0]) (clones body_multiOwnedGet [0]) =
    created .ownedValues

end MVCC.ReaderOwners
