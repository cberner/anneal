-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedTrees

namespace MVCC.QueryCalls
open Isolation PublicMap OrderedCalls OrderedTrees TreeStorage

-- A read starts with a lookup in the directory of the chosen
-- snapshot. No current header or precomputed answer occurs here.
def Lookup (f : File) (s : Store) (r : Root) (out : Option Root) :=
  ∃ n dir req raw, Holds f.format s r n dir ∧
    PointCall f s dir req f.name raw ∧ openResult raw = out

def Opened (f : File) (s : Store) (r : Root) :=
  ∃ table, Lookup f s r (some table)

-- A complete scan includes the terminal request. In particular an
-- empty prefix of a nonempty scan is not a complete empty result.
inductive Returned (f : File) (s : Store) (table : Root) : Query → Answer → Prop where
  | point {n v req k raw reply} (stored : Holds f.format s table n v)
      (get : PointCall f s v req k raw) (seen : value raw = some reply) :
      Returned f s table (.point k) (.point reply)
  | scan {n v lo hi rev raw xs}
      (stored : Holds f.format s table n v) (lower : BoundOK lo) (upper : BoundOK hi)
      (range : RangeCall f s v lo hi rev (List.replicate (xs.length + 1) false) raw)
      (seen : raw.map (observe f s) = (xs.map some ++ [none]).map some) :
      Returned f s table (.scan lo hi rev) (.rows xs)

def Reply (f : File) (s : Store) (r : Root) (q : Query) (a : Answer) :=
  ∃ table, Lookup f s r (some table) ∧ Returned f s table q a

-- An owned iterator yields two handles on each successful item,
-- including an item following a mixture of front and back calls.
def Yield (f : File) (s : Store) (r : Root) : Take → Prop
  | .get k v => Reply f s r (.point k) (.point (some v))
  | .row lo hi rev prior back item =>
    ∃ table n v raw, Lookup f s r (some table) ∧ Holds f.format s table n v ∧
      BoundOK lo ∧ BoundOK hi ∧ RangeCall f s v lo hi rev (prior ++ [back]) raw ∧
      (raw.map (observe f s)).getLast? = some (some (some item))
  | .otherGet | .otherRow _ | .group _ | .item _ => True

def Law := ∀ f s r,
  (∀ out, Lookup f s r out → (api f).resolve s r = out) ∧
  (∀ table xs q a, Tree f s table xs → Returned f s table q a →
    a = (api f).expected xs q) ∧
  (∀ q a, Reply f s r q a → (api f).read s r q a) ∧
  ∀ op, Yield f s r op → op.observed ((api f).read s r)

end MVCC.QueryCalls
