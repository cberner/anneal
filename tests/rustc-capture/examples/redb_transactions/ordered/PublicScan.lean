-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMap
import Gap
import ScanRangeSpec

namespace MVCC.PublicScan
open Isolation PublicMap TableBytes

-- Iterating a reversed range exchanges the underlying iterator's ends.
def side (rev back : Bool) : Scan.Side :=
  if rev == back then .front else .back

-- Keep errors distinct from exhaustion, including errors after the
-- first failed fetch. Neither occurs for a reliable resolver.
def reply : Scan.Reply → Option (Option Entry)
  | .item e => some (some (entry e))
  | .done => some none
  | .error _ | .previousIo => none

def orderedRows (xs : Rows) (rev : Bool) :=
  (if rev then xs.reverse else xs).map entry

def position (seek : Gap.Seek) :=
  let k := endpoint seek.bound
  if seek.upper then Spec.upper k else Spec.lower k

def cursor (l r : Rows) : Gap := ⟨l.reverse.map entry, r.map entry⟩

def Law :=
  (∀ (xs : Rows) rev ds,
    (Scan.normal xs (ds.map (side rev))).map reply =
      (consume (orderedRows xs rev) ds).map some) ∧
  ∀ f seek l r, Scan.Cut Spec.compareBytes (position seek) l r →
    Gap.start (api f) (l ++ r) seek = cursor l r

end MVCC.PublicScan
