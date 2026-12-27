-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryEdgeSpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall PlanDelete

def val (kv : Entry) := Event.call 47 [entryPair kv] (.bytes kv.2)
def push (kv : Entry) :=
  Event.call 70 [leafBuilder, .bytes kv.1, .bytes kv.2] unit

def collect (a : Source) : Nat → List Entry → List Event
  | _, [] => []
  | i, kv :: ys =>
    get a i kv :: key kv :: val kv :: push kv :: collect a (i + 1) ys

def feed (a : Source) (x : Slot) (l r : List Entry) :=
  collect a 0 l ++
    if x.i = n a then [count a, push (a.k, a.v)]
    else push (a.k, a.v) :: (collect a (Rebuild.advance x) r ++ [count a])

def values (a : Source) (x : Slot) :=
  [(1, helper a.c), (2, old a), (4, .bytes a.k), (5, .bytes a.v), (13, rd a),
    (19, .word x.i), (20, boolean x.found), (348, leafBuilder)]

-- Visit the old entries in order. Insert at the chosen position and
-- skip that position's original entry exactly when replacing it.
def Filled (b : Bool) (a : Source) (x : Slot) (l r : List Entry) :=
  let body := Path.insert b
  let es := count a :: (make b a (n a + 1) ++ count a :: feed a x l r)
  Resume.borrow body (Resume.untilCall body es (Saved body 199 0 (values a x)))
    168 (init a x)

end Direct.AtLeaf
