-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCopySpec

namespace Direct.AtLeaf
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.LeafCall
open PlanDelete BuilderBudget

def count (a : Source) := Event.call 50 [rd a] (.word (n a))
def capacity (b : Bool) (a : Source) :=
  [count a, count a,
   Event.call 63 [rd a, .word 0, .word (n a)] (.word (payload a))] ++
  widths b a ++
  [.call 172 [allocator a.c] (.word a.c.pageSize),
   .call 111 [.word (n a + 1), .word (bytes a), width a.c.keyWidth,
     width a.c.valueWidth, .word a.c.pageSize] (.test (LeafCall.split a))]

-- The rightmost special case tests both the byte and count limits.
-- Short-circuit the size computation for every other insertion.
def Edge (b : Bool) (a : Source) (x : Slot) (pc : Nat) :=
  let es := if x.right then
      count a :: (if x.i = n a then capacity b a else [])
    else []
  Before (Path.insert b) pc 0 (saved a x) 126 (init a x) es

def make (b : Bool) (a : Source) (size : Nat) :=
  widths b a ++ [.call 69 [allocator a.c, tracking, .word size,
    width a.c.keyWidth, width a.c.valueWidth] leafBuilder]

def add (a : Source) :=
  Event.call 70 [leafBuilder, .bytes a.k, .bytes a.v] unit

def newPage (b : Bool) (a : Source) (p : Page) (bs : Bytes) :=
  let off := keyStart a.c 1 + a.k.length
  make b a 1 ++
    [add a, Event.call 162 [leafBuilder] (success (writable p)),
      Repair.numberOf b p] ++ viewPage b a p bs ++
    [.call 65 [view a.c bs] (.word off), protect p off a.v.length]

def last (a : Source) (kv : Entry) :=
  Event.call 61 [rd a] (entryPair kv)

def key (kv : Entry) := Event.call 45 [entryPair kv] (.bytes kv.1)
def separator (l r k : Bytes) := Event.call 107 [.bytes l, .bytes r] (.bytes k)

def above (a : Source) (kv : Entry) (k : Bytes) :=
  [last a kv, key kv, separator kv.1 a.k k]

-- A single large value is not moved. Position zero prepends the
-- new page and flips which of the two checksum fields is deferred.
def Large (b : Bool) (a : Source) (x : Slot) (kv : Entry)
    (p : Page) (bs k : Bytes) :=
  let body := Path.insert b
  let test := if x.i = 0 then [get a 0 kv, key kv, separator a.k kv.1 k]
    else above a kv k
  let es := newPage b a p bs ++ test ++ [number b a, Path.release a.p a.page]
  let out := double a p k (decide (x.i = 0))
  Resume.borrow body (Resume.returned body es (success out.arg)) 14 (init a x)

def Append (b : Bool) (a : Source) (x : Slot) (kv : Entry)
    (p : Page) (bs k : Bytes) :=
  let body := Path.insert b
  let es := newPage b a p bs ++ [number b a, Path.release a.p a.page]
  let out := double a p k false
  Resume.untilCall body (above a kv k)
    (Resume.borrow body (Resume.returned body es (success out.arg)))
    142 (init a x)

end Direct.AtLeaf
