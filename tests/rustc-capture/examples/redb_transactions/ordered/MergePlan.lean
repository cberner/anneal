-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Reservation

namespace MVCC.MergePlan
open Buddy BitmapOps BitmapPool Pages

-- The current region length can be smaller than its capacity.
-- BuddyAllocator::new sizes each order by halving the current length,
-- while max_order comes from the capacity and the page index width.
structure Region where
  pages : Nat
  capacity : Nat
  top : Nat

def Region.width (r : Region) (order : Nat) := r.pages / 2 ^ order

def Fits (r : Region) (p : M1.Page) :=
  r.pages ≤ r.capacity ∧ r.capacity ≤ 2 ^ 20 ∧ r.top ≤ 20 ∧
  2 ^ r.top ≤ r.capacity ∧ r.capacity < 2 ^ (r.top + 1) ∧
  p.order ≤ r.top ∧ p.index < r.width p.order

inductive Route where
  | top | outside | busy | join

structure Visit where
  block : M1.Page
  route : Route

structure Result where
  visits : List Visit
  grid : Grid
  block : M1.Page

def stop (a : Grid) (p : M1.Page) (why : Route) : Result :=
  ⟨[⟨p, why⟩], BitmapOps.put a p false, p⟩

def Result.push (v : Result) (p : M1.Page) : Result :=
  { v with visits := ⟨p, .join⟩ :: v.visits }

-- free_inner ends at the first absent or occupied buddy. A recursive
-- call marks the old buddy busy before switching to the parent.
def run (r : Region) : Nat → Grid → M1.Page → Result
  | 0, a, p => stop a p .top
  | d + 1, a, p =>
    if r.width p.order ≤ (buddy p).index then stop a p .outside
    else if used a (buddy p) then stop a p .busy
    else (run r d (BitmapOps.put a (buddy p) true) (parent p)).push p

def free (r : Region) (a : Grid) (p : M1.Page) := run r (r.top - p.order) a p

inductive Path (r : Region) : Grid → M1.Page → Result → Prop where
  | top {a p} (limit : p.order = r.top) : Path r a p (stop a p .top)
  | outside {a p} (below : p.order < r.top) (short : r.width p.order ≤ (buddy p).index) :
    Path r a p (stop a p .outside)
  | busy {a p} (below : p.order < r.top) (inside : (buddy p).index < r.width p.order)
      (hit : used a (buddy p) = true) : Path r a p (stop a p .busy)
  | join {a p v} (below : p.order < r.top) (inside : (buddy p).index < r.width p.order)
      (hit : used a (buddy p) = false)
      (up : Path r (BitmapOps.put a (buddy p) true) (parent p) v) :
    Path r a p (v.push p)

structure Returned (r : Region) (a : Grid) (p : M1.Page) (v : Result) : Prop where
  path : Path r a p v
  give : BitmapPool.Give a p v.grid
  available : used v.grid v.block = false
  same : v.block.region = p.region
  max : v.block.order ≤ r.top
  steps : v.block.order + 1 = p.order + v.visits.length
  covers : ∀ q, M1.separate v.block q → M1.separate p q

def Law :=
  (∀ r a p, Fits r p → Returned r a p (free r a p)) ∧
  (∀ r a p v, Path r a p v → v = free r a p) ∧
  ∀ arena r a n xs, Fits r (page n) →
    Contents (free r a (page n)).grid xs →
    BitmapPool.Release arena a n (free r a (page n)).grid xs ∧
      (free r a (page n)).block ∈ xs

end MVCC.MergePlan
