-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MemoryOps

namespace MVCC.FileSpace
open Reclaim MemoryOps

-- Compare physical positions so splitting a free block at the new
-- end of a region does not change the meaning of the retained part.
def unused (xs : Pool) (r i : Nat) :=
  ∃ p, p ∈ xs ∧ p.region = r ∧ p.start ≤ i ∧ i < p.stop

-- The target layout supplies the last region and its length. A shorter
-- file retains all live pages and exactly the prefix of unused space.
def Prefix (d : Disk) (before : Nat → Nat → Prop) (ys : Pool) :=
  ∃ last width : Nat,
    (∀ n, Live d.arena.store n →
      let p := Pages.page n
      p.region < last ∨ (p.region = last ∧ p.stop ≤ width)) ∧
    ∀ r i, unused ys r i ↔
      before r i ∧ (r < last ∨ (r = last ∧ i < width))

def removed (region lo hi r i : Nat) := region = r ∧ lo ≤ i ∧ i < hi

-- During resize, record_alloc_inner reserves a specific block.
-- It can find an unset bit directly or split a free ancestor,
-- returning the sibling on either side of the path. By contrast,
-- alloc_inner returns the left child when it splits.
inductive Reserve : BitmapOps.Grid → M1.Page → BitmapOps.Grid → Prop where
  | mark {a p} (free : BitmapOps.used a p = false) :
      Reserve a p (BitmapOps.put a p true)
  | split {a b p} (busy : BitmapOps.used a p = true)
      (higher : Reserve a (Buddy.parent p) b) :
      Reserve a p (BitmapOps.put b (Buddy.buddy p) false)

-- Process exactly the interval [lo, hi) in ascending address order.
-- For a removed region the discarded bitmap can be enumerated by
-- taking its complete set of free blocks in the same order.
inductive Remove (r : Nat) : Nat → Nat → BitmapOps.Grid → BitmapOps.Grid → Prop where
  | endAt {i a} : Remove r i i a a
  | more {p : M1.Page} {hi a b c} (region : p.region = r)
      (first : Reserve a p b) (later : Remove r p.stop hi b c) :
      Remove r p.start hi a c

-- resize_to drops all regions past the new last one. A removed
-- bitmap can include busy bits, for example after a write failed
-- before delivering the allocation to the caller.
def Discard (last : Nat) (a b : BitmapOps.Grid) :=
  ∀ p, BitmapOps.used b p = false ↔ BitmapOps.used a p = false ∧ p.region ≤ last

-- The last retained bitmap has its own resize loop. Reserve its
-- free suffix, leaving the live pages within the saved layout.
structure Cut (d : Disk) (a b : BitmapOps.Grid) (last width : Nat) : Prop where
  steps : ∃ mid hi, Discard last a mid ∧
    (∀ p, BitmapOps.used a p = false → p.region = last → p.stop ≤ hi) ∧
    Remove last width hi mid b
  live : ∀ n, Live d.arena.store n →
    let p := Pages.page n
    p.region < last ∨ p.region = last ∧ p.stop ≤ width

structure Trim (d : Disk) (x y : State) : Prop where
  bits : BitmapPool.Contents y.bitmap y.free
  cut : ∃ last width, Cut d x.bitmap y.bitmap last width

structure Shrink (d : Disk) (x y : State) : Prop where
  steps : ∃ r lo hi, Remove r lo hi x.bitmap y.bitmap
  bits : BitmapPool.Contents y.bitmap y.free
  prefixOf : Prefix d (unused x.free) y.free

end MVCC.FileSpace
