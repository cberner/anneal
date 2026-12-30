-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FreeTail

namespace MVCC.TrimPolicy
open BitmapOps Reclaim RollbackOps FileSpace

-- The last region can be partial. Every earlier one has full width.
-- The region index is zero based, including for a one-region file.
structure Layout where
  last : Nat
  width : Nat
  capacity : Nat
  top : Nat

def Layout.region (l : Layout) : MergePlan.Region := ⟨l.width, l.capacity, l.top⟩

def Layout.contains (l : Layout) (p : M1.Page) :=
  p.stop ≤ l.capacity ∧ (p.region < l.last ∨ (p.region = l.last ∧ p.stop ≤ l.width))

def Layout.inside (l : Layout) (r i : Nat) :=
  i < l.capacity ∧ (r < l.last ∨ (r = l.last ∧ i < l.width))

def Layout.valid (l : Layout) :=
  l.last < 1048576 ∧ 0 < l.width ∧ l.width ≤ l.capacity ∧ l.capacity ≤ 1048576

-- Supply the layout and the leaf bits, including the bitmaps from
-- which find_free_order reads. No trailing count is an input.
structure Input (d : Disk) (x : MemoryOps.State) (l : Layout) : Prop where
  size : l.valid
  occupied : ∀ n, Live d.arena.store n → l.contains (Pages.page n)
  listed : FreeOrder.Valid x.bitmap l.region l.last x.free
  available : Buddy.Available d.arena.store x.free

def trailing (x : MemoryOps.State) (l : Layout) :=
  FreeTail.count (FreeTail.blocks x.bitmap l.region l.last)

-- Default mode takes a single step, rounding down both the
-- threshold and the reduction. Maximum mode can remove
-- the last region outright, except for the very first region.
def reduceBy (force : Bool) (l : Layout) (n : Nat) :=
  if n = 0 then 0
  else if n < l.width / 2 ∧ force = false then 0
  else if 0 < l.last ∧ n = l.width then n
  else if force then min (l.width - 1) n else n / 2

def smaller (l : Layout) (k : Nat) :=
  if k = l.width then { l with last := l.last - 1, width := l.capacity }
  else { l with width := l.width - k }

def keep (d : Disk) (l : Layout) :=
  ∀ n, Live d.arena.store n → l.contains (Pages.page n)

structure Result (d : Disk) (x : MemoryOps.State) (l : Layout) (k : Nat) : Prop where
  natural : k ≤ l.width
  valid : (smaller l k).valid
  kept : keep d (smaller l k)
  prefixOf : ∀ r i, (smaller l k).inside r i ↔
    i < l.capacity ∧ (r < l.last ∨ (r = l.last ∧ i < l.width - k))
  released : ∀ i, l.width - k ≤ i → i < l.width → unused x.free l.last i
  strict : k ≠ 0 →
    (smaller l k).last < l.last ∨
      ((smaller l k).last = l.last ∧ (smaller l k).width < l.width)

def Law :=
  ∀ d x l, Input d x l →
    FreeTail.Exact x.free l.last l.width (trailing x l) ∧
      ∀ force, Result d x l (reduceBy force l (trailing x l))

end MVCC.TrimPolicy
