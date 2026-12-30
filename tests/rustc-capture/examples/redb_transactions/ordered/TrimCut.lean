-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimWithdraw

namespace MVCC.TrimCut
open TrimPolicy FileSpace Reclaim
open ServiceOps (State)

def levels (l : Layout) :=
  l.top ≤ 20 ∧ 2 ^ l.top ≤ l.capacity ∧ l.capacity < 2 ^ (l.top + 1)

-- Read all regions from one layout. After a whole-region drop the
-- previous region becomes the one for which we need order bounds.
structure Ready (d : Disk) (s : State) (l : Layout) : Prop where
  size : l.valid
  orders : levels l
  live : keep d l
  free : ∀ p, p ∈ s.alloc.free → l.contains p
  bits : BitmapPool.Lists s.alloc.bitmap s.alloc.free
  available : Buddy.Available d.arena.store s.alloc.free

def reduction (force : Bool) (s : State) (l : Layout) :=
  reduceBy force l (trailing s.alloc l)

-- The service supplies the individual reservations in resize_to,
-- the leaf bits and their enumeration. It supplies no prefix proof.
structure Resize (s : State) (l : Layout) (k : Nat)
    (a : BitmapOps.Grid) (xs : Pool) : Prop where
  walk : Remove l.last (l.width - k) l.width s.alloc.bitmap a
  bits : BitmapPool.Contents a xs

def before (l : Layout) (r i : Nat) := r < l.last ∨ (r = l.last ∧ i < l.width)

def strict (l h : Layout) :=
  h.last < l.last ∨ (h.last = l.last ∧ h.width < l.width)

def Remains (s t : State) (h : Layout) :=
  ∀ r i, unused t.alloc.free r i ↔ unused s.alloc.free r i ∧ before h r i

structure Applied (d : Disk) (s : State) (l : Layout) (t : State) (h : Layout) : Prop where
  ready : Ready d t h
  smaller : strict l h
  prefixOf : ∀ r i, before h r i → before l r i
  retains : Remains s t h
  service : Shrink d s.alloc t.alloc

def Law :=
  ∀ d s l, Ready d s l → Input d s.alloc l ∧
    ∀ force a xs, let k := reduction force s l
      k ≠ 0 → Resize s l k a xs → Applied d s l (s.resized a xs) (smaller l k)

end MVCC.TrimCut
