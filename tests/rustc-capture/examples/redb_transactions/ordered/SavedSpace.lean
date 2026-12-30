-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimBatch
import LayoutRead
import ExtendGrid

namespace MVCC.SavedSpace
open FileSpace FileGrowth ExtendGrid BitmapOps BitmapPool Reclaim
open MemoryOps (State)
open LayoutMath (index width)

-- On a change of region count, the last surviving region used to
-- be full. Otherwise its old length is encoded by the current tail.
def high (f : Format) (current saved : Layout) :=
  if current.count = saved.count then width f current else f.capacity

def region (f : Format) (current saved : Layout) : MergePlan.Region :=
  ⟨high f current saved, f.capacity, f.capacity.log2⟩

def Cuts (f : Format) (current saved : Layout) (a b : Grid) :=
  ∃ mid, Discard (index saved) a mid ∧
    Remove (index saved) (width f saved) (high f current saved) mid b

def Calls (f : Format) (current saved : Layout) (a b : Grid) :=
  ∃ mid log, Discard (index saved) a mid ∧
    TrimBatch.Script (region f current saved) (index saved)
      (width f saved) (high f current saved) mid log b

def inside (f : Format) (saved : Layout) (r i : Nat) :=
  r < index saved ∨ r = index saved ∧ i < width f saved

structure Ready (f : Format) (current saved : Layout) (d : Disk) (x : State) : Prop where
  present : LayoutMath.Input f current
  format : LayoutMath.Input f saved
  live : Held f d.arena.store (saved.slots f)
  limit : Below f x.bitmap (current.slots f)
  listed : Lists x.bitmap x.free
  available : Buddy.Available d.arena.store x.free

structure Retained (f : Format) (saved : Layout) (d : Disk) (x y : State) : Prop where
  trim : Trim d x y
  limit : Below f y.bitmap (saved.slots f)
  pages : ∀ r i, unused y.free r i ↔ unused x.free r i ∧ inside f saved r i
  live : ∀ n, Live d.arena.store n →
    let p := Pages.page n
    p.region < index saved ∨ p.region = index saved ∧ p.stop ≤ width f saved

-- No prefix predicate is supplied. The proof derives its exact end
-- from the layout read by rollback_growth, including a full final
-- region encoded by a zero tail.
def Law :=
  ∀ f current saved d x (y : State), Ready f current saved d x →
    (Cuts f current saved x.bitmap y.bitmap ↔ Calls f current saved x.bitmap y.bitmap) ∧
    (Cuts f current saved x.bitmap y.bitmap →
      Contents y.bitmap y.free → Retained f saved d x y)

end MVCC.SavedSpace
