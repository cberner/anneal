-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocRun
import MarkFrames

namespace MVCC.RecycleRun
open AllocCells DeviceCall Pages
open Buddy (address stop)

-- BuddyAllocator::free returns the order after coalescing. The
-- region hint uses this order. The two storage calls must still use
-- the original allocation, including its original page order.
def service (merged : Nat) (s : State) (i : Nat) : String → List Cell → Option State
  | "tree_store::page_store::base::PageTracker::remove", [.tracker, .page p] =>
    some ((s.put i .plain).note (.untrack p))
  | "tree_store::page_store::page_manager::InMemoryState::get_region_mut",
      [.lock, .number j] => some (s.put i (.region j))
  | "tree_store::page_store::buddy_allocator::BuddyAllocator::free",
      [.region j, .number n, .number k] =>
    some ((s.put i (.number merged)).note (.free j n k))
  | "tree_store::page_store::page_manager::InMemoryState::get_region_tracker_mut",
      [.lock] => some (s.put i .hints)
  | "tree_store::page_store::region::RegionTracker::mark_free",
      [.hints, .number k, .number j] => some ((s.put i .plain).note (.mark j k))
  | "tree_store::page_store::cached_file::PagedCachedFile::invalidate_cache",
      [.storage, .number a, .number n] => some ((s.put i .plain).note (.invalidate a n))
  | "tree_store::page_store::cached_file::PagedCachedFile::cancel_pending_write",
      [.storage, .number a, .number n] => some ((s.put i .plain).note (.cancel a n))
  | name, args => AllocRun.service s i name args

def effects (g : Geometry) (p merged : Nat) : List Effect :=
  let q := page p
  let a := address g.layout q
  let n := capacity g.size p
  [.unlock, .cancel a n, .invalidate a n, .address p g.layout, .mark q.region merged,
    .free q.region q.index q.order, .untrack p]

def request (g : Geometry) (p merged : Nat) : Request State :=
  ⟨MirEvidenceBuddyMir.body_releaseHelper, BuddyMir.releaseHelper, device (service merged),
    start (.memory g) (.page p) .tracker [], [], fun s => s.effects = effects g p merged ∧ s.due⟩

structure Fits (g : Geometry) (p : Nat) : Prop where
  valid : (page p).valid
  fits : Buddy.Fits g.layout (page p)
  limit : stop g.layout (page p) < SpanRun.word

structure Checked (g : Geometry) (p merged : Nat) : Prop where
  helper : Valid (request g p merged)
  range : SpanRun.Checked g.layout p
  count : capacity g.size p < SpanRun.word
  separate : ∀ q, Buddy.Fits g.layout (page q) → Separate p q →
    Buddy.Apart g.layout (page p) (page q)

def Law := ∀ g p, Fits g p → ∀ merged, Checked g p merged

end MVCC.RecycleRun
