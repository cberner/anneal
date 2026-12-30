-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEditSpec

namespace TreeEdit.Flush
open Spec PageLog TreeFlow SpliceRun Splice

-- The cursor's saved pages run from the leaf back to the root in
-- ascendPath. Exhibit the original children at each saved slot. The
-- two row lists exclude the focus and include every untouched sibling.
inductive Saved (c : Config) (s : Store) (height : Nat) (top : View) :
    Nat → View → List Frame → List Entry → List Entry → Prop where
  | root : Saved c s height top height top [] [] []
  | child (a : Frame) {h t fs earlier later} (l : List View) (v : View)
      (r : List View)
      (up : Saved c s height top (h + 1) t fs earlier later)
      (parent : t.root = a.p.parent)
      (slot : l.length = a.p.i)
      (links : (l ++ v :: r).map View.root = a.p.a.ps)
      (rows : t.rows = contents l ++ v.rows ++ contents r)
      (below : t.below = (l ++ v :: r).flatMap View.pages)
      (part : Partition c (l ++ v :: r) a.p.a.ks)
      (old : ∀ u, u ∈ l ++ v :: r → WellFormedTree c s h u)
      (routes : ∀ k j, a.routes k j = true ↔ k = j ∨ c.lt k j) :
      Saved c s height top h v (a :: fs)
        (earlier ++ contents l) (contents r ++ later)

structure Gap where
  earlier : List Entry
  left : List Entry
  run : List Entry
  right : List Entry
  later : List Entry

def Gap.original (g : Gap) := g.earlier ++ (g.left ++ g.right) ++ g.later
def Gap.buffer (g : Gap) := g.left ++ g.run ++ g.right
def Gap.result (g : Gap) := g.earlier ++ g.buffer ++ g.later

-- open_insert_run peeks forward and then back. At a leaf boundary
-- this picks the earlier leaf. An empty local prefix therefore puts
-- the gap at the beginning of the tree. The run must precede all
-- successors beyond the leaf, even if it crosses a stale separator.
-- Packing.Inputs checks the ordered buffer, including both neighbors
-- within the leaf. The cursor and comparison callbacks supply these
-- facts in addition to the storage and size contracts in Batch.Inputs.
def Cursor (b : Batch) (d : Directory) (s : Store) (g : Gap) :=
  g.run ≠ [] ∧ b.add = g.run.length ∧ b.entries = g.buffer ∧
  (g.left = [] → g.earlier = []) ∧
  (∀ x, x ∈ g.run → ∀ y, y ∈ g.later → b.c.lt x.1 y.1) ∧
  match b.source with
  | none => g.earlier = [] ∧ g.left = [] ∧ g.right = [] ∧ g.later = []
  | some o =>
    ∃ t v, Starts b.c d s o.frames.length t ∧
      t.root = o.root ∧ o.count = t.rows.length ∧
      v.root = o.leaf ∧ v.rows = g.left ++ g.right ∧
      Saved b.c s o.frames.length t 0 v o.frames g.earlier g.later

-- A redirect keeps the same height as a rebuild at the saved level.
-- Only the final loop can grow the height beyond the saved path.
noncomputable def growth (c : Config) (place : Supplies) :
    Nat → List Arm → Nat
  | 0, _ => 0
  | n + 1, xs =>
    if 1 < xs.length then growth c place n (Level.parents c xs (place n)) + 1
    else 0

noncomputable def height (b : Batch) :=
  b.below.length + growth b.c b.higher b.spine.nodes.length b.spine.nodes

-- Packing targets an order-zero page. Oversized singletons, a forced
-- split of the sparse final pair of chunks, minimum binary branches
-- and a repaired singleton branch tail can need larger allocations.
-- No minimum byte fill is claimed for every non-root page.
def Packed (b : Batch) :=
  FillBounds.LeafRun b.c b.entries ∧
  ∀ xs, 2 ≤ xs.length → FillBounds.BranchRun b.c xs

-- The final count fits in the header. It is bounded by the number
-- of distinct page starts and the 16-bit row count of each leaf.
-- Installed records the same root and count in the body_13 trace.
def Preserve (c : Config) (pick : Spec.Separator) : Prop :=
  ∀ (b : Batch) d s g, b.c = c → b.sep = pick → b.Inputs d s →
    Cursor b d s g → b.SupplyFits d →
    b.Audit ∧ Packed b ∧ g.original.length = b.count ∧
    g.result.length = b.count + b.add ∧ g.result.length < 2 ^ 56 ∧
    ∃ x, b.crown.nodes = [x] ∧ b.Installed x.p ∧
      Commit c d s b.log (b.removed ++ visited b.below) fun db =>
        Stored c (final d b.log) db (height b) x.p g.result

end TreeEdit.Flush
