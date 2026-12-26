-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics.TreeBorrows

namespace SharedTree
open Trusted.MirAst Trusted.MirSemantics

-- A shared receiver and the backing slice have distinct allocation
-- trees. Record only the set of tags in each. The root starts unique
-- and unprotected. Every reborrow in a reader is frozen.
abbrev Tags := Nat → Prop
def add (known : Tags) (fresh : Nat) : Tags :=
  fun n => known n ∨ n = fresh

structure Nodes (known : Tags) (tree : List MiriTopoNode) : Prop where
  roots : miriTreeHasMultipleRoots tree = false
  complete : ∀ t, known t → ∃ node, miriFindTopoNode? t tree = some node
  sound : ∀ n, n ∈ tree → known n.tag ∧
    (∀ p, n.parent = some p → known p) ∧ (∀ c, c ∈ n.children → known c)

def Entries (root : Nat) (known : Tags) (xs : List MiriTagEntry) : Prop :=
  ∀ t, known t → ∃ e, miriFindTagEntry? t xs = some e ∧
    (e.loc.perm = .frozen ∨ t = root ∧ e.loc.perm = .unique)

def Tiled (stop : Nat) : Nat → List MiriSegment → Prop
  | pos, [] => pos = stop
  | pos, s :: rest =>
    s.offset = pos ∧ 0 < s.size ∧ Tiled stop (pos + s.size) rest

structure Good (root size : Nat) (known : Tags) (a : MiriAllocTree) : Prop where
  origin : known root
  nodes : Nodes known a.tree
  tiles : Tiled size 0 a.segments
  entries : ∀ s, s ∈ a.segments → Entries root known s.entries

def Tracks (id root size : Nat) (known : Tags) (st : MiriTbState) : Prop :=
  ∃ a, miriFindAllocTree? id st.allocTrees = some a ∧
    a.allocId = id ∧ Good root size known a

def Same (id : Nat) (st next : MiriTbState) : Prop :=
  ∀ j, j ≠ id → miriFindAllocTree? j next.allocTrees =
    miriFindAllocTree? j st.allocTrees

def Free (id root : Nat) (st : MiriTbState) : Prop :=
  miriNatListMem root (miriProtectedTagsOnAlloc id st.frames) = false

def EventLaw : Prop :=
  ∀ known tree, Nodes known tree → ∀ t, known t → ∀ seg mode ev,
    ev ∈ miriTraverseSegmentEvents tree seg t .read mode → known ev.tag

def InsertLaw : Prop :=
  ∀ known tree, Nodes known tree → ∀ p n, known p → ¬ known n →
    miriFindTopoNode? n tree = none ∧
      Nodes (add known n) (miriInsertChildTopo tree p n)

def SegmentLaw : Prop :=
  ∀ root known tree, Nodes known tree → ∀ t, known t →
    ∀ prot, miriNatListMem root prot = false →
    ∀ mode seg, Entries root known seg.entries →
      ∃ next, miriPerformSegmentAccess tree prot t .read mode seg = .ok next ∧
        next.offset = seg.offset ∧ next.size = seg.size ∧
        Entries root known next.entries

def SplitLaw : Prop :=
  ∀ (P : List MiriTagEntry → Prop) stop pos segs, Tiled stop pos segs →
    (∀ s, s ∈ segs → P s.entries) → ∀ off len,
    let result := miriSplitSegmentsAt off len segs
    Tiled stop pos result ∧ ∀ s, s ∈ result → P s.entries

def RangeLaw : Prop :=
  ∀ id root size known st, Tracks id root size known st → Free id root st →
    ∀ t off len mode, known t → off + len ≤ size →
      ∃ next, miriPerformRangedAccess st id t off len .read mode = .ok next ∧
        Tracks id root size known next ∧ next.frames = st.frames ∧
        Same id st next

def BorrowLaw : Prop :=
  ∀ id root size known st, Tracks id root size known st → Free id root st →
    ∀ (mem : MemoryState) (a : Allocation), miriFindAllocation id mem.allocations =
      some a → a.live = true →
    ∀ fresh t off len, ¬ known fresh → known t → off + len ≤ size →
    ∀ frame mode implicitWrites, miriCheckFrameOpt frame st.frames = .ok () →
      miriModeMatchesProt mode (miriIsProtectedOpt frame) = true →
      miriShouldRetag .shared false mode {} = true →
      ∃ next, miriReborrowTagRanged mem st frame id fresh t .shared false
          mode implicitWrites {} off len = .ok (next, fresh) ∧
        Tracks id root size (add known fresh) next ∧
        next.frames = (miriRegisterProtectorOpt st frame id fresh).frames ∧
        Free id root next ∧ Same id st next

def ReleaseLaw : Prop :=
  ∀ id root size known st, Tracks id root size known st → Free id root st →
    ∀ t, known t → t ≠ root →
      ∃ next, miriReleaseOneProtector st id t = .ok next ∧
        Tracks id root size known next ∧ next.frames = st.frames ∧
        Same id st next

end SharedTree
