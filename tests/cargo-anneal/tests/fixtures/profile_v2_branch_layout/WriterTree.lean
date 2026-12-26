-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedTree

namespace WriterTree
open SharedTree Trusted.MirAst Trusted.MirSemantics

-- Each allocation has one path of usable mutable references. All shared
-- reads descend from its tip. Other nodes remain in the concrete tree
-- after a write, but no later operation uses them to access the bytes.
structure Path where
  seen : Tags
  writer : Tags
  reader : Tags
  tip : Nat

def Path.live (p : Path) (t : Nat) := p.writer t ∨ p.reader t
def Path.active (p : Path) (t : Nat) := t = p.tip ∨ p.reader t

def Path.share (p : Path) (n : Nat) : Path :=
  {p with seen := add p.seen n, reader := add p.reader n}

def Path.push (p : Path) (n : Nat) : Path :=
  ⟨add p.seen n, add p.writer n, fun _ => False, n⟩

def Path.cut (p : Path) (t : Nat) : Path :=
  ⟨p.seen, fun u => p.writer u ∧ u ≤ t, fun _ => False, t⟩

structure Shape (p : Path) (tree : List MiriTopoNode) : Prop where
  nodes : Nodes p.seen tree
  tip : p.writer p.tip
  separate : ∀ t, p.writer t → ¬ p.reader t
  known : ∀ t, p.live t → p.seen t
  last : ∀ t, p.writer t → t ≤ p.tip
  parent : ∀ n, n ∈ tree → ∀ a, n.parent = some a →
    (p.reader n.tag → p.active a) ∧
    (p.writer n.tag → p.writer a ∧ a < n.tag ∧
      ∀ m, m ∈ tree → m.tag = a → ∀ c, c ∈ m.children → p.writer c → c = n.tag)
  child : ∀ n, n ∈ tree → ∀ c, c ∈ n.children → p.writer c →
    p.writer n.tag ∧ n.tag < c

def Writable (x : MiriPerm) := x = .unique ∨ x = .reservedFrz false

def Entries (p : Path) (xs : List MiriTagEntry) :=
  ∀ t, p.seen t → ∃ e, miriFindTagEntry? t xs = some e ∧
    (p.writer t → Writable e.loc.perm) ∧ (p.reader t → e.loc.perm = .frozen)

def Safe (p : Path) (prot : List Nat) :=
  ∀ t, p.seen t → miriNatListMem t prot = true → p.live t

structure Access (p : Path) (t : Nat) (k : MiriAccessKind)
    (mode : MiriVisitMode) : Prop where
  start : p.active t ∨ mode = .skipChildrenOfAccessed ∧ p.writer t
  write : k = .write → p.writer t ∧ ∀ u, ¬ p.reader u

def Allowed (p : Path) (k : MiriAccessKind) (ev : MiriTraversalEvent) : Prop :=
  p.seen ev.tag ∧
  (ev.rel = .localAccess → p.live ev.tag ∧ (k = .write → p.writer ev.tag)) ∧
  (ev.rel = .foreignAccess → ¬ p.writer ev.tag)

def EventLaw : Prop :=
  ∀ p tree, Shape p tree → ∀ t k mode, Access p t k mode → ∀ seg ev,
    ev ∈ miriTraverseSegmentEvents tree seg t k mode → Allowed p k ev

def InsertLaw : Prop :=
  ∀ p tree, Shape p tree → ∀ parent n, p.active parent → ¬ p.seen n →
    miriFindTopoNode? n tree = none ∧
    Shape (p.share n) (miriInsertChildTopo tree parent n) ∧
    (parent = p.tip → p.tip < n →
      Shape (p.push n) (miriInsertChildTopo tree parent n))

def SegmentLaw : Prop :=
  ∀ p tree, Shape p tree → ∀ t k mode, Access p t k mode →
    ∀ prot, Safe p prot → ∀ seg, Entries p seg.entries →
      ∃ next, miriPerformSegmentAccess tree prot t k mode seg = .ok next ∧
        next.offset = seg.offset ∧ next.size = seg.size ∧
        Entries p next.entries

structure Good (p : Path) (size : Nat) (a : MiriAllocTree) : Prop where
  shape : Shape p a.tree
  tiles : Tiled size 0 a.segments
  entries : ∀ s, s ∈ a.segments → Entries p s.entries

def Tracks (id size : Nat) (p : Path) (st : MiriTbState) : Prop :=
  ∃ a, miriFindAllocTree? id st.allocTrees = some a ∧
    a.allocId = id ∧ Good p size a

def Protected (id : Nat) (p : Path) (st : MiriTbState) :=
  Safe p (miriProtectedTagsOnAlloc id st.frames)

def RangeLaw : Prop :=
  ∀ id size p st, Tracks id size p st → Protected id p st →
    ∀ t k mode off len, Access p t k mode → off + len ≤ size →
      ∃ next, miriPerformRangedAccess st id t off len k mode = .ok next ∧
        Tracks id size p next ∧ next.frames = st.frames ∧ Same id st next

-- Only a mutable tip may introduce a new writer. Before such a
-- reborrow, discard the old reader set by cutting back to that tip.
def Kind (p : Path) (t : Nat) (kind : MiriRefKind) :=
  (kind = .shared ∧ p.active t) ∨
  (kind = .mutable ∧ t = p.tip ∧ ∀ u, ¬ p.reader u)

def Path.fork (p : Path) (n : Nat) (kind : MiriRefKind) :=
  match kind with
  | .mutable => p.push n
  | .shared => p.share n

def BorrowLaw : Prop :=
  ∀ id size p st, Tracks id size p st → Protected id p st →
    ∀ (mem : MemoryState) (a : Allocation), miriFindAllocation id mem.allocations =
      some a → a.live = true →
    ∀ fresh t kind off len, Kind p t kind →
    (kind = .mutable → a.mutability = .mut) →
    ¬ p.seen fresh → p.tip < fresh → off + len ≤ size →
    ∀ frame mode implicitWrites, miriCheckFrameOpt frame st.frames = .ok () →
      miriModeMatchesProt mode (miriIsProtectedOpt frame) = true →
      miriShouldRetag kind false mode {} = true →
      ∃ next, miriReborrowTagRanged mem st frame id fresh t kind false
          mode implicitWrites {} off len = .ok (next, fresh) ∧
        Tracks id size (p.fork fresh kind) next ∧
        next.frames = (miriRegisterProtectorOpt st frame id fresh).frames ∧
        Same id st next

def ReleaseLaw : Prop :=
  ∀ id size p st, Tracks id size p st → Protected id p st →
    ∀ t, p.live t → (p.writer t → ∀ u, ¬ p.reader u) →
      ∃ next, miriReleaseOneProtector st id t = .ok next ∧
        Tracks id size p next ∧ next.frames = st.frames ∧ Same id st next

end WriterTree
