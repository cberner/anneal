-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterTree
import SharedRange
import SharedRelease
import SharedHeap
import SharedRules

namespace WriterTree
open Trusted.MirSemantics

theorem Shape.activeLive {p tree} (h : Shape p tree) {t : Nat}
    (ok : p.active t) : p.live t := by
  cases ok with
  | inl eq => exact .inl (eq.symm ▸ h.tip)
  | inr reader => exact .inr reader

theorem ranged (step : SegmentLaw) : RangeLaw := by
  intro id size p st tracked safe t k mode off len access bound
  let ⟨a, found, _, good⟩ := tracked
  have live := access.start.elim good.shape.activeLive (fun h => Or.inl h.2)
  have node := good.shape.nodes.complete t (good.shape.known t live)
  let ⟨next, run, ⟨out, same, tiles, entries⟩, frames, rest⟩ :=
    SharedRange.access (P := Entries p) found node good.tiles good.entries
      bound (step p _ good.shape t k mode access _ safe)
  exact ⟨next, run, ⟨_, same, rfl, good.shape, tiles, entries⟩, frames, rest⟩

-- An accessed unique tag releases with a write. A reserved writer
-- and a shared reader both release with a read. Children of a released
-- writer can still be live because the release skips those children.
theorem release (step : SegmentLaw) : ReleaseLaw := by
  intro id size p st tracked safe tag ht writers
  let ⟨a, found, _, good⟩ := tracked
  have seen := good.shape.known tag ht
  let ⟨_, node⟩ := good.shape.nodes.complete tag seen
  rw [miriReleaseOneProtector, found]
  dsimp only
  rw [node]
  dsimp only
  cases folded : a.segments.foldl _
      (([], none) : List MiriSegment × Option MiriTbError) with
  | mk out err =>
    refine (SharedRelease.fold_segments (P := Entries p) folded good.tiles
      good.entries ?_).elim ?_
    · intro s entries pre
      let ⟨e, lookup, mutable, frozen⟩ := entries tag seen
      have access : ∃ k, miriAssociatedAccess e.loc.perm = some k ∧
          Access p tag k .skipChildrenOfAccessed := by
        cases ht with
        | inl w =>
          have start : p.active tag ∨
              MiriVisitMode.skipChildrenOfAccessed = .skipChildrenOfAccessed ∧
              p.writer tag := .inr ⟨rfl, w⟩
          cases mutable w with
          | inl eq =>
            rw [eq]
            exact ⟨.write, rfl, start, fun _ => ⟨w, writers w⟩⟩
          | inr eq =>
            rw [eq]
            exact ⟨.read, rfl, start, fun h => nomatch h⟩
        | inr r =>
          rw [frozen r]
          exact ⟨.read, rfl, .inl (.inr r), fun h => nomatch h⟩
      let ⟨k, kind, legal⟩ := access
      dsimp only
      rw [lookup]
      dsimp only
      rw [kind]
      dsimp only
      cases e.loc.accessed with
      | false => exact ⟨s, rfl, rfl, rfl, entries⟩
      | true =>
        let ⟨next, run, kept⟩ := step p _ good.shape tag k _ legal _ safe s entries
        rw [run]
        exact ⟨next, rfl, kept⟩
    · intro next hnext
      rw [hnext.1]
      let a' : MiriAllocTree := ⟨id, a.tree, next⟩
      refine ⟨⟨st.frames, miriReplaceAllocTree a' st.allocTrees⟩, rfl,
        ⟨a', SharedRelease.find_replaced found a' rfl, rfl,
          good.shape, hnext.2.1, hnext.2.2⟩, rfl, ?_⟩
      intro j hj
      exact Anneal.MirWp.miriFindAllocTree?_miriReplaceAllocTree_ne j a'
        st.allocTrees (Bool.eq_false_iff.mpr
          (fun eq => hj (Nat.eq_of_beq_eq_true eq).symm))

end WriterTree

namespace WriterHeap
open Trusted.MirAst Trusted.MirSemantics WriterTree
open SharedHeap (Found Short)
open SharedTree (Same)

-- The interpreter keeps a concrete tree for each allocation. A path
-- records which tags subsequent steps can still use in that tree.
structure Heap where
  tree : MiriTbState
  frame : Nat
  next : Nat
  path : Nat → Path

def Heap.apply (x : Heap) (s : StateTb) : StateTb :=
  {s with tbState := x.tree, nextFrameId := x.frame, nextTag := x.next}

def Heap.set (x : Heap) (id : Nat) (p : Path) : Nat → Path :=
  fun j => if Nat.beq j id then p else x.path j

def Protects (fs : List MiriFrameProtectors) (id t : Nat) :=
  ∃ f, f ∈ fs ∧ (id, t) ∈ f.protectedTags

structure Valid (m : MemoryState) (x : Heap) : Prop where
  frames : Short x.tree.frames x.frame
  bound : ∀ id size, Found m id size → ∀ t, (x.path id).seen t → t < x.next
  tracks : ∀ id size, Found m id size → Tracks id size (x.path id) x.tree
  locks : ∀ id t, Protects x.tree.frames id t →
    (∃ size, Found m id size) ∧ (x.path id).live t

-- Forgetting a branch must preserve every tag still protected by a
-- call. Later writes may invalidate other nodes on that allocation.
def Exclusive (x : Heap) (id t : Nat) :=
  (x.path id).writer t ∧ ∀ u, Protects x.tree.frames id u →
    (x.path id).writer u ∧ u ≤ t

def Fresh (x : Heap) (id : Nat) :=
  miriFindAllocTree? id x.tree.allocTrees = none

-- Shared steps preserve access through every prior live reference.
-- A mutable reborrow can advance the tip and discard the readers of
-- that allocation. A later cut can restore a previous writer.
structure Preserves (x y : Heap) : Prop where
  stack : y.tree.frames = x.tree.frames
  frames : x.frame ≤ y.frame
  tip : ∀ id, (y.path id).tip = (x.path id).tip
  writer : ∀ id t, (x.path id).writer t → (y.path id).writer t
  reader : ∀ id t, (x.path id).reader t → (y.path id).reader t
  fresh : ∀ id, Fresh x id → Fresh y id

structure Rules : Prop where
  ranged : RangeLaw
  borrow : BorrowLaw
  release : ReleaseLaw
  cut : ∀ {id size p st t}, Tracks id size p st → p.writer t →
    Tracks id size (p.cut t) st

variable {m : MemoryState} {x y z : Heap} {id t : Nat}

theorem Preserves.refl (x : Heap) : Preserves x x :=
  ⟨rfl, Nat.le_refl _, fun _ => rfl, fun _ _ a => a, fun _ _ a => a,
    fun _ a => a⟩

theorem Preserves.trans (a : Preserves x y) (b : Preserves y z) :
    Preserves x z :=
  ⟨b.stack.trans a.stack, Nat.le_trans a.frames b.frames,
    fun i => (b.tip i).trans (a.tip i),
    fun i t h => b.writer i t (a.writer i t h),
    fun i t h => b.reader i t (a.reader i t h),
    fun i h => b.fresh i (a.fresh i h)⟩

theorem Preserves.keep (a : Preserves x y) (h : (x.path id).active t) :
    (y.path id).active t :=
  h.elim (fun e => .inl (e.trans (a.tip id).symm))
    (fun r => .inr (a.reader id t r))

theorem Valid.protected (h : Valid m x) (i : Nat) :
    Protected i (x.path i) x.tree := by
  intro t _ hp
  have mem : ∀ ts : List Nat, miriNatListMem t ts = true → t ∈ ts := by
    intro ts
    unfold miriNatListMem
    refine List.foldlRecOn (motive := fun b => b = true → t ∈ ts)
      ts _ (fun e => nomatch e) ?_
    intro b ih v hv eq
    cases b with
    | true => exact ih rfl
    | false =>
      have same : Nat.beq t v = true := eq
      exact (Nat.eq_of_beq_eq_true same).symm ▸ hv
  apply (h.locks i t ?_).2
  have present := mem _ hp
  unfold miriProtectedTagsOnAlloc at present
  revert present
  refine List.foldlRecOn (motive := fun ts : List Nat =>
      t ∈ ts → Protects x.tree.frames i t)
    x.tree.frames _ (fun e => nomatch e) ?_
  intro acc ih f hf
  refine List.foldlRecOn (motive := fun ts : List Nat =>
      t ∈ ts → Protects x.tree.frames i t)
    f.protectedTags _ ih ?_
  intro tags keep pair tagged
  cases eq : Nat.beq pair.1 i with
  | false => exact keep
  | true =>
    intro ht
    cases List.mem_append.mp ht with
    | inl first => exact keep first
    | inr last =>
      refine ⟨f, hf, ?_⟩
      rw [← Nat.eq_of_beq_eq_true eq, List.mem_singleton.mp last]
      exact tagged

theorem set_here (x : Heap) (id : Nat) (p : Path) :
    x.set id p id = p := by
  rw [Heap.set, Nat.beq_refl]
  rfl

theorem set_away (x : Heap) (p : Path) {i j : Nat} (ne : i ≠ j) :
    x.set i p j = x.path j := by
  have no : Nat.beq j i = false :=
    Bool.eq_false_iff.mpr fun h => ne (Nat.eq_of_beq_eq_true h).symm
  rw [Heap.set, no]
  rfl

end WriterHeap
