-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadFrame

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Grows

variable {s u z : StateTb} {id key : Nat} {a : Allocation} {trees : List MiriAllocTree}
    {lay : LayoutData} {ty : MirTy} {v : Val} {t : TbTagVal} {bs : List AllocByte}

theorem refl (s : StateTb) : Grows s s := ⟨fun h => h,fun h => h,fun _ _ => rfl,fun h => h⟩

theorem trans (h : Grows s u) (k : Grows u z) : Grows s z :=
  ⟨fun f => k.find (h.find f),fun tag => k.tags (h.tags tag),
    fun f off => (k.stored (h.find f) off).trans (h.stored f off),fun r => k.roots (h.roots r)⟩

theorem ofPreserve (h : Preserve s u) : Grows s u :=
  ⟨fun f => by rw [h.mem,f],h.tags,fun _ _ => by rw [h.stored],fun r => r.keep h⟩

private theorem lookup_filter (off : Nat) (p : MemPtrTag → Bool)
    (h : ∀ x : MemPtrTag, x.allocId = id → p x = true) (xs : List MemPtrTag) :
    tbLookupMemTag id off (xs.filter p) = tbLookupMemTag id off xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter]
    cases eq : p x with
    | true =>
      change tbLookupMemTag id off (x :: xs.filter p) = _
      simp only [tbLookupMemTag,ih]
    | false =>
      have ne : x.allocId ≠ id := by
        intro same
        rw [h x same] at eq
        cases eq
      change tbLookupMemTag id off (xs.filter p) = _
      rw [ih,tbLookupMemTag,no_beq ne]
      rfl

private theorem different {xs : List Allocation}
    (free : findAllocation key xs = none) (found : findAllocation id xs = some a) : id ≠ key := by
  intro eq
  rw [eq,free] at found
  cases found

/-- Promotion preserves all reachable allocation and pointer tags. -/
theorem pack (free : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (record : ∀ id off, id ≠ s.mem.nextAllocId → ∀ tags,
      tbLookupMemTag id off (tbRecordValTags s.mem.nextAllocId 0 ty v t tags) =
        tbLookupMemTag id off tags) :
    Grows s (Promotion.packed s lay ty v t bs) := by
  constructor
  · intro i a found
    exact (FrameFor.pack (different free found)).memory.trans found
  · intro i r child tag
    let ⟨_,_,_,found,_⟩ := tag
    exact tag.frame (FrameFor.pack (different free found))
  · intro i a found off
    have ne := different free found
    dsimp only [Promotion.packed]
    rw [record i off ne]
    apply lookup_filter
    intro x eq
    rw [eq,no_beq ne]
    rfl
  · intro i r origin
    let ⟨_,_,_,found,_⟩ := origin.tag
    exact origin.frame (FrameFor.pack (different free found))

/-- Retiring a slot allocated after this caller's snapshot keeps every
allocation and tag in that snapshot, including independent root loans. -/
theorem retire (g : Grows s u) (gone : findAllocation id s.mem.allocations = none)
    (find : findAllocation id u.mem.allocations = some a)
    (other : ∀ i, i ≠ id → miriFindAllocTree? i trees = miriFindAllocTree? i u.tbState.allocTrees) :
    Grows s (ReadState.retire u id a trees) := by
  constructor
  · intro i b found
    exact (FrameFor.retire find other (different gone found)).memory.trans (g.find found)
  · intro i r child tag
    let ⟨_,_,_,found,_⟩ := tag
    exact (g.tags tag).frame (FrameFor.retire find other (different gone found))
  · intro i b found off
    refine Eq.trans ?_ (g.stored found off)
    dsimp only [ReadState.retire]
    apply lookup_filter
    intro x eq
    rw [eq,no_beq (different gone found)]
    rfl
  · intro i r origin
    let ⟨_,_,_,found,_⟩ := origin.tag
    exact (g.roots origin).frame (FrameFor.retire find other (different gone found))

end Grows
end Search
