-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditContext
import SharedSeed
import WriterEntry

namespace EditState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext
open WriterEntry (byte slice)
open SharedEntry (seed)

abbrev lastId : Sources → Nat
  | .none => 2
  | .one _ => 3
  | .two .. => 4

abbrev receiverTag (e : Sources) := lastId e + 1

def locks : Sources → List (Nat × Nat)
  | .none => [(2, 3)]
  | .one _ => [(2, 4), (3, 5)]
  | .two .. => [(2, 5), (3, 6), (4, 7)]

-- The entry frame protects the receiver and each shared argument.
-- The page remains available to the nested slice operations.
structure Saved (e : Sources) (x : Heap) : Prop where
  frames : x.tree.frames = [⟨1, locks e⟩]
  builder : (x.path 2).tip = receiverTag e
  pageRoot : (x.path 1).writer 2
  shared : ∀ i, 2 < i → i ≤ lastId e →
    (x.path i).reader (lastId e + (i - 1))

-- A stack copy of an accessor can carry a pointer into the page. Its
-- tag belongs to the local allocation and survives unrelated writes.
structure Tagged (s : StateTb) : Prop where
  page : tbLookupMemTag 2 32 s.memTags = some 2
  below : ∀ p, p ∈ s.memTags → 1 < p.allocId ∧ p.allocId < s.mem.nextAllocId

structure Image (d : Data) (e : Sources) (page : Bytes) (s : StateTb)
    (locals : List Allocation) : Prop where
  caller : s.callerMem = EditInput.caller d.page d.bs e
  allocs : ∃ retired, (∀ a, a ∈ retired → a.live = false) ∧
    s.mem.allocations =
      (EditInput.caller page d.bs e).allocations ++ (retired ++ locals)

structure Running (d : Data) (e : Sources) (page : Bytes)
    (s : StateTb) (x : Heap) (locals : List Allocation := []) : Prop
    extends Image d e page s locals, Saved e x where
  stored : EditShape.Stored d.kw d.vw d.page d.bs
  length : page.length = d.page.length
  tags : Tagged s
  next : lastId e < s.mem.nextAllocId
  free : ∀ i, s.mem.nextAllocId ≤ i →
    findAllocation i s.mem.allocations = none
  fresh : ∀ i, s.mem.nextAllocId ≤ i → Fresh x i
  valid : Valid s.mem x

variable {d : Data} {e : Sources} {page : Bytes} {s : StateTb} {x y : Heap}
  {locals : List Allocation}

theorem Saved.extend (h : Saved e x) (g : Preserves x y) : Saved e y :=
  ⟨g.stack.trans h.frames, (g.tip _).trans h.builder, g.writer 1 2 h.pageRoot,
    fun i lo hi => g.reader _ _ (h.shared i lo hi)⟩

theorem Running.extend (h : Running d e page s x locals) (ok : Valid s.mem y)
    (g : Preserves x y) : Running d e page s y locals :=
  { h with
    toSaved := h.toSaved.extend g
    valid := ok
    fresh := fun i hi => g.fresh i (h.fresh i hi) }

theorem Image.receiver (h : Image d e page s locals) :
    findAllocation 2 s.mem.allocations = some ⟨2, 3, .mut, d.bs, true⟩ := by
  let ⟨_, _, allocs⟩ := h.allocs
  rw [allocs]
  rfl

theorem Image.backing (h : Image d e page s locals) :
    findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩ := by
  let ⟨_, _, allocs⟩ := h.allocs
  rw [allocs]
  rfl

theorem Running.ready (h : Running d e page s x locals) : Ready d s :=
  ⟨h.stored, h.receiver, h.tags.page⟩

theorem Running.pageAlloc (h : Running d e page s x locals) :
    Found s.mem 1 page.length :=
  ⟨_, (CountRoots.miriFindAllocation_eq 1 _).trans h.backing, rfl,
    List.length_map _⟩

theorem Saved.unlocked (h : Saved e x) {id : Nat}
    (outside : id = 1 ∨ lastId e < id) (t : Nat) :
    ¬ Protects x.tree.frames id t := by
  rw [h.frames]
  intro lock
  let ⟨f, mem, pair⟩ := lock
  rw [List.mem_singleton.mp mem] at pair
  have apart (i : Nat) (gt : 1 < i) (le : i ≤ lastId e) : id ≠ i := by
    intro eq
    subst id
    cases outside with
    | inl one => exact (Nat.ne_of_gt gt) one
    | inr big => exact Nat.not_lt_of_ge le big
  cases e <;>
    simp only [locks, List.mem_cons, List.not_mem_nil, or_false] at pair
  · exact apart 2 (by decide) (by dsimp only [lastId]; decide) (congrArg Prod.fst pair)
  · cases pair with
    | inl p => exact apart 2 (by decide) (by dsimp only [lastId]; decide) (congrArg Prod.fst p)
    | inr p => exact apart 3 (by decide) (by dsimp only [lastId]; decide) (congrArg Prod.fst p)
  · cases pair with
    | inl p => exact apart 2 (by decide) (by dsimp only [lastId]; decide) (congrArg Prod.fst p)
    | inr p =>
      cases p with
      | inl q => exact apart 3 (by decide) (by dsimp only [lastId]; decide) (congrArg Prod.fst q)
      | inr q => exact apart 4 (by decide) (by dsimp only [lastId]; decide) (congrArg Prod.fst q)

theorem Saved.pageExclusive (h : Saved e x) : Exclusive x 1 2 :=
  ⟨h.pageRoot, fun u lock => False.elim (h.unlocked (.inl rfl) u lock)⟩

theorem Running.live (h : Running d e page s x locals)
    (tip : (x.path 1).tip = 2) : Live s x (receiverTag e) :=
  ⟨h.valid, .inl h.builder.symm, .inl tip.symm⟩

theorem Running.resetPage (h : Running d e page s x locals) :
    Running d e page s (x.trim 1 2) locals ∧ ((x.trim 1 2).path 1).tip = 2 := by
  have saved : Saved e (x.trim 1 2) := by
    refine ⟨h.frames, ?_, ?_, ?_⟩
    · rw [trim_away _ (show 1 ≠ 2 by decide)]
      exact h.builder
    · rw [trim_at]
      exact ⟨h.pageRoot, Nat.le_refl _⟩
    · intro i lo hi
      rw [trim_away _ (Nat.ne_of_lt (Nat.lt_trans (by decide) lo))]
      exact h.shared i lo hi
  exact ⟨{ h with
      toSaved := saved
      valid := cut rules h.valid h.pageAlloc h.pageExclusive },
    by rw [trim_at]; rfl⟩

end EditState
