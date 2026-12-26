-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawContext
import SharedSeed
import WriterEntry

namespace RawState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext
open WriterEntry (byte slice)
open SharedEntry (seed)

abbrev lastId : Option Bytes → Nat
  | none => 2
  | some _ => 3

abbrev receiverTag (e : Option Bytes) := lastId e + 1

def locks : Option Bytes → List (Nat × Nat)
  | none => [(2, 3)]
  | some _ => [(2, 4), (3, 5)]

-- Under the entry frame, the only protected allocations are the
-- receiver and the optional key. Page reborrows need no protectors
-- after their calls return.
structure Saved (e : Option Bytes) (x : Heap) : Prop where
  frames : x.tree.frames = [⟨1, locks e⟩]
  builder : (x.path 2).tip = receiverTag e
  pageRoot : (x.path 1).writer 2
  key : ∀ a, e = some a → (x.path 3).reader 5

-- Keep the original caller memory and exact order of live allocations.
-- A retired stack temporary leaves a dead allocation in memory.
structure Image (d : Data) (e : Option Bytes) (page : Bytes)
    (bs : List AllocByte) (s : StateTb) (locals : List Allocation) : Prop where
  caller : s.callerMem = caller d.page d.original e
  allocs : ∃ retired, (∀ a, a ∈ retired → a.live = false) ∧
    s.mem.allocations = (RawInput.caller page bs e).allocations ++ (retired ++ locals)

structure Running (d : Data) (e : Option Bytes) (page : Bytes)
    (s : StateTb) (x : Heap) (locals : List Allocation := []) : Prop
    extends Image d e page d.bs s locals, Saved e x where
  stored : RawShape.Stored d.kind d.page d.bs
  length : page.length = d.page.length
  tags : s.memTags = [⟨2, d.kind.offset, 2⟩]
  next : lastId e < s.mem.nextAllocId
  free : ∀ i, s.mem.nextAllocId ≤ i →
    findAllocation i s.mem.allocations = none
  fresh : ∀ i, s.mem.nextAllocId ≤ i → Fresh x i
  valid : Valid s.mem x

variable {d : Data} {e : Option Bytes} {a : Bytes} {page : Bytes}
  {bs : List AllocByte} {s : StateTb} {x y : Heap} {locals : List Allocation}

theorem Saved.extend (h : Saved e x) (g : Preserves x y) : Saved e y :=
  ⟨g.stack.trans h.frames, (g.tip _).trans h.builder, g.writer 1 2 h.pageRoot,
    fun a he => g.reader _ _ (h.key a he)⟩

theorem Running.extend (h : Running d e page s x locals) (ok : Valid s.mem y)
    (g : Preserves x y) : Running d e page s y locals :=
  { h with
    toSaved := h.toSaved.extend g
    valid := ok
    fresh := fun i hi => g.fresh i (h.fresh i hi) }

theorem Image.receiver (h : Image d e page bs s locals) :
    findAllocation 2 s.mem.allocations = some ⟨2, 3, .mut, bs, true⟩ := by
  let ⟨_, _, allocs⟩ := h.allocs
  rw [allocs]
  rfl

theorem Image.backing (h : Image d e page bs s locals) :
    findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩ := by
  let ⟨_, _, allocs⟩ := h.allocs
  rw [allocs]
  rfl

theorem Image.keyAlloc (h : Image d (some a) page bs s locals) :
    findAllocation 3 s.mem.allocations =
      some ⟨3, 0, .shared, storage a, true⟩ := by
  let ⟨_, _, allocs⟩ := h.allocs
  rw [allocs]
  rfl

theorem Running.ready (h : Running d e page s x locals) : Ready d s :=
  ⟨h.stored, h.receiver, by rw [h.tags]; cases d.kind <;> rfl⟩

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
  cases e with
  | none =>
    cases List.mem_singleton.mp pair
    exact apart 2 (by decide) (Nat.le_refl _) rfl
  | some a =>
    change (id, t) ∈ [(2, 4), (3, 5)] at pair
    cases pair with
    | head => exact apart 2 (by decide) (show 2 ≤ 3 by decide) rfl
    | tail _ rest =>
      cases List.mem_singleton.mp rest
      exact apart 3 (by decide) (Nat.le_refl _) rfl

theorem Saved.pageExclusive (h : Saved e x) : Exclusive x 1 2 :=
  ⟨h.pageRoot, fun u lock => False.elim (h.unlocked (.inl rfl) u lock)⟩

theorem Running.live (h : Running d e page s x locals)
    (tip : (x.path 1).tip = 2) : Live s x (receiverTag e) :=
  ⟨h.valid, .inl h.builder.symm, .inl tip.symm⟩

theorem Saved.exclusive {size : Nat} (h : Saved e x) (ok : Valid s.mem x)
    (found : Found s.mem 2 size) : Exclusive x 2 (receiverTag e) := by
  let ⟨_, shape⟩ := ok.shape found
  have w : (x.path 2).writer (receiverTag e) := h.builder ▸ shape.tip
  refine ⟨w, ?_⟩
  intro t lock
  rw [h.frames] at lock
  let ⟨f, mem, pair⟩ := lock
  rw [List.mem_singleton.mp mem] at pair
  have same : t = receiverTag e := by
    cases e with
    | none => exact congrArg Prod.snd (List.mem_singleton.mp pair)
    | some a =>
      change (2, t) ∈ [(2, 4), (3, 5)] at pair
      cases pair with
      | head => rfl
      | tail _ rest =>
        cases List.mem_singleton.mp rest
  rw [same]
  exact ⟨w, Nat.le_refl _⟩

theorem Running.resetPage (h : Running d e page s x locals) :
    Running d e page s (x.trim 1 2) locals ∧ ((x.trim 1 2).path 1).tip = 2 := by
  have saved : Saved e (x.trim 1 2) := by
    refine ⟨h.frames, ?_, ?_, ?_⟩
    · rw [trim_away _ (show 1 ≠ 2 by decide)]
      exact h.builder
    · rw [trim_at]
      exact ⟨h.pageRoot, Nat.le_refl _⟩
    · rw [trim_away _ (show 1 ≠ 3 by decide)]
      exact h.key
  exact ⟨{ h with
      toSaved := saved
      valid := cut rules h.valid h.pageAlloc h.pageExclusive },
    by rw [trim_at]; rfl⟩

end RawState
