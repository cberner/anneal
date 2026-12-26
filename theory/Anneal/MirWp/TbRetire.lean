-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbRootCover
public import Anneal.MirWp.TbReadTransfer

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


/-- The allocation's original tag is still the unique root. Preserving
known tags alone would not distinguish a new ancestor from a child. -/
structure Rooted (s : StateTb) (id r : Nat) : Prop where
  tag : Tag s id r
  root : tbLookupRootTag id s.allocRootTags = some r
  origin : ∃ a tree, findAllocation id s.mem.allocations = some a ∧
    Live s.tbState id r a.bytes.length tree

variable {s u : StateTb} {id r : Nat} {a : Allocation}

theorem Rooted.keep (h : Rooted s id r) (pres : Preserve s u) : Rooted u id r := by
  let ⟨a,tree,found,live⟩ := h.origin
  let ⟨ys,ok⟩ := pres.origins found live
  exact ⟨pres.tags h.tag,by rw [pres.roots,h.root],a,ys,by rw [pres.mem,found],ok⟩

theorem Rooted.fresh (h : Rooted s id r) (t : Nat) (child : Tag s id t true) : t ≠ r := by
  let ⟨a,_,found,live⟩ := h.origin
  let ⟨b,q,_,seen,_,ok,_,_,notRoot⟩ := child
  rw [found] at seen
  cases seen
  rw [(agree live ok).1]
  exact notRoot rfl

noncomputable def retire (s : StateTb) (id : Nat) (a : Allocation)
    (trees : List MiriAllocTree) : StateTb :=
  { s with
    tbState := {s.tbState with allocTrees := trees}
    mem := {s.mem with allocations := replaceAllocation {a with live := false} s.mem.allocations}
    memTags := tbClearAllocTags id s.memTags }

private theorem quiet (segs : List MiriSegment) :
    (segs.any fun seg => seg.entries.any fun e =>
      e.loc.accessed && [].any (Nat.beq e.tag) &&
        match e.loc.perm with | .cell => false | _ => true) = false := by
  have no (es : List MiriTagEntry) : (es.any fun e =>
      e.loc.accessed && [].any (Nat.beq e.tag) &&
        match e.loc.perm with | .cell => false | _ => true) = false := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.any]
      cases e.loc.accessed <;> exact ih
  induction segs with
  | nil => rfl
  | cons seg rest ih =>
    rw [List.any,no]
    exact ih

/-- Deallocation with a final root write and no protectors on this slot.
The allocation persists as a dead entry in memory. -/
theorem retire_root {tree : Tree} {segs : List MiriSegment}
    (top : Topology r tree)
    (slot : miriFindAllocTree? id s.tbState.allocTrees = some ⟨id,tree,segs⟩)
    (cover : WritableCover r tree 0 a.bytes.length (miriSplitSegmentsAt 0 a.bytes.length segs))
    (root : tbLookupRootTag id s.allocRootTags = some r)
    (clear : miriProtectedTagsOnAlloc id s.tbState.frames = [])
    (find : findAllocation id s.mem.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut) :
    ∃ trees, deallocateLocalTb s (.indirect ⟨id,0⟩) = .ok (retire s id a trees) ∧
      ∀ i, i ≠ id → miriFindAllocTree? i trees = miriFindAllocTree? i s.tbState.allocTrees := by
  let ⟨ys,written⟩ := WritableCover.write top slot cover clear
  let next : MiriAllocTree := ⟨id,tree,ys⟩
  let trees := miriReplaceAllocTree next s.tbState.allocTrees
  let z : StateTb := {s with tbState := {s.tbState with allocTrees := trees}}
  have access : tbAccessMem s (some id) (some r) 0 a.bytes.length .write = .ok z := by
    dsimp only [tbAccessMem]
    rw [written]
  have retireOk : tbDeallocationAccess s id (some r) a.bytes.length =
      .ok {z with memTags := tbClearAllocTags id s.memTags} := by
    unfold tbDeallocationAccess
    rw [access]
    dsimp only
    rw [show miriFindAllocTree? id z.tbState.allocTrees = some ⟨id,tree,ys⟩ from
      find_replace slot next rfl]
    dsimp only
    rw [show miriProtectedTagsOnAlloc id z.tbState.frames = [] from clear]
    exact ifFalse (quiet ys)
  refine ⟨trees,?_,?_⟩
  · dsimp only [deallocateLocalTb]
    rw [find,root]
    dsimp only
    rw [retireOk]
    dsimp only
    change (match deallocateStack s.mem ⟨id,0⟩ with
      | .error k => Except.error k
      | .ok mem => .ok {z with memTags := tbClearAllocTags id s.memTags, mem := mem}) = _
    dsimp only [deallocateStack]
    rw [find]
    dsimp only
    unfold retire
    rw [live,mutable]
    rfl
  · intro i ne
    exact (miriPerformRangedAccess_preserves_other_alloc _ _ _ i _ _ _ _ _
      (no_beq (Ne.symm ne)) written).2

theorem release_stack (tag : Tag s id r) (root : tbLookupRootTag id s.allocRootTags = some r)
    (fresh : ∀ t, Tag s id t true → t ≠ r)
    (clear : miriProtectedTagsOnAlloc id s.tbState.frames = [])
    (find : findAllocation id s.mem.allocations = some a) (mutable : a.mutability = .mut) :
    ∃ trees, deallocateLocalTb s (.indirect ⟨id,0⟩) = .ok (retire s id a trees) ∧
      ∀ i, i ≠ id → miriFindAllocTree? i trees = miriFindAllocTree? i s.tbState.allocTrees := by
  let ⟨b,q,tree,found,live,ok,known,small,_⟩ := tag
  rw [find] at found
  cases found
  have eq : r = q := by
    cases Nat.decEq r q with
    | isTrue same => exact same
    | isFalse ne =>
      have child : Tag s id r true := ⟨a,q,tree,find,live,ok,known,small,fun _ => ne⟩
      exact False.elim (fresh r child rfl)
  subst q
  let ⟨top,segs,slot,cover⟩ := ok
  exact retire_root top slot ((cover.split 0 a.bytes.length).1.writable top)
    root clear find live mutable

end Anneal.MirWp.ReadState
