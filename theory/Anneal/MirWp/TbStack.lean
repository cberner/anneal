-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadCover

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree

/-!
Slot allocation for `promoteLocalToMemoryTb`. A stack reservation attaches
one unique root covering the entire layout. The initial write is through
that root, which is already marked as accessed.
-/

def blank (id : AllocId) (lay : LayoutData) : Allocation :=
  { allocId := id, alignLog2 := lay.alignLog2, mutability := .mut,
    bytes := List.replicate lay.size .uninit, live := true }

noncomputable def reserve (s : StateTb) (lay : LayoutData) : StateTb :=
  { s with
    nextTag := s.nextTag + 1,
    tbState := miriInitAllocTree s.tbState s.mem.nextAllocId s.nextTag lay.size,
    allocRootTags := (s.mem.nextAllocId,s.nextTag) :: s.allocRootTags,
    mem := (allocateStack s.mem lay).1 }

theorem find_new {id : AllocId} {xs : List Allocation} (a : Allocation)
    (free : findAllocation id xs = none) :
    findAllocation id (xs ++ [a]) = if Nat.beq a.allocId id then some a else none := by
  induction xs with
  | nil => rw [List.nil_append,findAllocation]; rfl
  | cons b bs ih =>
    rw [findAllocation] at free
    rw [List.cons_append,findAllocation]
    cases eq : Nat.beq b.allocId id with
    | true => rw [eq] at free; cases free
    | false => rw [eq] at free; exact ih free

theorem reserve_find (s : StateTb) (lay : LayoutData)
    (free : findAllocation s.mem.nextAllocId s.mem.allocations = none) :
    findAllocation s.mem.nextAllocId (reserve s lay).mem.allocations =
      some (blank s.mem.nextAllocId lay) := by
  change findAllocation _ (s.mem.allocations ++ [blank s.mem.nextAllocId lay]) = _
  rw [find_new _ free]
  exact ifTrue (nat_beq_refl _)

theorem upsert_found (t : MiriAllocTree) (trees : List MiriAllocTree) :
    miriFindAllocTree? t.allocId (miriUpsertAllocTree t trees) = some t := by
  unfold miriUpsertAllocTree
  cases eq : miriFindAllocTree? t.allocId trees with
  | some _ => exact find_replace eq t rfl
  | none =>
    change miriFindAllocTree? t.allocId (trees ++ [t]) = _
    unfold miriFindAllocTree?
    rw [fold_append,List.foldl,nat_beq_refl]
    rfl

theorem reserve_live (s : StateTb) (lay : LayoutData) :
    Live (reserve s lay).tbState s.mem.nextAllocId s.nextTag lay.size [⟨s.nextTag,none,[]⟩] :=
  ReadTree.initial (upsert_found (initialTree s.mem.nextAllocId s.nextTag lay.size) _)

private theorem absent_unaffected (t : MiriAllocTree) {xs : List MiriAllocTree}
    (absent : ¬t.allocId ∈ xs.map MiriAllocTree.allocId) :
    miriReplaceAllocTree t xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have smaller := ih (fun h => absent (.tail _ h))
    have no : Nat.beq x.allocId t.allocId = false := by
      cases eq : Nat.beq x.allocId t.allocId with
      | false => rfl
      | true => exact False.elim (absent (Nat.eq_of_beq_eq_true eq ▸ List.Mem.head _))
    change (if Nat.beq x.allocId t.allocId then t else x) :: miriReplaceAllocTree t xs = _
    rw [no,smaller]
    rfl

private theorem replace_repeat (t : MiriAllocTree) (xs : List MiriAllocTree) :
    miriReplaceAllocTree t (miriReplaceAllocTree t xs) = miriReplaceAllocTree t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let f := fun z : MiriAllocTree => if Nat.beq z.allocId t.allocId then t else z
    have one : f (f x) = f x := by
      unfold f
      cases eq : Nat.beq x.allocId t.allocId with
      | false => rw [ifFalse (show false = false from rfl),eq]; rfl
      | true => rw [ifTrue (show true = true from rfl),nat_beq_refl]; rfl
    change f (f x) :: miriReplaceAllocTree t (miriReplaceAllocTree t xs) =
      f x :: miriReplaceAllocTree t xs
    rw [one,ih]

private theorem upsert_repeat (t : MiriAllocTree) (xs : List MiriAllocTree) :
    miriReplaceAllocTree t (miriUpsertAllocTree t xs) = miriUpsertAllocTree t xs := by
  unfold miriUpsertAllocTree
  cases eq : miriFindAllocTree? t.allocId xs with
  | some _ =>
    change miriReplaceAllocTree t (miriReplaceAllocTree t xs) = miriReplaceAllocTree t xs
    exact replace_repeat t xs
  | none =>
    have missing : ¬t.allocId ∈ xs.map MiriAllocTree.allocId := by
      intro h
      let ⟨_,found⟩ := find_present h
      rw [show miriFindAllocTree? t.allocId xs = some _ from found] at eq
      cases eq
    change miriReplaceAllocTree t (xs ++ [t]) = xs ++ [t]
    unfold miriReplaceAllocTree
    have skip := absent_unaffected t missing
    unfold miriReplaceAllocTree at skip
    rw [map_append,skip,List.map_cons,nat_beq_refl]
    rfl

private theorem root_write (r n : Nat) (prot : List Nat) :
    miriPerformSegmentAccess (rootTopology r) prot r .write .visitChildrenOfAccessed
      ⟨0,n,[unique r]⟩ = .ok ⟨0,n,[unique r]⟩ := by
  have events : miriTraverseSegmentEvents (rootTopology r) ⟨0,n,[unique r]⟩ r
      .write .visitChildrenOfAccessed = [⟨r,.localAccess⟩] := by
    unfold miriTraverseSegmentEvents
    rw [root_path]
    have noForeign : miriInitialForeignRoots (rootTopology r) [r] .visitChildrenOfAccessed = [] := by
      dsimp only [miriInitialForeignRoots, List.foldl, miriChildrenOfTag]
      rw [root_found]
      rfl
    dsimp only
    rw [noForeign]
    rfl
  have entry : miriFindTagEntry? r [unique r] = some (unique r) := by
    dsimp only [miriFindTagEntry?,unique,List.foldl]
    rw [nat_beq_refl]
    rfl
  have same : miriPerformLocAccess r (unique r).loc .write .localAccess
      (miriNatListMem r prot) = .ok (unique r).loc := by
    cases miriNatListMem r prot <;> rfl
  unfold miriPerformSegmentAccess
  rw [root_found]
  dsimp only
  rw [entry]
  dsimp only
  rw [events,same]
  change MiriTbResult.ok (MiriSegment.mk 0 n (miriUpsertTagEntry (unique r) [unique r])) = _
  dsimp only [miriUpsertTagEntry,unique,List.foldl]
  simp only [nat_beq_refl]
  rfl

private theorem init_write (st : MiriTbState) (id r n : Nat) :
    let u := miriInitAllocTree st id r n
    miriPerformRangedAccess u id r 0 n .write .visitChildrenOfAccessed = .ok u := by
  let u := miriInitAllocTree st id r n
  have tree : miriFindAllocTree? id u.allocTrees = some (initialTree id r n) :=
    upsert_found (initialTree id r n) st.allocTrees
  have done : miriReplaceAllocTree (initialTree id r n) u.allocTrees = u.allocTrees :=
    upsert_repeat (initialTree id r n) st.allocTrees
  change miriPerformRangedAccess u id r 0 n .write .visitChildrenOfAccessed = .ok u
  unfold miriPerformRangedAccess
  rw [tree]
  dsimp only
  rw [show miriFindTopoNode? r (initialTree id r n).tree = some ⟨r,none,[]⟩ from root_found r]
  refine Eq.trans ?_ (congrArg (fun ts => MiriTbResult.ok (MiriTbState.mk u.frames ts)) done)
  cases n with
  | zero => rfl
  | succ k =>
    have split : miriSplitSegmentsAt 0 (k+1) (initialTree id r (k+1)).segments =
        [⟨0,k+1,[unique r]⟩] :=
      split_same (xs := []) (ys := []) (off := 0) .nil .nil (Nat.succ_pos k) [unique r]
    rw [split]
    dsimp only [List.foldl]
    have overlap : miriSegmentOverlaps 0 (k+1) ⟨0,k+1,[unique r]⟩ = true := by
      dsimp only [miriSegmentOverlaps]
      rw [Nat.zero_add, nat_blt_true (Nat.succ_pos k)]
      rfl
    simp only [ifTrue overlap, ifFalse (show (!Nat.beq 0 (0+0)) = false from rfl),
      show miriPerformSegmentAccess (initialTree id r (k+1)).tree
      (miriProtectedTagsOnAlloc id u.frames) r .write .visitChildrenOfAccessed
      ⟨0,k+1,[unique r]⟩ = .ok ⟨0,k+1,[unique r]⟩ from root_write r (k+1) _]
    rw [Nat.zero_add,nat_beq_refl]
    rfl

theorem reserve_write (s : StateTb) (lay : LayoutData) :
    tbAccessMem (reserve s lay) (some s.mem.nextAllocId) (some s.nextTag)
      0 lay.size .write = .ok (reserve s lay) := by
  have ok : miriPerformRangedAccess (reserve s lay).tbState s.mem.nextAllocId s.nextTag
      0 lay.size .write .visitChildrenOfAccessed = .ok (reserve s lay).tbState :=
    init_write s.tbState _ _ _
  dsimp only [tbAccessMem]
  rw [ok]

end Anneal.MirWp.ReadState
