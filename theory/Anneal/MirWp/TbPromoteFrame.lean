-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbPromote
public import Anneal.MirWp.TbRetire

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


open Anneal.MirWp.Promotion

/-- Promotion and death of a local change the ambient memory, but leave
the allocation, root and borrow tree for every other id intact. -/
structure FrameFor (s u : StateTb) (id : Nat) : Prop where
  memory : findAllocation id u.mem.allocations = findAllocation id s.mem.allocations
  roots : tbLookupRootTag id u.allocRootTags = tbLookupRootTag id s.allocRootTags
  trees : miriFindAllocTree? id u.tbState.allocTrees = miriFindAllocTree? id s.tbState.allocTrees
  fresh : s.nextTag ≤ u.nextTag

variable {s u : StateTb} {id r key : Nat} {a : Allocation} {child : Bool}
    {lay : LayoutData} {ty : MirTy} {v : Val} {t : TbTagVal} {bs : List AllocByte}
    {trees : List MiriAllocTree}

theorem FrameFor.origin {n : Nat} {tree : Tree} (f : FrameFor s u id)
    (h : Live s.tbState id r n tree) : Live u.tbState id r n tree := by
  let ⟨segs,found,cover⟩ := h.2
  exact ⟨h.1,segs,f.trees.trans found,cover⟩

theorem Tag.frame (h : Tag s id r child) (f : FrameFor s u id) : Tag u id r child := by
  let ⟨a,root,tree,found,live,ok,known,bound,ne⟩ := h
  exact ⟨a,root,tree,f.memory.trans found,live,f.origin ok,known,
    fun n hn => Nat.lt_of_lt_of_le (bound n hn) f.fresh,ne⟩

theorem Rooted.frame (h : Rooted s id r) (f : FrameFor s u id) : Rooted u id r := by
  let ⟨a,tree,found,ok⟩ := h.origin
  exact ⟨h.tag.frame f,f.roots.trans h.root,a,tree,f.memory.trans found,f.origin ok⟩

theorem append_other (xs : List Allocation) (ne : a.allocId ≠ id) :
    findAllocation id (xs ++ [a]) = findAllocation id xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append,findAllocation,no_beq ne]
    rfl
  | cons x xs ih =>
    simp only [List.cons_append,findAllocation,ih]

theorem replace_other (xs : List Allocation) (ne : a.allocId ≠ id) :
    findAllocation id (replaceAllocation a xs) = findAllocation id xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [replaceAllocation]
    cases eq : Nat.beq x.allocId a.allocId with
    | true =>
      change findAllocation id (a :: xs) = _
      simp only [findAllocation,Nat.eq_of_beq_eq_true eq,ifFalse (no_beq ne)]
    | false =>
      change findAllocation id (x :: replaceAllocation a xs) = _
      simp only [findAllocation,ih]

theorem allocation_id {xs : List Allocation} (found : findAllocation key xs = some a) :
    a.allocId = key := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    rw [findAllocation] at found
    cases eq : Nat.beq x.allocId key with
    | true =>
      rw [eq] at found
      cases found
      exact Nat.eq_of_beq_eq_true eq
    | false =>
      rw [eq] at found
      exact ih found

theorem upsert_other (xs : List MiriAllocTree) (tree : MiriAllocTree) (ne : tree.allocId ≠ id) :
    miriFindAllocTree? id (miriUpsertAllocTree tree xs) = miriFindAllocTree? id xs := by
  unfold miriUpsertAllocTree
  cases miriFindAllocTree? tree.allocId xs with
  | some _ => exact miriFindAllocTree?_miriReplaceAllocTree_ne id tree xs (no_beq ne)
  | none =>
    change miriFindAllocTree? id (xs ++ [tree]) = _
    unfold miriFindAllocTree?
    rw [fold_append,List.foldl,no_beq ne]
    rfl

theorem FrameFor.pack (ne : id ≠ s.mem.nextAllocId) :
    FrameFor s (packed s lay ty v t bs) id := by
  refine ⟨append_other s.mem.allocations (a := stored s.mem.nextAllocId lay bs)
    (Ne.symm ne),?_,?_,Nat.le_succ _⟩
  · change tbLookupRootTag id ((s.mem.nextAllocId,s.nextTag) :: s.allocRootTags) = _
    rw [tbLookupRootTag,no_beq (Ne.symm ne)]
    rfl
  · exact upsert_other s.tbState.allocTrees
      (initialTree s.mem.nextAllocId s.nextTag lay.size) (Ne.symm ne)

theorem FrameFor.retire (found : findAllocation key s.mem.allocations = some a)
    (other : ∀ i, i ≠ key → miriFindAllocTree? i trees = miriFindAllocTree? i s.tbState.allocTrees)
    (ne : id ≠ key) :
    FrameFor s (ReadState.retire s key a trees) id := by
  have diff : a.allocId ≠ id := by rw [allocation_id found]; exact Ne.symm ne
  exact ⟨replace_other s.mem.allocations (a := {a with live := false}) diff,
    rfl,other id ne,Nat.le_refl _⟩

theorem packed_root (free : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (size : bs.length = lay.size) :
    Rooted (packed s lay ty v t bs) s.mem.nextAllocId s.nextTag := by
  let id := s.mem.nextAllocId
  let b := stored id lay bs
  let u := packed s lay ty v t bs
  have found : findAllocation id u.mem.allocations = some b := by
    change findAllocation id (s.mem.allocations ++ [b]) = _
    rw [find_new _ free]
    exact ifTrue (nat_beq_refl id)
  have tree : Live u.tbState id s.nextTag b.bytes.length [⟨s.nextTag,none,[]⟩] := by
    change Live _ _ _ bs.length _
    rw [size]
    exact reserve_live s lay
  refine ⟨⟨b,_,_,found,rfl,tree,tree.1.known,?_,fun bad => by cases bad⟩,?_,b,_,found,tree⟩
  · intro k known
    cases known with
    | head => exact Nat.lt_succ_self _
    | tail _ h => cases h
  · change tbLookupRootTag id ((id,s.nextTag) :: s.allocRootTags) = _
    rw [tbLookupRootTag,nat_beq_refl]
    rfl

end Anneal.MirWp.ReadState
