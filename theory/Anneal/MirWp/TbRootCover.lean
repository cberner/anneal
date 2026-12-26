-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbRootSegment
public import Anneal.MirWp.TbReadCover

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


/-- The final write covers the whole allocation. Unlike a shared read,
this need not re-establish any permissions on descendants. -/
inductive WritableCover (r : Nat) (tree : Tree) : Nat → Nat → List MiriSegment → Prop where
  | nil (i) : WritableCover r tree i i []
  | cons {off size es hi xs} (pos : 0 < size) (writable : Writable r tree es)
      (rest : WritableCover r tree (off + size) hi xs) :
      WritableCover r tree off hi (⟨off,size,es⟩ :: xs)

variable {r aid lo hi : Nat} {tree : Tree} {xs : List MiriSegment}

theorem Cover.writable (h : Cover r tree lo hi xs) (top : Topology r tree) :
    WritableCover r tree lo hi xs := by
  induction h with
  | nil => exact .nil _
  | cons pos valid _ ih => exact .cons pos (valid.writable top) ih

theorem WritableCover.bound (h : WritableCover r tree lo hi xs) : lo ≤ hi := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih

private abbrev Out := List MiriSegment × Nat × Option MiriTbError

private def push (r : Nat) (tree : Tree) (aid n : Nat) (acc : Out) (seg : MiriSegment) : Out :=
  match acc.2.2 with
  | some err => (acc.1 ++ [seg], acc.2.1, some err)
  | none =>
    if miriSegmentOverlaps 0 n seg then
      if !Nat.beq seg.offset (0 + acc.2.1) then
        (acc.1 ++ [seg],acc.2.1,some (.uncoveredRange aid))
      else match miriPerformSegmentAccess tree [] r .write .visitChildrenOfAccessed seg with
        | .ok seg' => (acc.1 ++ [seg'],acc.2.1 + seg.size,none)
        | .err part err => (acc.1 ++ [part],acc.2.1,some err)
    else (acc.1 ++ [seg],acc.2.1,none)

private theorem walk (top : Topology r tree) (h : WritableCover r tree lo hi xs)
    (aid : Nat) (prev : List MiriSegment) :
    ∃ ys, xs.foldl (push r tree aid hi) (prev,lo,none) = (ys,hi,none) := by
  induction h generalizing prev with
  | nil => exact ⟨prev,rfl⟩
  | @cons off size es endOff rest pos writable suffix ih =>
    have inside : off < off + size := Nat.lt_add_of_pos_right pos
    have sizeOk := Nat.lt_of_lt_of_le inside suffix.bound
    have covered : miriSegmentOverlaps 0 endOff ⟨off,size,es⟩ = true := by
      dsimp only [miriSegmentOverlaps]
      rw [Nat.zero_add,nat_blt_true (Nat.lt_of_le_of_lt (Nat.zero_le _) sizeOk),
        nat_blt_true pos,nat_blt_true sizeOk,
        nat_blt_true (Nat.lt_of_le_of_lt (Nat.zero_le _) inside)]
      rfl
    let ⟨ys,step,_⟩ := writable.write top off size
    have one : push r tree aid endOff (prev,off,none) ⟨off,size,es⟩ =
        (prev ++ [⟨off,size,ys⟩],off+size,none) := by
      dsimp only [push]
      rw [ifTrue covered, Nat.zero_add, nat_beq_refl, step]
      rfl
    rw [List.foldl,one]
    exact ih _

theorem WritableCover.write {st : MiriTbState} (top : Topology r tree)
    (found : miriFindAllocTree? aid st.allocTrees = some ⟨aid,tree,xs⟩)
    (cover : WritableCover r tree 0 hi (miriSplitSegmentsAt 0 hi xs))
    (clear : miriProtectedTagsOnAlloc aid st.frames = []) :
    ∃ ys, miriPerformRangedAccess st aid r 0 hi .write .visitChildrenOfAccessed =
      .ok { st with allocTrees := miriReplaceAllocTree ⟨aid,tree,ys⟩ st.allocTrees } := by
  let ⟨node,tag⟩ := top.known.found
  let ⟨ys,done⟩ := walk top cover aid []
  refine ⟨ys,?_⟩
  unfold miriPerformRangedAccess
  rw [found]
  dsimp only
  rw [tag]
  dsimp only
  rw [clear]
  let finish := fun res : Out =>
    let u : MiriTbState := {st with allocTrees := miriReplaceAllocTree ⟨aid,tree,res.1⟩ st.allocTrees}
    match res.2.2 with
    | some err => MiriTbResult.err u err
    | none => if Nat.beq res.2.1 hi then .ok u else .err u (.uncoveredRange aid)
  change finish ((miriSplitSegmentsAt 0 hi xs).foldl (push r tree aid hi) ([],0,none)) = _
  rw [done]
  dsimp only [finish]
  rw [ifTrue (nat_beq_refl hi)]

end Anneal.MirWp.ReadTree
