-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusiveAccess

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

/-!
The `Map` adapter stores a single captured reference in an eight-byte
mutable slot. Every access covers that entire slot, so a single segment
suffices across reborrows, loads and protector releases.
-/

variable {st : MiriTbState} {aid r t : Nat} {tree : Tree} {F : Nat → Prop}
  {P : MiriTagEntry → Prop}

def Slot (st : MiriTbState) (aid : Nat) (tree : Tree) (P : MiriTagEntry → Prop) :=
  ∃ es, miriFindAllocTree? aid st.allocTrees = some ⟨aid,tree,[⟨0,8,es⟩]⟩ ∧ Group tree P es

theorem Slot.keep {u : MiriTbState} (h : Slot st aid tree P)
    (same : miriFindAllocTree? aid u.allocTrees = miriFindAllocTree? aid st.allocTrees) :
    Slot u aid tree P := by
  let ⟨es,get,good⟩ := h
  exact ⟨es,same.trans get,good⟩

theorem Slot.range (h : Slot st aid tree P) (known : Known tree t) (kind : MiriAccessKind)
    (ok : ∀ es, Group tree P es → ∃ ys,
      miriPerformSegmentAccess tree (miriProtectedTagsOnAlloc aid st.frames)
        t kind .visitChildrenOfAccessed ⟨0,8,es⟩ = .ok ⟨0,8,ys⟩ ∧
      Group tree (Unique F) ys) :
    ∃ u, miriPerformRangedAccess st aid t 0 8 kind .visitChildrenOfAccessed = .ok u ∧
      Slot u aid tree (Unique F) ∧ u.frames = st.frames := by
  let ⟨es,get,good⟩ := h
  let ⟨node,found⟩ := known.found
  let ⟨ys,done,after⟩ := ok es good
  let atree : MiriAllocTree := ⟨aid,tree,[⟨0,8,ys⟩]⟩
  let u := {st with allocTrees := miriReplaceAllocTree atree st.allocTrees}
  refine ⟨u,?_,⟨ys,find_replace get atree rfl,after⟩,rfl⟩
  unfold miriPerformRangedAccess
  rw [get]
  dsimp only
  rw [found]
  have split : miriSplitSegmentsAt 0 8 [⟨0,8,es⟩] = [⟨0,8,es⟩] := rfl
  rw [split]
  dsimp only [List.foldl]
  simp only [ifTrue (show miriSegmentOverlaps 0 8 ⟨0,8,es⟩ = true from rfl),
      ifFalse (show (!Nat.beq 0 (0+0)) = false from rfl),done]
  rfl

theorem Slot.release (h : Slot st aid tree (Unique F))
    (top : Topology r tree) (known : Known tree t) (active : F t)
    (route : Route tree t F) (free : Free tree F (miriProtectedTagsOnAlloc aid st.frames)) :
    ∃ u, miriReleaseOneProtector st aid t = .ok u ∧ Slot u aid tree (Unique F) ∧
      u.frames = st.frames ∧ (∀ other, other ≠ aid →
        miriFindAllocTree? other u.allocTrees = miriFindAllocTree? other st.allocTrees) := by
  let ⟨es,get,good⟩ := h
  let ⟨node,found⟩ := known.found
  let ⟨loc,entry,valid⟩ := good.present known
  let ⟨ys,done,after⟩ := good.perform top known active route free
    .write .skipChildrenOfAccessed 0 8
  let zs := if loc.accessed then ys else es
  have final : Group tree (Unique F) zs := by
    unfold zs
    cases loc.accessed with
    | true => exact after
    | false => exact good
  let atree : MiriAllocTree := ⟨aid,tree,[⟨0,8,zs⟩]⟩
  let u := {st with allocTrees := miriReplaceAllocTree atree st.allocTrees}
  refine ⟨u,?_,⟨zs,find_replace get atree rfl,final⟩,rfl,?_⟩
  · unfold miriReleaseOneProtector
    rw [get]
    dsimp only
    rw [found]
    dsimp only [List.foldl]
    rw [entry]
    dsimp only
    rw [show loc.perm = .unique from valid active]
    dsimp only [miriAssociatedAccess]
    unfold u atree zs
    cases loc.accessed with
    | false => rfl
    | true =>
      rw [ifTrue (rfl : true = true), done]
      rfl
  · intro other ne
    apply miriFindAllocTree?_miriReplaceAllocTree_ne
    exact no_beq (Ne.symm ne)

end Exclusive
end Anneal.MirWp.ReadTree
