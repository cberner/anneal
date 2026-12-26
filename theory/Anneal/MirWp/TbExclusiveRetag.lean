-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbExclusiveSlot

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


namespace Exclusive
open Anneal.MirWp.ReadState

/-!
The unprotected reborrow reserves the environment, reading through
the root. The protected `FnEntry` reborrow writes through that
reservation and gives the closure its unique reference.
-/

variable {st : MiriTbState} {aid r p q t : Nat} {tree : Tree} {F : Nat → Prop}
  {P Q : MiriTagEntry → Prop} {m : MemoryState} {a : Allocation} {fid : Option Nat}

private def inside : Option Nat → MiriLocState
  | none => ⟨.reservedFrz false,true,.read⟩
  | some _ => ⟨.unique,true,.none⟩

private def outside : Option Nat → MiriLocState
  | none => ⟨.reservedFrz false,false,.read⟩
  | some _ => ⟨.reservedFrz false,false,.none⟩

private def mode : Option Nat → MiriRetagMode
  | none => .default_
  | some _ => .fnEntry

private def request (fid : Option Nat) : List MiriPreparedSpan :=
  [⟨0,8,(inside fid).perm,inside fid⟩]

private def accessKind : Option Nat → MiriAccessKind
  | none => .read
  | some _ => .write

private theorem normalized (m : MemoryState) (st : MiriTbState) (fid : Option Nat)
    (aid q t : Nat) :
    miriReborrowTagRanged m st fid aid q t .mutable false (mode fid) true { isFreeze := true } 0 8 =
      match miriReborrowPrepared m st fid aid q t (request fid) (outside fid) 8 with
      | .ok u => .ok (u,q)
      | .err u err => .err (u,q) err := by
  cases fid <;> rfl

private theorem single (st u : MiriTbState) (aid t : Nat) (fid : Option Nat)
    (ok : miriPerformRangedAccess st aid t 0 8 (accessKind fid) .visitChildrenOfAccessed = .ok u) :
    miriRunInsideParentAccesses st aid t false (request fid) = .ok u := by
  unfold request
  rw [miriRunInsideParentAccesses]
  rw [show Nat.beq (MiriPreparedSpan.mk 0 8 (inside fid).perm (inside fid)).size 0 = false from rfl]
  cases fid <;>
    dsimp only [inside,accessKind,miriAssociatedAccess,miriKindIsRead] at ok <;>
    dsimp only [inside,accessKind,miriAssociatedAccess,miriKindIsRead] <;>
    rw [ok] <;> rfl

private theorem install (h : Slot st aid tree P) (tag : Known tree t)
    (fresh : ¬Known tree q)
    (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (frame : miriCheckFrameOpt fid st.frames = .ok ())
    (parent : ∀ es, Group tree P es → ∃ ys,
      miriPerformSegmentAccess tree
        (miriProtectedTagsOnAlloc aid (miriRegisterProtectorOpt st fid aid q).frames)
        t (accessKind fid) .visitChildrenOfAccessed ⟨0,8,es⟩ = .ok ⟨0,8,ys⟩ ∧
      Group tree (Unique F) ys)
    (own : Q ⟨q,inside fid⟩) (rest : ∀ x, x.tag ≠ q → Unique F x → Q x) :
    ∃ u, miriReborrowTagRanged m st fid aid q t .mutable false (mode fid) true { isFreeze := true } 0 8 =
      .ok (u,q) ∧ Slot u aid (miriInsertChildTopo tree t q) Q ∧
      u.frames = (miriRegisterProtectorOpt st fid aid q).frames := by
  let reg := miriRegisterProtectorOpt st fid aid q
  have src : Slot reg aid tree P := h.keep (by
    unfold reg
    rw [miriRegisterProtectorOpt_preserves_allocTrees])
  let ⟨s,performed,⟨es,current,good⟩,frames⟩ := src.range tag (accessKind fid) parent
  have run := single reg s aid t fid performed
  let path := miriAncestorPath tree t
  let lim := miriMinInsideOutsideSifa (outside fid).sifa (request fid)
  let ys := (miriWeakenSegmentAncestors path lim ⟨0,8,es⟩).entries ++ [⟨q,inside fid⟩]
  let atree : MiriAllocTree := ⟨aid,miriInsertChildTopo tree t q,[⟨0,8,ys⟩]⟩
  let u := {s with allocTrees := miriReplaceAllocTree atree s.allocTrees}
  refine ⟨u,?_,⟨ys,find_replace current atree rfl,good.attach fresh path lim _ own rest⟩,frames⟩
  have present := allocation find
  have alive : miriIsAllocLiveIn aid m.allocations = true := by
    unfold miriIsAllocLiveIn
    rw [present]
    exact live
  let ⟨_,treeFound,_⟩ := h
  let ⟨_,nodeFound⟩ := tag.found
  rw [normalized]
  unfold miriReborrowPrepared
  rw [frame]
  dsimp only
  rw [alive,present,treeFound]
  dsimp only
  rw [missing fresh,nodeFound,mutable]
  dsimp only
  unfold reg at run
  rw [run]
  dsimp only
  rw [current]
  rfl

def Rest (r : Nat) := Unique (fun t => t = r)

def Held (r p q : Nat) := Unique (fun t => t = q ∨ t = p ∨ t = r)

theorem Slot.reserve (h : Slot st aid tree (Rest r)) (top : Topology r tree)
    (fresh : ¬Known tree p)
    (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (free : miriProtectedTagsOnAlloc aid st.frames = []) :
    ∃ u, miriReborrowTagRanged m st none aid p r .mutable false .default_ false { isFreeze := true } 0 8 =
      .ok (u,p) ∧ Slot u aid (miriInsertChildTopo tree r p) (Pending r p) ∧
      u.frames = st.frames := by
  refine install (fid := none) (F := fun t => t = r) h top.known fresh find live mutable rfl ?_ ?_ ?_
  · intro es good
    refine good.perform top top.known rfl (route_root top) ?_ _ _ _ _
    change Free tree _ (miriProtectedTagsOnAlloc aid st.frames)
    rw [free]
    exact free_none _ _
  · exact ⟨fun eq => False.elim (fresh ((show p = r from eq).symm ▸ top.known)),fun _ => rfl⟩
  · intro e ne valid
    exact ⟨valid,fun bad => False.elim (ne bad)⟩

theorem Slot.activate {id : Nat}
    (h : Slot st aid (miriInsertChildTopo tree r p) (Pending r p))
    (top : Topology r tree) (fresh : ¬Known tree p)
    (other : ¬Known (miriInsertChildTopo tree r p) q)
    (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (frame : miriCheckFrameOpt (some id) st.frames = .ok ())
    (only : miriProtectedTagsOnAlloc aid (miriRegisterProtectorOpt st (some id) aid q).frames = [q]) :
    ∃ u, miriReborrowTagRanged m st (some id) aid q p .mutable false .fnEntry true { isFreeze := true } 0 8 =
      .ok (u,q) ∧ Slot u aid (miriInsertChildTopo (miriInsertChildTopo tree r p) p q) (Held r p q) ∧
      u.frames = (miriRegisterProtectorOpt st (some id) aid q).frames := by
  have tag := new_known tree r p
  refine install (F := fun t => t = p ∨ t = r) h tag other find live mutable frame ?_ ?_ ?_
  · intro es good
    refine good.activate (top.child top.known fresh) tag (route_one top fresh) ?_ _ _ _ _ ?_ ?_
    · rw [only]
      exact free_one (fun old => False.elim (other old))
    · intro l valid
      exact .inr ⟨rfl,valid.2 rfl⟩
    · intro e ne valid active
      cases active with
      | inl bad => exact False.elim (ne bad)
      | inr root => exact valid.1 root
  · exact fun _ => rfl
  · intro e ne valid active
    cases active with
    | inl bad => exact False.elim (ne bad)
    | inr prev => exact valid prev

end Exclusive
end Anneal.MirWp.ReadTree
