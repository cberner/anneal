-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbRootEvents

@[expose] public section

namespace Anneal.MirWp.ReadTree
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp.SharedBorrow Anneal.MirWp.ReadTree


/-- The only permission the final write needs is the root's. Descendant
tags still need entries even when earlier writes have disabled them. -/
structure Writable (r : Nat) (tree : Tree) (es : List MiriTagEntry) : Prop where
  tags : es.map MiriTagEntry.tag = tree.map MiriTopoNode.tag
  root : ∃ loc, miriFindTagEntry? r es = some ⟨r,loc⟩ ∧ loc.perm = .unique

variable {r n t : Nat} {tree : Tree} {es : List MiriTagEntry}

theorem Entries.writable (entries : Entries r tree es) (top : Topology r tree) :
    Writable r tree es := by
  let ⟨loc,found,safe⟩ := entries.present top.known
  refine ⟨entries.tags,loc,found,?_⟩
  cases safe with
  | inl bad => exact False.elim (bad.2 rfl)
  | inr ok => exact ok.2

theorem foreign_write (t : Nat) (loc : MiriLocState) :
    ∃ result, miriPerformLocAccess t loc .write .foreignAccess false = .ok result := by
  cases loc with
  | mk p seen cache =>
    cases p <;> exact ⟨_,rfl⟩

private theorem disable {events : List MiriTraversalEvent}
    (evs : Every (fun e : MiriTraversalEvent => Known tree e.tag ∧
      e.rel = .foreignAccess ∧ e.tag ≠ r) events)
    (domain : es.map MiriTagEntry.tag = tree.map MiriTopoNode.tag) (i n : Nat) :
    ∃ ys, miriProcessSegmentEvents [] .write ⟨i,n,es⟩ events = .ok ⟨i,n,ys⟩ ∧
      ys.map MiriTagEntry.tag = tree.map MiriTopoNode.tag := by
  let inv := fun res : MiriTbResult MiriSegment =>
    ∃ ys, res = .ok ⟨i,n,ys⟩ ∧ ys.map MiriTagEntry.tag = tree.map MiriTopoNode.tag
  unfold miriProcessSegmentEvents
  refine evs.fold (inv := inv) ⟨_,rfl,domain⟩ ?_
  intro s ev before item
  let ⟨ys,shape,valid⟩ := before
  subst s
  have mem : ev.tag ∈ ys.map MiriTagEntry.tag := by rw [valid]; exact item.1
  let ⟨e,found⟩ := find_present mem
  have get : miriFindTagEntry? ev.tag ys = some e := found
  let ⟨loc,ok⟩ := foreign_write ev.tag e.loc
  dsimp only
  rw [get]
  dsimp only
  rw [item.2.1,show miriNatListMem ev.tag [] = false from rfl,ok]
  exact ⟨_,rfl,(upsertTags ⟨ev.tag,loc⟩ mem).trans valid⟩

theorem Writable.write (h : Writable r tree es) (top : Topology r tree) (i n : Nat) :
    ∃ ys, miriPerformSegmentAccess tree [] r .write .visitChildrenOfAccessed ⟨i,n,es⟩ =
      .ok ⟨i,n,ys⟩ ∧ ys.map MiriTagEntry.tag = tree.map MiriTopoNode.tag := by
  let ⟨node,found⟩ := top.known.found
  let ⟨loc,entry,root⟩ := h.root
  have localOk : miriPerformLocAccess r loc .write .localAccess (miriNatListMem r []) =
      .ok (miriNewAccessed .unique .none) := by
    cases loc with
    | mk p seen cache =>
      change p = .unique at root
      subst p
      cases seen <;> rfl
  let elem : MiriTagEntry := ⟨r,miriNewAccessed .unique .none⟩
  have newTags := (upsertTags elem (es := es) (by rw [h.tags]; exact top.known)).trans h.tags
  let ⟨ys,done,domain⟩ := disable
    (top.rootEvents ⟨i,n,es⟩ .write .visitChildrenOfAccessed) newTags i n
  refine ⟨ys,?_,domain⟩
  unfold miriPerformSegmentAccess
  dsimp only
  rw [found,entry]
  dsimp only
  rw [localOk]
  dsimp only
  unfold elem at done
  rw [done,top.single]
  rfl

end Anneal.MirWp.ReadTree
