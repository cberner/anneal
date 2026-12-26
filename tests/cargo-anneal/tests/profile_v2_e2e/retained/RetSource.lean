-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetExec
public import LeafGrow
public import LeafFrame
public import Anneal.MirWp.TbExclusiveCallback

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {s u z : StateTb} {v : Val} {fmt : Layout} {raw : Bytes} {n : Nat}

/-- The decoded leaf accessor and its tracked reference to the backing
bytes. A decoded page is nonempty even with zero stored entries. -/
def Source (s : StateTb) (v : Val) (fmt : Layout) (raw : Bytes) (n : Nat) :=
  ∃ aid off p len, v = argument aid off ∧ Search.Caller.Image s.mem aid off fmt raw n p len ∧
    Search.View s (.slicePtr p len) (Search.pageTag s aid off) raw ∧ raw ≠ []

theorem Source.grow (src : Source s v fmt raw n) (g : Grows s u) : Source u v fmt raw n := by
  let ⟨aid,off,p,len,arg,image,page,nonempty⟩ := src
  refine ⟨aid,off,p,len,arg,image.grow g,?_,nonempty⟩
  let ⟨_,base,_⟩ := image.sliceField.backing
  unfold Search.pageTag
  rw [g.stored base.find]
  exact page.grow g

theorem Source.page (src : Source s v fmt raw n) : Page s v fmt raw n := by
  let ⟨aid,off,p,len,arg,image,view,nonempty⟩ := src
  subst v
  have mem := Search.Caller.resident_byte image.data
  rw [Nat.mul_one] at mem
  cases mem with
  | inl absent =>
    have empty : raw.length = 0 := image.data.size.symm.trans absent.2
    cases raw with
    | nil => exact False.elim (nonempty rfl)
    | cons x xs => cases empty
  | inr found =>
    let ⟨id,a,alloc,find,_⟩ := found
    exact ⟨image.header,aid,off,p,len,id,a,rfl,image.key,image.value,image.sliceField,
      ⟨view.live,image.data.valid,view.check⟩,alloc,find,image.data.size,
      image.data.contents id a alloc find,image.limit id a alloc find⟩

theorem Source.ref {t : TbTagVal} (src : Source s v fmt raw n)
    (shared : Shared s accessorStruct v t) (check : checkValV2 v accessor = true) :
    Ref s accessorStruct v t :=
  ⟨shared,src.page.header.valid,check⟩

theorem _root_.Search.Grows.away {id : Nat} (g : Grows s u)
    (gone : findAllocation id s.mem.allocations = none)
    (same : Exclusive.Away u z id)
    (mem : z.mem = u.mem) (roots : z.allocRootTags = u.allocRootTags)
    (stored : z.memTags = u.memTags) (fresh : u.nextTag ≤ z.nextTag) : Grows s z := by
  have frame {i : Nat} {a : Allocation} (find : findAllocation i s.mem.allocations = some a) :
      FrameFor u z i := by
    have ne : i ≠ id := by
      intro eq
      subst i
      rw [gone] at find
      cases find
    exact ⟨by rw [mem],by rw [roots],same i ne,fresh⟩
  constructor
  · intro i a f
    exact (frame f).memory.trans (g.find f)
  · intro i t child tag
    let ⟨_,_,_,found,_⟩ := tag
    exact (g.tags tag).frame (frame found)
  · intro i a f off
    rw [stored,g.stored f]
  · intro i t h
    let ⟨_,_,_,found,_⟩ := h.tag
    exact (g.roots h).frame (frame found)

end Removals
