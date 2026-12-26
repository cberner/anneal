-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsStored
public import RetGet

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Search.Caller (Image)
open Anneal.Redb.LeafHeader (Header)

structure Owner (s : StateTb) (id : Nat) (fmt : Layout) (raw : Bytes) (n : Nat) : Prop where
  image : ∃ p len, Image s.mem id 0 fmt raw n p len ∧
    View s (.slicePtr p len) (pageTag s id 0) raw ∧ Codec.Located p
  root : ∃ r, Rooted s id r

variable {s u : StateTb} {f : Inspect} {id n tag : Nat} {p : PtrVal} {len : UInt64}
    {raw : Bytes} {fmt : Layout}

theorem Owner.grow (h : Owner s id fmt raw n) (g : Grows s u) : Owner u id fmt raw n := by
  let ⟨q,l,image,page,loc⟩ := h.image
  let ⟨_,base,_⟩ := image.sliceField.backing
  let ⟨r,root⟩ := h.root
  refine ⟨⟨q,l,image.grow g,?_,loc⟩,⟨r,g.roots root⟩⟩
  unfold pageTag
  rw [g.stored base.find]
  exact page.grow g

theorem Owner.page (h : Owner s id fmt raw n) : Removals.Page s (addr id) fmt raw n := by
  let ⟨q,l,image,view,loc⟩ := h.image
  have mem := Caller.resident_byte image.data
  rw [Nat.mul_one] at mem
  cases mem with
  | inl absent =>
    let ⟨aid,o,ptr⟩ := loc
    have empty := absent.1
    rw [ptr] at empty
    cases empty
  | inr found =>
    let ⟨i,a,alloc,find,_⟩ := found
    exact ⟨image.header,id,0,q,l,i,a,rfl,image.key,image.value,image.sliceField,
      ⟨view.live,image.data.valid,view.check⟩,alloc,find,image.data.size,
      image.data.contents i a alloc find,image.limit i a alloc find⟩

theorem Owner.parent (h : Owner s id fmt raw n) :
    ∃ r, Rooted s id r ∧ Shared s leaf (addr id) (.ptrTag (some r)) := by
  let ⟨r,root⟩ := h.root
  let ⟨q,l,image,_⟩ := h.image
  let ⟨a,base,_⟩ := image.sliceField.backing
  exact ⟨r,root,.ptr (n := 56) rfl (.backed rfl rfl root.tag base.find base.bound)⟩

theorem Owner.loan {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    (h : Owner u id fmt raw n)
    (promote : promoteLocalToMemoryTb body_2.locals ls ts s 7 =
      .ok (leaf,⟨id,0⟩,ls',ts',u)) (dst : Nat) :
    ∃ z t, evalRvalueTb {} (some dst) body_2.locals ls ts s accessor
        (.ref .shared (localPlace 7)) body_2.vtables = .ok (addr id,t,ls',ts',z) ∧
      Stable u z ∧ Shared z leaf (addr id) t := by
  let ⟨r,root,parent⟩ := h.parent
  let ⟨z,t,step,keep,shared⟩ := parent.share
  refine ⟨z,t,?_,keep,shared⟩
  change evalRefRvalueTb {} dst body_2.locals ls ts s accessor .shared (localPlace 7) [] = _
  dsimp only [evalRefRvalueTb,localPlace]
  rw [promote]
  change (match refValidInMemTb u.mem .shared leaf (addr id) {} none [] with
    | .error k => Except.error k
    | .ok () => match tbReborrowVal u none .default_ false accessor (addr id)
        (.ptrTag (tbLookupRootTag id u.allocRootTags)) {} none [] [] with
      | .error k => .error k
      | .ok (st,t') => .ok (addr id,t',ls',ts',st)) = _
  rw [h.page.header.valid,root.root,step]

theorem Owner.borrow {ls : List LocalSlot} (ts : List TbTagVal) (h : Owner s id fmt raw n)
    (src : get ls 7 = some (slot id)) (dst : Nat) :
    ∃ z t, evalRvalueTb {} (some dst) body_2.locals ls ts s accessor
        (.ref .shared (localPlace 7)) body_2.vtables = .ok (addr id,t,ls,ts,z) ∧
      Stable s z ∧ Shared z leaf (addr id) t := by
  refine h.loan ?_ dst
  unfold promoteLocalToMemoryTb
  unfold Borrowed.get at src
  rw [src]
  rfl

end Insert.Inspect
