-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafEntry

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


variable {s u : StateTb} {id n size : Nat} {off : UInt64} {v : Val} {ty : MirTy}
    {p : PtrVal} {a : Allocation} {t : TbTagVal} {raw : Bytes} {fmt : Layout} {len : UInt64}

theorem Width.grow {d : Nat} {w : Option Nat} (h : Width s.mem id off d w)
    (g : Grows s u) : Width u.mem id off d w := by
  let ⟨b,base,rest⟩ := h.backing
  exact ⟨h.fit,b,g.inMemory base,rest⟩

theorem Widths.grow (h : Widths s.mem v fmt) (g : Grows s u) : Widths u.mem v fmt := by
  let ⟨aid,o,arg,k,data,payload⟩ := h
  exact ⟨aid,o,arg,k.grow g,data.grow g,
    fun w eq => ⟨(payload w eq).1,(payload w eq).2.grow g⟩⟩

theorem _root_.Anneal.Redb.LeafHeader.CountField.grow (h : CountField s.mem id off a n)
    (g : Grows s u) : CountField u.mem id off a n :=
  ⟨g.inMemory h.baseOk,h.limit,h.decoded,h.plain⟩

theorem Table.grow (h : Table s v raw) (g : Grows s u) : Table u v raw := by
  let ⟨aid,o,q,l,arg,field,page,limit⟩ := h
  let ⟨_,base,_⟩ := field.backing
  let ⟨ptr,len,shape,data⟩ := page.data
  cases shape
  refine ⟨aid,o,q,l,arg,field.grow g,?_,g.sizeBound data limit⟩
  unfold pageTag
  rw [g.stored base.find]
  exact page.grow g

theorem Caller.Image.grow (h : Caller.Image s.mem id off fmt raw n p len)
    (g : Grows s u) : Caller.Image u.mem id off fmt raw n p len := by
  let ⟨b,count⟩ := h.count
  exact ⟨h.key.grow g,h.value.grow g,h.sliceField.grow g,⟨b,count.grow g⟩,h.widthFit,
    h.countFit,g.sliceData h.data,h.check,g.sizeBound h.data h.limit⟩

open Caller (Image contents)

theorem Caller.Image.valid (h : Image s.mem id off fmt raw n p len) :
    refValidInMemTb s.mem .shared leaf (argument id off) {} none [] = .ok () := by
  let ⟨b,base,dec⟩ := h.decode
  have ok : checkRefAllocTb s.mem id off.toNat 56 (some 3) .shared = .ok b := by
    unfold checkRefAllocTb
    rw [base.find]
    dsimp only
    have bound : isInBounds b off.toNat 56 = true := nat_ble_true base.bound
    rw [base.live,bound,base.aligned]
    rfl
  change (match checkRefAllocTb s.mem id off.toNat 56 (some 3) .shared with
    | .error k => Except.error k
    | .ok a => tbDecodeOwnedValid s.mem false [id] leaf
        ((a.bytes.drop off.toNat).take 56)) = .ok ()
  rw [ok]
  dsimp only [tbDecodeOwnedValid]
  rw [show profileV2TargetEndian = .little from rfl,dec]
  unfold contents
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

theorem Caller.Image.nested (h : Image s.mem id off fmt raw n p len) :
    tbEntryNestedRefsValid s.mem accessor (argument id off) = .ok () := by
  let ⟨b,base,dec⟩ := h.decode
  have load : tbLoadRefPointee s.mem leaf (argument id off) =
      .ok (some (contents fmt n p len)) := by
    change (match findAllocation id s.mem.allocations with
      | none => Except.error FaultKind.undefined
      | some a =>
        match decodeValV2 .little leaf ((a.bytes.drop off.toNat).take 56) with
        | .ok (some dv) => .ok (some dv)
        | .ok none => .error .undefined
        | .error k => .error k) = _
    rw [base.find]
    dsimp only
    rw [dec]
  change (match tbLoadRefPointee s.mem leaf (argument id off) with
    | .error k => Except.error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt s.mem 2 leaf dv) = _
  rw [load]
  change tbNestedRefsValidAt s.mem 2 leaf (contents fmt n p len) = _
  have valid : refValidInMemTb s.mem .shared bytes (.slicePtr p len) {} none [] = .ok () :=
    h.data.valid
  have here : tbNestedRefsWalk s.mem true (tbNestedRefsValidAt s.mem 1)
      slice (.slicePtr p len) = .ok () := by
    change (match refValidInMemTb s.mem .shared bytes (.slicePtr p len) {} none [] with
      | .error k => Except.error k
      | .ok () => .ok ()) = .ok ()
    rw [valid]
  change (match tbNestedRefsWalk s.mem true (tbNestedRefsValidAt s.mem 1)
      slice (.slicePtr p len) with
    | .error k => Except.error k
    | .ok () => tbNestedRefsWalkList s.mem true (tbNestedRefsValidAt s.mem 1)
        [widthTy,widthTy,uint] [optWidth fmt.keyWidth,optWidth fmt.valueWidth,usize n]) = _
  rw [here]
  cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl

theorem Caller.Image.header (image : Image s.mem id off fmt raw n p len) :
    Header s.mem (argument id off) n := by
  let ⟨b,count⟩ := image.count
  exact ⟨⟨id,off,b,rfl,count⟩,image.valid,image.nested,image.countFit⟩

theorem _root_.Anneal.Redb.LeafHeader.Header.grow (h : Header s.mem (argument id off) n)
    (image : Image s.mem id off fmt raw n p len) (g : Grows s u) :
    Header u.mem (argument id off) n := by
  let ⟨aid,o,b,arg,count⟩ := h.count
  let next := image.grow g
  exact ⟨⟨aid,o,b,arg,count.grow g⟩,next.valid,next.nested,h.fit⟩

theorem Grows.query (g : Grows s u) {k : Caller.Kind}
    (resident : Caller.Resident s.mem p (len.toNat * k.layout.size))
    (ref : Ref s k.ty (.slicePtr p len) t) : Ref u k.ty (.slicePtr p len) t := by
  refine ⟨ref.live.grow g,?_,ref.check⟩
  suffices (match sliceFromRawPartsCheck u.mem false k.layout.size k.layout.alignLog2 p len with
    | .error fault => Except.error fault
    | .ok _ => .ok ()) = .ok () by
    cases k <;> exact this
  rw [g.rawCheck resident]
  cases k <;> exact ref.valid

end Search
