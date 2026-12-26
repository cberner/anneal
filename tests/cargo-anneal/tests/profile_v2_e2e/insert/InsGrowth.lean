-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsBacking

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (Buffer address pageImplTy pageRef)
variable {s u : StateTb} {aid pg : Nat} {off len : UInt64} {p : PtrVal}
    {raw : Bytes} {d : Input} {tag : TbTagVal}

theorem Number.Stored.grow (data : Number.Stored s.mem aid off pg) (g : Grows s u) :
    Number.Stored u.mem aid off pg := by
  let ⟨a,base,h⟩ := data.backing
  exact ⟨data.order,a,g.inMemory base,h⟩

theorem growBuffer (h : Buffer s aid off p len raw) (g : Grows s u) :
    Buffer u aid off p len raw := by
  let ⟨base,root,_⟩ := h.field.backing
  let ⟨i,t,a,alloc,stored,tag,find,fit,inside⟩ := h.inner
  refine ⟨h.field.grow g,?_,g.sliceData h.plain,h.check,i,t,a,alloc,?_,g.tags tag,
    g.find find,fit,inside⟩
  · have read : readBytes u.mem ⟨i,p.offsetBytes.toNat⟩ (tbByteArcSize len) 3 =
        readBytes s.mem ⟨i,p.offsetBytes.toNat⟩ (tbByteArcSize len) 3 := by
      unfold readBytes
      dsimp only
      rw [g.find find,find]
    have ok := h.valid
    unfold tbByteArcValid at ok ⊢
    rw [alloc] at ok ⊢
    dsimp only at ok ⊢
    rw [read]
    exact ok
  · rw [g.stored root.find,stored]

theorem PageRef.grow (h : PageRef s d tag p len raw)
    (data : Number.Stored s.mem d.pid d.off pg) (g : Grows s u) :
    PageRef u d tag p len raw := by
  let b := growBuffer h.buffer g
  exact ⟨b,⟨h.ref.live.grow g,pageValid b (data.grow g),h.ref.check⟩,rfl⟩

theorem growRef (h : Ref s bytes (.slicePtr p len) tag)
    (resident : Caller.Resident s.mem p (len.toNat * 1)) (g : Grows s u) :
    Ref u bytes (.slicePtr p len) tag := by
  refine ⟨h.live.grow g,?_,h.check⟩
  change (match sliceFromRawPartsCheck u.mem false 1 0 p len with
    | .error k => Except.error k
    | .ok _ => .ok ()) = .ok ()
  rw [g.rawCheck resident]
  exact h.valid

end Insert
