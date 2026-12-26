-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLoans
public import RetVerified
public import RetValueEnd

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {a : Arguments} {s : StateTb} {fmt : Layout} {raw : Bytes}
  {n : Nat} {ids : List Nat} {xs : List Entry}

theorem storage [UnitEntry] (safe : Restorable a s s)
    (src : Source s a.handle fmt raw n)
    (buffer : Buffer s.mem a.q 0 ids) (len : ids.length = a.n.toNat)
    (bounds : Every (fun i => i < n) ids) :
    Storage a s fmt raw n ids := by
  intro u parent child stable _ _ query loan
  let base := a.sum u parent child
  have init : Restorable a base base := .refl (safe.toReady.keep stable)
    ((Search.U64.Progress.stable stable).safe safe.safe)
  have grow : Grows s base := .ofPreserve stable.toPreserve
  have image := src.grow grow
  have input := buffer.grow grow
  let ⟨bs,ls,ts,t,save,size,snap,owned,frames⟩ := env_store image init loan
  have resident := input.resident
  rw [len] at resident
  have ctx : Context a base fmt raw n parent child bs :=
    ⟨init,image,resident,query,loan,size⟩
  refine ⟨base.mem.nextAllocId,ls,ts,t,Position a base n child bs,save,?_,
    ⟨snap,owned,frames,input,bounds⟩⟩
  exact ctx.loans

/-- Correctness through the return instruction of `retained_after_removals`
on the original MIR, at either a unit entry or a direct call.
The erased indices may be empty or consume the entire page. -/
theorem retained_steps [UnitEntry] (safe : Restorable a s s)
    (src : Source s a.handle fmt raw xs.length)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (buffer : Buffer s.mem a.q 0 ids) (len : ids.length = a.n.toNat)
    (validIds : Retained.ValidIndices xs.length 0 ids) :
    ∃ kept cut z, Retained.Erases 0 xs ids kept cut ∧
      Steps selected (a.atInput s) (a.atResult z kept.length (payloadBytes kept)) ∧
      Restorable a s z := by
  have valid : Retained.ValidIndices (0 + xs.length) 0 ids := by rw [Nat.zero_add]; exact validIds
  let ⟨_,_,edit⟩ := Retained.erases_exist valid
  have inRange : Every (fun i => i < xs.length) ids := by
    intro i h
    have b := (edit.bounds i h).2
    rw [Nat.zero_add] at b
    exact b
  let ⟨kept,cut,z,erase,steps,done,_⟩ :=
    retained_from_reads src.page safe.toReady decoded fits small len validIds
      (storage safe src buffer len inRange) (ValueEnd.readers fits small)
  exact ⟨kept,cut,z,erase,steps,done⟩

end Removals
