-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetFetch
public import Anneal.MirSymExec.V2.MemLawsCodec

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

open Anneal.MirSymExec.V2
open Anneal.MirSymExec.V2.ProgramExec (Restored stackAlloc extend)
open Anneal.MirWp.Promotion (packed)

variable {a : Arguments} {base s u : StateTb} {child : TbTagVal} {bs : List AllocByte}
  {origin : StateTb} {fmt : Layout} {raw : Bytes} {n : Nat}

abbrev envLayout : LayoutData := ⟨8,3⟩

theorem Restorable.free (h : Restorable a origin s) :
    findAllocation s.mem.nextAllocId s.mem.allocations = none := by
  cases found : findAllocation s.mem.nextAllocId s.mem.allocations with
  | none => rfl
  | some b =>
    have small := h.restored.2.1 b (findAllocation_mem found)
    rw [allocation_id found] at small
    exact False.elim (Nat.lt_irrefl _ small)

theorem Source.encodes (h : Source s a.handle fmt raw n) :
    ∃ bs, encodeValV2 .little closureTy a.closure = .ok bs ∧ bs.length = 8 ∧
      decodeValV2 .little accessor bs = .ok (some a.handle) := by
  let ⟨aid,off,_,_,arg,_⟩ := h
  unfold Arguments.closure
  rw [arg]
  have enc : encodeValV2 .little closureTy (.tuple [argument aid off]) =
      encodeValV2 .little accessor (argument aid off) := by rfl
  rw [enc]
  exact decodeValV2_encodeValV2_ptr (isRef := true) (mutab := .shared)
    (pt := leaf) (p := ⟨some aid,off,.isize⟩) rfl rfl rfl

private theorem tag_present (h : Source s a.handle fmt raw n) (r : Ref s accessorStruct a.handle child) :
    ∃ t, child = .ptrTag (some t) := by
  let ⟨aid,off,_,_,arg,_⟩ := h
  rw [arg] at r
  cases accessor_range r.live with
  | @backed _ tag _ _ _ parent _ _ _ =>
    cases child <;> try cases parent
    exact ⟨tag,rfl⟩

/-- The one additional heap entry is the mutable closure. Its value and
stored reference tag are recovered by the actual loads. -/
structure Snapshot (a : Arguments) (base : StateTb) (child : TbTagVal)
    (bs : List AllocByte) (s : StateTb) : Prop where
  grows : Grows base s
  mem : s.mem = extend base.mem envLayout bs true
  caller : s.callerMem = base.callerMem
  root : tbLookupRootTag base.mem.nextAllocId s.allocRootTags = some base.nextTag
  word : ClosureWord s base.mem.nextAllocId a.handle child
  next : base.nextFrameId ≤ s.nextFrameId

theorem Snapshot.keep (h : Snapshot a base child bs s) (pres : Preserve s u) :
    Snapshot a base child bs u :=
  ⟨h.grows.trans (.ofPreserve pres),pres.mem.trans h.mem,pres.caller.trans h.caller,
    by rw [pres.roots,h.root],h.word.keep pres,Nat.le_trans h.next pres.next⟩

theorem Snapshot.away (h : Snapshot a base child bs s)
    (gone : findAllocation base.mem.nextAllocId base.mem.allocations = none)
    (far : Exclusive.Away s u base.mem.nextAllocId) (mem : u.mem = s.mem)
    (roots : u.allocRootTags = s.allocRootTags) (tags : u.memTags = s.memTags)
    (caller : u.callerMem = s.callerMem) (fresh : s.nextTag ≤ u.nextTag)
    (next : s.nextFrameId ≤ u.nextFrameId) :
    Snapshot a base child bs u := by
  refine ⟨h.grows.away gone far mem roots tags fresh,mem.trans h.mem,caller.trans h.caller,
    by rw [roots,h.root],?_,Nat.le_trans h.next next⟩
  unfold ClosureWord
  rw [mem,tags]
  exact h.word

theorem Snapshot.find (h : Snapshot a base child bs s) (safe : Restorable a origin base) :
    findAllocation base.mem.nextAllocId s.mem.allocations =
      some (stackAlloc base.mem envLayout bs true) := by
  rw [h.mem,ProgramExec.find_extend safe.restored.2.1]

private theorem recorded (a : Arguments) (id t k off : Nat) (diff : k ≠ id) (tags : List MemPtrTag) :
    tbLookupMemTag k off (tbRecordValTags id 0 closureTy a.closure (.seq [.ptrTag (some t)]) tags) =
      tbLookupMemTag k off tags := by
  change tbLookupMemTag k off (⟨id,0,t⟩ :: tags) = _
  rw [tbLookupMemTag,no_beq (Ne.symm diff)]
  rfl

theorem env_store (src : Source base a.handle fmt raw n) (safe : Restorable a origin base)
    (ref : Ref base accessorStruct a.handle child) :
    ∃ bs ls ts s,
      promoteLocalToMemoryTb [closureTy] [live a.closure] [.seq [child]] base 0 =
        .ok (closureTy, ⟨base.mem.nextAllocId,0⟩, ls, ts, s) ∧
      bs.length = 8 ∧ Snapshot a base child bs s ∧
      Exclusive.Owns s base.mem.nextAllocId base.nextTag ∧
      s.tbState.frames = base.tbState.frames := by
  let ⟨t,same⟩ := tag_present src ref
  subst child
  let ⟨bytes,encode,len,decode⟩ := src.encodes
  let id := base.mem.nextAllocId
  let tag := TbTagVal.ptrTag (some t)
  let s := packed base envLayout closureTy a.closure (.seq [tag]) bytes
  let place := Promotion.slot base.mem
  let ls := [LocalSlot.indirect place]
  have promo : promoteLocalToMemoryTb [closureTy] [live a.closure] [.seq [tag]] base 0 =
      .ok (closureTy,place,ls,[.none],s) :=
    Promotion.promote safe.free rfl encode len (Nat.succ_pos 7) rfl rfl rfl rfl rfl
  have grow : Grows base s := .pack safe.free (fun i off => recorded a id t i off)
  have root : tbLookupRootTag id s.allocRootTags = some base.nextTag := by
    change tbLookupRootTag id ((id,base.nextTag) :: base.allocRootTags) = _
    rw [tbLookupRootTag,nat_beq_refl]
    rfl
  have read : Stored s.mem id 0 accessor a.handle := by
    refine ⟨stackAlloc base.mem envLayout bytes true,
      ⟨ProgramExec.find_extend safe.restored.2.1 _ _ _,rfl,Nat.le_of_eq len.symm,rfl⟩,?_,rfl⟩
    change decodeValV2 .little accessor ((bytes.drop 0).take 8) = _
    rw [List.drop_zero,← len,ProgramExec.take_all]
    exact decode
  have tagged : tbReadValTags id 0 accessor a.handle s.memTags = tag := by
    let old := tbClearMemTagsRange id 0 8 base.memTags
    change TbTagVal.ptrTag (tbLookupMemTag id 0 (⟨id,0,t⟩ :: old)) = _
    rw [tbLookupMemTag,nat_beq_refl]
    rfl
  exact ⟨bytes,ls,[.none],s,promo,len,⟨grow,rfl,rfl,root,⟨read,tagged⟩,Nat.le_refl _⟩,
    Exclusive.owns_initial base envLayout rfl,rfl⟩

end Removals
