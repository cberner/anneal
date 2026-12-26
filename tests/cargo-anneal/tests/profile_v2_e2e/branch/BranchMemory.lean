-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchBuffer
public import Anneal.MirWp.V2Memory.Core

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field)

abbrev pageRef := MirTy.ref .shared pageImplTy
abbrev handlePlace : Place := ⟨1, [.deref, .field 0 arcTy]⟩

variable {s : StateTb} {aid : Nat} {off n : UInt64} {p : PtrVal}
  {raw : Bytes} {tv : TbTagVal}

private theorem plain_metadata : ∀ bytes : List AllocByte, tbBytesHaveNoProv bytes = true →
    anyByteHasProv bytes = false
  | [], _ => rfl
  | .uninit :: bs, h => plain_metadata bs h
  | .init _ none :: bs, h => plain_metadata bs h
  | .init _ (some _) :: _, h => by cases h

/-- The nominal Arc carries a slice pointer. The second word is plain
metadata by the captured field's provenance check. -/
private theorem arc_guard {bs : List AllocByte}
    (prov : tbValBytesProvOk (bs.take 16) (handle p n) arcTy = true)
    (valid : tbByteArcValid s.mem p n = true) :
    tbArcFieldsValid s.mem arcTy (handle p n) (bs.take 16) = true := by
  change (tbBytesHaveNoProv (((((bs.take 16).take 16).drop 8).take 8)) && true) = true at prov
  rw [V2Memory.Internal.list_take_take_le 16 16 _ (Nat.le_refl _), Bool.and_true] at prov
  change (true && !anyByteHasProv (((bs.take 16).drop 8).take 8) &&
    tbByteArcValid s.mem p n) = true
  rw [plain_metadata _ prov,valid]
  rfl

theorem Buffer.valid_arc (h : Buffer s aid off p n raw) :
    refValidInMemTb s.mem .shared arcTy (argument aid off) {} none [] = .ok () := by
  let ⟨a,base,_,decoded,prov⟩ := h.field.backing
  have inside : isInBounds a off.toNat 16 = true := nat_ble_true
    (Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 32) _) base.bound)
  have ok : checkRefAllocTb s.mem aid off.toNat 16 (some 3) .shared = .ok a := by
    unfold checkRefAllocTb
    rw [base.find]
    dsimp only
    rw [base.live,inside,base.aligned]
    rfl
  change (match checkRefAllocTb s.mem aid off.toNat 16 (some 3) .shared with
    | .error k => Except.error k
    | .ok b => tbDecodeOwnedValid s.mem false [aid] arcTy
        ((b.bytes.drop off.toNat).take 16)) = .ok ()
  rw [ok]
  change decodeValV2 .little arcTy ((a.bytes.drop off.toNat).take 16) = _ at decoded
  dsimp only [tbDecodeOwnedValid]
  rw [show profileV2TargetEndian = .little from rfl,decoded]
  dsimp only
  rw [arc_guard (s := s) (bs := a.bytes.drop off.toNat) prov h.valid]
  rfl

theorem page_range (h : Shared s pageImplTy (argument aid off) tv) :
    Range s (address aid off) tv 32 := by
  cases h with
  | ptr size range =>
    change some 32 = _ at size
    cases size
    exact range

theorem arc_alias (h : Shared s pageImplTy (argument aid off) tv) :
    Shared s arcTy (argument aid off) (.ptrTag (tbExtractPtrTag? tv)) := by
  refine .ptr (n := 16) rfl ?_
  cases page_range h with
  | backed alloc parent tag find bound =>
    exact .backed alloc parent tag find
      (Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 32) _) bound)

private theorem arc_address (h : Buffer s aid off p n raw) (tv : TbTagVal) :
    let ls := [unset,live (argument aid off),unset,unset]
    let ts := [TbTagVal.none,tv,.none,.none]
    placeAddrTb memoryBody.locals ls ts s 1 handlePlace.projection =
      .ok (arcTy,.shared,address aid off,tbExtractPtrTag? tv,ls,ts,s) := by
  let ⟨a,base,_⟩ := h.field.backing
  let ls := [unset,live (argument aid off),unset,unset]
  let ts := [TbTagVal.none,tv,.none,.none]
  change (match findAllocation aid s.mem.allocations with
    | none => Except.error FaultKind.undefined
    | some b =>
      if !b.live || !isInBounds b off.toNat 32 || !isAligned b off.toNat 3 then .error .undefined
      else .ok (arcTy,Mutability.shared,address aid (UInt64.ofNat off.toNat),
        tbExtractPtrTag? tv,ls,ts,s)) = _
  have inside : isInBounds a off.toNat 32 = true := nat_ble_true base.bound
  rw [base.find]
  dsimp only
  rw [base.live,inside,base.aligned,
    show UInt64.ofNat off.toNat = off from u64_eq_of_toNat_eq (u64_toNat_ofNat_of_lt (u64_toNat_lt _))]
  rfl

theorem Buffer.arc_ref (h : Buffer s aid off p n raw)
    (shared : Shared s pageImplTy (argument aid off) tv) :
    let ls := [unset,live (argument aid off),unset,unset]
    let ts := [TbTagVal.none,tv,.none,.none]
    ∃ u tag, evalRvalueTb {} (some 3) memoryBody.locals ls ts s arc
        (.ref .shared handlePlace) [] = .ok (argument aid off,tag,ls,ts,u) ∧
      Stable s u ∧ Shared u arcTy (argument aid off) tag := by
  let ⟨u,t,step,keep,live⟩ := (arc_alias shared).share
  refine ⟨u,t,?_,keep,live⟩
  have addr := arc_address h tv
  dsimp only [evalRvalueTb,evalRefRvalueTb,handlePlace,tbTouchIndexProjs,
    resolveIndexProjsV2,consResolvedProjV2]
  rw [show Trusted.MirSemantics.getElem? memoryBody.locals 1 = some pageRef from rfl]
  dsimp only [Option.getD]
  rw [ite_bool_false (show pathIsUnderAlignedV2 pageRef [.deref,.field 0 arcTy] = false from rfl)]
  dsimp only [handlePlace] at addr
  rw [addr]
  dsimp only
  rw [show lookupLocalFacts 3 [] = {} from rfl, show lookupPointeeSize 3 [] = none from rfl]
  have valid := h.valid_arc
  dsimp only [argument,address] at valid step ⊢
  rw [valid,step]
  rfl

end Branch

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Captured Search
open Anneal.Redb.LeafField (argument)
open Anneal.Redb

structure PageCall where
  entry : Nat
  k : Link
  id : Nat
  off : UInt64
  tag : TbTagVal

namespace PageCall

noncomputable abbrev prog (c : PageCall) := entryProgForBody program c.entry
abbrev page (c : PageCall) := argument c.id c.off
abbrev slots (c : PageCall) (x y z : LocalSlot) := [x,live c.page,y,z]
abbrev tags (c : PageCall) (x y z : TbTagVal) := [x,c.tag,y,z]

abbrev begin (c : PageCall) (s : StateTb) :=
  c.k.atPc s memoryId 0 0 (c.slots unset dead dead) (c.tags .none .none .none)

abbrev prepare (c : PageCall) (s : StateTb) :=
  c.k.atPc s memoryId 0 2 (c.slots unset unset unset) (c.tags .none .none .none)

abbrev invoke (c : PageCall) (s : StateTb) (t : TbTagVal) :=
  c.k.atPc s memoryId 0 3 (c.slots unset unset (live c.page)) (c.tags .none .none t)

abbrev after (c : PageCall) (s : StateTb) (v : Val) (t : TbTagVal) :=
  c.k.atPc s memoryId 1 0 (c.slots unset (live v) unset) (c.tags .none t .none)

abbrev done (c : PageCall) (s : StateTb) (v : Val) (t : TbTagVal) :=
  c.k.atPc s memoryId 1 3 (c.slots (live v) dead dead) (c.tags t .none .none)

variable {c : PageCall} {s : StateTb} {n : UInt64} {p : PtrVal}
  {raw : Bytes} {tv : TbTagVal}

theorem project (h : Buffer s c.id c.off p n raw) (ref : Shared s pageImplTy c.page c.tag) :
    ∃ u t, Steps c.prog (c.begin s) (c.invoke u t) ∧ Stable s u ∧ Shared u arcTy c.page t := by
  have start : Steps c.prog (c.begin s) (c.prepare s) := Steps.move rfl (Steps.one rfl)
  have init : Stable s (c.prepare s) := overlay _ _
  let ⟨u,t,step,keep,loan⟩ := (h.keep init.toPreserve).arc_ref (ref.keep init.toPreserve)
  refine ⟨u,t,Steps.thenDo start (Steps.one ?_),init.trans keep,loan⟩
  exact statement (body := memoryBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl step (write_local rfl rfl rfl rfl) rfl)

theorem call (h : Buffer s c.id c.off p n raw) (ref : Shared s arcTy c.page tv)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, Steps c.prog (c.invoke s tv) (c.after u (data p n) t) ∧ Stable s u ∧
      View u (data p n) t raw := by
  have init : Stable s (c.invoke s tv) := overlay _ _
  let ⟨u,t,step,keep,page⟩ := (h.keep init.toPreserve).core (ref.keep init.toPreserve) below 2
  refine ⟨u,t,Steps.one ?_,init.trans keep,page⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl step
    (write_at page.check rfl rfl rfl rfl)

theorem finish (h : View s (data p n) tv raw) (c : PageCall) :
    ∃ u t, Steps c.prog (c.after s (data p n) tv) (c.done u (data p n) t) ∧
      Stable s u ∧ View u (data p n) t raw := by
  have loan : ∃ u t, Steps c.prog (c.after s (data p n) tv)
      (c.k.atPc u memoryId 1 1 (c.slots (live (data p n)) (live (data p n)) unset)
        (c.tags t tv .none)) ∧ Stable s u ∧ Ref u bytes (data p n) t := by
    exact borrow (ts' := fun t => c.tags t tv .none) h.ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,ref⟩ := loan
  exact ⟨u,t,Steps.thenDo step (Steps.move rfl (Steps.one rfl)),keep,h.retag keep.mem ref.live⟩

/-- Exact execution of the borrowed byte slice through the pinned
`PageImpl::memory` method, including both result reborrows. -/
theorem memory (h : Buffer s c.id c.off p n raw) (ref : Shared s pageImplTy c.page c.tag)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u t, Steps c.prog (c.begin s) (c.done u (data p n) t) ∧
      Stable s u ∧ View u (data p n) t raw := by
  let ⟨u,b,first,ku,loan⟩ := project (c := c) h ref
  have fresh : Below u.nextFrameId u.tbState.frames := by
    rw [ku.frames]
    exact fun f hf => Nat.lt_of_lt_of_le (below f hf) ku.next
  let ⟨w,t,middle,kw,view⟩ := call (c := c) (h.keep ku.toPreserve) loan fresh
  let ⟨z,r,last,kz,out⟩ := finish view c
  exact ⟨z,r,Steps.thenDo first (Steps.thenDo middle last),ku.trans (kw.trans kz),out⟩

end PageCall

end Branch
