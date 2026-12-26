-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase
public import MemoryIds

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field)
open Anneal.Redb.KeyOrder

/-- The Arc handle holds a provenance-bearing pointer to ArcInner. The
observable byte slice starts after both counters. Reading the Arc does
not require the bytes of those counters to be frozen. -/
abbrev handle (p : PtrVal) (n : UInt64) := Val.tuple [.slicePtr p n]
abbrev data (p : PtrVal) (n : UInt64) := Val.slicePtr (advance p 16) n
abbrev address (aid : Nat) (off : UInt64) : PtrVal := ⟨some aid,off,.isize⟩

structure Buffer (s : StateTb) (aid : Nat) (off : UInt64) (p : PtrVal) (n : UInt64)
    (raw : Bytes) : Prop where
  field : Field s.mem aid off 0 16 arcTy (handle p n) 32
  valid : tbByteArcValid s.mem p n = true
  plain : PlainSlice s.mem (advance p 16,n) raw
  check : checkValV2 (data p n) slice = true
  inner : ∃ i t a, p.allocId = some i ∧ tbLookupMemTag aid off.toNat s.memTags = some t ∧
    Tag s i t ∧ findAllocation i s.mem.allocations = some a ∧ Fits a.bytes.length ∧
    p.offsetBytes.toNat + tbByteArcSize n ≤ a.bytes.length

variable {s u : StateTb} {aid : Nat} {off n : UInt64} {p : PtrVal}
  {raw : Bytes} {tv : TbTagVal}

theorem Buffer.keep (h : Buffer s aid off p n raw) (pres : Preserve s u) :
    Buffer u aid off p n raw := by
  let ⟨i,t,a,alloc,stored,tag,find,fit,inside⟩ := h.inner
  refine ⟨by rw [pres.mem]; exact h.field,by rw [pres.mem]; exact h.valid,
    by rw [pres.mem]; exact h.plain,h.check,i,t,a,alloc,?_,pres.tags tag,?_,fit,inside⟩
  · rw [pres.stored,stored]
  · rw [pres.mem,find]

theorem Buffer.limit (h : Buffer s aid off p n raw) : LimitedAt s.mem (advance p 16) := by
  let ⟨i,_,a,alloc,_,_,find,fit,_⟩ := h.inner
  intro id b atId lookup
  change p.allocId = some id at atId
  rw [alloc] at atId
  cases atId
  rw [find] at lookup
  cases lookup
  exact fit

private theorem padded (n : Nat) : n ≤ (n+7)/8 * 8 := by
  have mod : (n+7)%8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (n+7) (by decide))
  rw [Nat.mul_comm]
  apply Nat.le_of_add_le_add_left (a := 7)
  have le := Nat.add_le_add_right mod (8*((n+7)/8))
  rw [Nat.mod_add_div] at le
  rw [Nat.add_comm 7 n]
  exact le

private theorem payload {a : Allocation} (fit : Fits a.bytes.length)
    (inside : p.offsetBytes.toNat + tbByteArcSize n ≤ a.bytes.length) :
    (advance p 16).offsetBytes.toNat + n.toNat ≤ a.bytes.length := by
  have bound := Nat.le_trans
    (Nat.add_le_add_left (Nat.add_le_add_left (padded n.toNat) 16) p.offsetBytes.toNat) inside
  rw [← Nat.add_assoc] at bound
  have small := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_right _ n.toNat) bound) fit
  unfold advance
  dsimp only
  rw [toNat_uint64_ofNat_lt small]
  exact bound

theorem Buffer.borrow (h : Buffer s aid off p n raw) :
    ∃ u, tbReborrowOnePtr s none .default_ false .shared false p
        (.ptrTag (tbLookupMemTag aid off.toNat s.memTags))
        (ReadTree.bufferFacts ((n.toNat+7)/8*8)) (tbByteArcSize n) =
      .ok (u,.ptrTag (some s.nextTag)) ∧ Stable s u ∧
      View u (data p n) (.ptrTag (some s.nextTag)) raw := by
  let ⟨i,t,a,alloc,stored,tag,find,fit,inside⟩ := h.inner
  let ⟨u,result,pres,fresh⟩ := reborrow_buffer (n := (n.toNat+7)/8*8)
    (tv := .ptrTag (tbLookupMemTag aid off.toNat s.memTags))
    tag alloc stored find inside false
  refine ⟨u,result,pres,⟨_,_,rfl,by rw [pres.mem]; exact h.plain⟩,?_,h.check⟩
  refine .slice (n := n.toNat) ?_ (.backed alloc rfl fresh.plain ?_ (payload fit inside))
  · change some (n.toNat * 1) = _
    rw [Nat.mul_one]
  · rw [pres.mem,find]

end Branch

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Captured Search
open Anneal.Redb.LeafField (argument Field)
open Anneal.Redb

abbrev arc := MirTy.ref .shared arcTy

variable {s : StateTb} {aid : Nat} {off n : UInt64} {p : PtrVal}
  {raw : Bytes} {tv : TbTagVal}

theorem arc_range (h : Shared s arcTy (argument aid off) tv) :
    Range s (address aid off) tv 16 := by
  cases h with
  | ptr size range =>
    change some 16 = _ at size
    cases size
    exact range

theorem Buffer.borrow_inner (h : Buffer s aid off p n raw)
    (shared : Shared s arcTy (argument aid off) tv) :
    ∃ u owner tag, tbBorrowByteArcInner s arcTy (address aid off) tv = .ok (u,p,n,owner,tag) ∧
      Stable s u ∧ View u (data p n) tag raw := by
  let ⟨w,touch,pres⟩ := (arc_range shared).read (start := off.toNat) (width := 16)
    (Nat.le_refl _)
  let mem := h.keep pres.toPreserve
  have load : loadIndirectV2 w.mem arcTy ⟨aid,off.toNat⟩ = .ok (some (handle p n)) :=
    mem.field.load
  have prov : tbCheckMemProvOk w.mem aid off.toNat 16 arcTy (handle p n) = true := by
    let ⟨a,base,_,_,ok⟩ := mem.field.backing
    unfold tbCheckMemProvOk
    rw [base.find]
    exact ok
  let ⟨u,borrow,stable,page⟩ := mem.borrow
  let owner := TbTagVal.ptrTag (tbLookupMemTag aid off.toNat w.memTags)
  refine ⟨u,owner,_,?_,pres.trans stable,page⟩
  unfold tbBorrowByteArcInner
  rw [show isByteArcTb arcTy = true from rfl,ite_bool_false (show (!true) = false from rfl)]
  dsimp only [address] at touch ⊢
  rw [touch]
  dsimp only
  rw [load]
  dsimp only [handle] at prov ⊢
  rw [prov,mem.valid,ite_bool_false (show (!true) = false from rfl)]
  change (match tbReborrowOnePtr w none .default_ false .shared false p
      (.ptrTag (tbLookupMemTag aid off.toNat w.memTags))
      (ReadTree.bufferFacts ((n.toNat+7)/8*8)) (tbByteArcSize n) with
    | .error k => Except.error k
    | .ok (z,child) => .ok (z,p,n,owner,child)) = _
  rw [borrow]

theorem Buffer.read (h : Buffer s aid off p n raw) (shared : Shared s arcTy (argument aid off) tv) :
    ∃ u tag, tbReadByteArc s arcTy (address aid off) tv = .ok (u,data p n,tag) ∧
      Stable s u ∧ View u (data p n) tag raw := by
  let ⟨u,owner,tag,step,same,view⟩ := h.borrow_inner shared
  refine ⟨u,tag,?_,same,view⟩
  unfold tbReadByteArc
  rw [step]

theorem Buffer.core (h : Buffer s aid off p n raw)
    (shared : Shared s arcTy (argument aid off) tv) (below : Below s.nextFrameId s.tbState.frames)
    (dst : Nat) :
    ∃ (u : StateTb) (t : TbTagVal), execCoreCallTb {} dst {} s .arcAsBytes
        [(arc,argument aid off)] [tv] slice [] = (.ok (data p n) u.mem,t,u) ∧
      Stable s u ∧ View u (data p n) t raw := by
  let ⟨w,b,enter,pres,top,loan⟩ := transient shared below
  let ⟨z,r,observe,stable,page⟩ := (h.keep pres).read loan
  let ⟨v,t,borrow,keep,sliceLive⟩ := page.live.share
  have step := stable.trans keep
  let ⟨u,endOk,after,last⟩ := endTransient (pres.trans step.toPreserve)
    (step.top top) (data p n) t
  refine ⟨u,t,?_,after,(page.retag keep.mem sliceLive).keep last⟩
  change (match tbBeginTransientSliceCall {} {} s arc (argument aid off) tv [] with
    | .error k => (CoreCallOutcome.fault k,TbTagVal.none,s)
    | .ok (fid,st,tag) => tbEndTransientSliceCall fid
      (match tbReadByteArc st arcTy (address aid off) tag with
       | .error k => (.fault k,.none,st)
       | .ok (st',out,t') =>
         match tbReborrowVal st' none .default_ false slice out t' {} none [] [] with
         | .error k => (.fault k,.none,st')
         | .ok (st'',tag') => (.ok out st''.mem,tag',st''))) = _
  rw [enter]
  dsimp only
  rw [observe]
  dsimp only
  rw [borrow]
  exact endOk

end Branch
