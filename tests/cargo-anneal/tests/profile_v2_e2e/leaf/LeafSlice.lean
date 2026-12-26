-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafArray

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev packedSlice (flow : Bool) (v : Val) : Val := .adtVal (if flow then 0 else 1) (.tuple [v])
abbrev packedTag (t : TbTagVal) := TbTagVal.some (.seq [t])
noncomputable abbrev packedTy (flow : Bool) := if flow then branchTy else optionalSliceTy

variable {s u : StateTb} {v : Val} {t b : TbTagVal} {raw : Bytes}

theorem packed_valid (page : View s v t raw) (flow : Bool) :
    checkValV2 (packedSlice flow v) (packedTy flow) = true := by
  cases flow <;> (
    change (checkValV2 v slice && true) = true
    rw [page.check]
    rfl)

theorem packed_retag (flow : Bool) {fid : Option Nat} {mode : MiriRetagMode} {writes : Bool}
    (loan : tbReborrowVal s fid mode writes slice v t {} none [] [] = .ok (u,b)) :
    tbReborrowVal s fid mode writes (packedTy flow) (packedSlice flow v) (packedTag t)
      {} none [] [] = .ok (u,packedTag b) := by
  cases flow <;> (
    change (match (match (match tbReborrowVal s fid mode writes slice v t {} none [] [] with
      | .error k => Except.error k
      | .ok (z, child) => .ok (z,[child])) with
      | .error k => Except.error k
      | .ok (z, children) => .ok (z,TbTagVal.seq children)) with
      | .error k => Except.error k
      | .ok (z, fields) => .ok (z,TbTagVal.some fields)) = _
    rw [loan])

theorem packed_enter (page : Shared s bytes v t) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u b, tbBeginTransientSliceCall {} {} s optionalSliceTy (packedSlice false v) (packedTag t)
        [] = .ok (s.nextFrameId,u,packedTag b) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ Shared u bytes v b := by
  let ⟨beginOk, pres, top⟩ := begin_frame below
  let ⟨u, child, step, keep, live, ready⟩ := (page.keep pres).enter top
  refine ⟨u, child, ?_, pres.trans keep, ready, live⟩
  dsimp only [tbBeginTransientSliceCall]
  rw [beginOk]
  dsimp only
  have re := packed_retag false step
  change (match tbReborrowVal (push s) (some s.nextFrameId) .fnEntry true (packedTy false)
      (packedSlice false v) (packedTag t) {} none [] [] with
    | .error k => Except.error k
    | .ok (z, tag) => .ok (s.nextFrameId,z,tag)) = _
  rw [re]

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {p : PtrVal} {len : UInt64} {s : StateTb} {tv : TbTagVal} {raw : Bytes}
  {x y : Nat}

abbrev indexOp := CoreCallOp.sliceIndexRange .shared byte

theorem index_memory {m : MemoryState} (plain : PlainSlice m (p,len) raw)
    (le : x ≤ y) (bound : y ≤ raw.length) :
    execCoreCallOpWithMemOutcome m indexOp
      [(slice, .slicePtr p len), (.range uint, halfOpen x y)] slice =
        .ok (portion p x y) m := by
  have fit := Nat.le_trans bound (Nat.le_of_eq plain.size.symm)
  have small := Nat.lt_of_le_of_lt fit (u64_toNat_lt _)
  have left := Nat.lt_of_le_of_lt le small
  have shift := ptrAddInMem_u8_of_sliceCheck x (sliceCheck_of_refValidInMem plain.valid)
    (Nat.le_trans le fit)
  change execSliceSubsliceOutcome m .shared .shared byte p len (UInt64.ofNat x).toNat
    (UInt64.ofNat y).toNat = _
  rw [toNat_uint64_ofNat_lt left, toNat_uint64_ofNat_lt small]
  unfold execSliceSubsliceOutcome
  rw [ite_bool_false (show (!isSizedNoRefV2Ty byte) = false from rfl),
    ite_bool_false (show (Mutability.beq .shared .shared && Mutability.beq .shared .mut) =
      false from rfl)]
  have valid : refValidInMem m .shared bytes (.slicePtr p len) = .ok () := plain.valid
  unfold bytes at valid
  rw [valid]
  dsimp only
  rw [nat_ble_true le, nat_ble_true fit, ite_bool_false (show (!true || !true) = false from rfl),
    show layoutOfTyV2 byte = some ⟨1,0⟩ from rfl]
  dsimp only
  rw [shift]

theorem get_memory {m : MemoryState} (plain : PlainSlice m (p,len) raw)
    (le : x ≤ y) (bound : y ≤ raw.length) :
    execSliceGetRange m byte
      [(slice, .slicePtr p len), (.range uint, halfOpen x y)] optionalSliceTy =
        .ok (packedSlice false (portion p x y)) m := by
  have source := index_memory plain le bound
  change execSliceSubsliceOutcome m .shared .shared byte p len (UInt64.ofNat x).toNat
    (UInt64.ofNat y).toNat = _ at source
  change (match execSliceSubsliceOutcome m .shared .shared byte p len (UInt64.ofNat x).toNat
      (UInt64.ofNat y).toNat with
    | .fault k => CoreCallOutcome.fault k
    | .panicked => .ok (.adtVal 0 (.tuple [])) m
    | .ok v m' => .ok (.adtVal 1 (.tuple [v])) m') = _
  rw [source]
  rfl

theorem get_core (page : View s (.slicePtr p len) tv raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem p)
    (le : x ≤ y) (bound : y ≤ raw.length) (dst : Nat) :
    ∃ (z : StateTb) (t : TbTagVal),
      execCoreCallTb {} dst {} s (.sliceGetRange byte)
        [(slice,.slicePtr p len),(.range uint,halfOpen x y)] [tv,.none] optionalSliceTy [] =
        (.ok (packedSlice false (portion p x y)) z.mem,packedTag t,z) ∧
      Stable s z ∧ View z (portion p x y) t ((raw.drop x).take (y-x)) := by
  let ⟨u, w, entry, keep, top, loan⟩ := transient page.live below
  have init := page.retag keep.mem loan
  have lim : LimitedAt u.mem p := by rw [keep.mem]; exact limit
  have piece := init.subslice_at lim le bound
  let ⟨k,t,retag,pres,valid⟩ := piece.live.share
  have wrap := packed_retag false retag
  let ⟨z,endOk,stable,last⟩ := endTransient (keep.trans pres.toPreserve) (pres.top top)
    (packedSlice false (portion p x y)) (packedTag t)
  let ⟨_,_,shape,plain⟩ := init.data
  cases shape
  have result := get_memory plain le bound
  refine ⟨z,t,?_,stable,(piece.retag pres.mem valid).keep last⟩
  dsimp only [execCoreCallTb,slice,bytes]
  rw [entry]
  dsimp only
  rw [result]
  change tbEndTransientSliceCall s.nextFrameId
    (match tbReborrowVal u none .default_ false (packedTy false)
        (packedSlice false (portion p x y)) (packedTag w) {} none [] [] with
      | .error e => (.fault e,.none,u)
      | .ok (z,t) => (.ok (packedSlice false (portion p x y)) z.mem,t,z)) = _
  rw [wrap]
  exact endOk

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s : StateTb} {v : Val} {t : TbTagVal} {raw : Bytes}

theorem try_payload (page : View s v t raw) : tryPayloadValidV2 s.mem slice v = true := by
  let ⟨p,len,eq,plain⟩ := page.data
  subst v
  have valid : refsValidInMem s.mem slice (.slicePtr p len) = true := by
    change (match refValidInMem s.mem .shared bytes (.slicePtr p len) with
      | .ok () => true
      | .error _ => false) = _
    rw [plain.valid]
  unfold tryPayloadValidV2
  rw [valid]
  cases p with
  | mk aid off width => cases aid <;> rfl

theorem try_memory (page : View s v t raw) :
    execCoreCallOpWithMemOutcome s.mem (.tryBranchOption slice)
      [(optionalSliceTy,packedSlice false v)] branchTy = .ok (packedSlice true v) s.mem := by
  change CoreCallOutcome.ofExcept (if !tryPayloadValidV2 s.mem slice v then
      Except.error FaultKind.undefined else .ok (packedSlice true v,s.mem)) = _
  rw [try_payload page]
  rfl

theorem try_core (page : View s v t raw) (below : Below s.nextFrameId s.tbState.frames)
    (dst : Nat) :
    ∃ (z : StateTb) (b : TbTagVal),
      execCoreCallTb {} dst {} s (.tryBranchOption slice)
        [(optionalSliceTy,packedSlice false v)] [packedTag t] branchTy [] =
        (.ok (packedSlice true v) z.mem,packedTag b,z) ∧ Stable s z ∧ View z v b raw := by
  let ⟨u, w, entry, keep, top, loan⟩ := packed_enter page.live below
  have init := page.retag keep.mem loan
  let ⟨k,b,retag,pres,valid⟩ := init.live.share
  have wrap := packed_retag true retag
  let ⟨z,endOk,stable,last⟩ := endTransient (keep.trans pres.toPreserve) (pres.top top)
    (packedSlice true v) (packedTag b)
  refine ⟨z,b,?_,stable,(init.retag pres.mem valid).keep last⟩
  change (match tbBeginTransientSliceCall {} {} s optionalSliceTy (packedSlice false v)
      (packedTag t) [] with
    | .error k => (CoreCallOutcome.fault k,TbTagVal.none,s)
    | .ok (fid,st,tag) =>
      tbEndTransientSliceCall fid
        (match execCoreCallOpWithMemOutcome st.mem (.tryBranchOption slice)
          [(optionalSliceTy,packedSlice false v)] branchTy with
        | .fault k => (.fault k,.none,st)
        | .panicked => (.fault .unsupported,.none,st)
        | .ok (.adtVal 0 fields) mem =>
          match tbReborrowVal {st with mem := mem} none .default_ false branchTy
              (.adtVal 0 fields) tag {} none [] [] with
          | .error k => (.fault k,.none,st)
          | .ok (u, child) => (.ok (.adtVal 0 fields) u.mem,child,u)
        | .ok val mem => (.ok val mem,.none,st))) = _
  rw [entry]
  dsimp only
  rw [try_memory init]
  change tbEndTransientSliceCall s.nextFrameId
    (match tbReborrowVal u none .default_ false (packedTy true)
        (packedSlice true v) (packedTag w) {} none [] [] with
      | .error e => (.fault e,.none,u)
      | .ok (z,t) => (.ok (packedSlice true v) z.mem,t,z)) = _
  rw [wrap]
  exact endOk

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

theorem use_slice {s : StateTb} {v : Val} {t : TbTagVal} {raw : Bytes}
    {tys : List MirTy} {ls : List LocalSlot} {ts : List TbTagVal} {op : Operand}
    (view : View s v t raw) (dst : Nat)
    (operand : evalOperandToSlotTb tys ls ts s op = .ok (slice,some v,t,ls,ts,s)) :
    ∃ u w, evalRvalueTb {} (some dst) tys ls ts s slice (.useRetag op) [] =
      .ok (v,w,ls,ts,u) ∧ Stable s u ∧ View u v w raw := by
  let ⟨u,w,share,keep,fresh⟩ := view.live.share
  have ok : refsValidInMemTb s.mem slice v (lookupLocalFacts dst [])
      (lookupPointeeSize dst []) [] [] = .ok () := view.ref.valid
  refine ⟨u,w,?_,keep,view.retag keep.mem fresh⟩
  dsimp only [evalRvalueTb]
  rw [operand]
  dsimp only
  rw [ok]
  dsimp only
  have step : tbReborrowVal s none .default_ false slice v t (lookupLocalFacts dst [])
      (lookupPointeeSize dst []) [] [] = .ok (u,w) := share
  rw [step]
  rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {p : PtrVal} {len : UInt64} {s : StateTb} {tv : TbTagVal} {raw : Bytes}
  {x y : Nat}

theorem index_at (page : View s (.slicePtr p len) tv raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem p)
    (le : x ≤ y) (bound : y ≤ raw.length) (dst : Nat) :
    ∃ (z : StateTb) (key : Val) (t : TbTagVal),
      execCoreCallTb {} dst {} s indexOp [(slice,.slicePtr p len), (.range uint, halfOpen x y)]
        [tv,.none] slice [] = (.ok key z.mem,t,z) ∧
      Stable s z ∧ View z key t ((raw.drop x).take (y-x)) := by
  let ⟨_, _, shape, plain⟩ := page.data
  cases shape
  let ⟨u, w, entry, keep, top, loan⟩ := transient page.live below
  have init := page.retag keep.mem loan
  have lim : LimitedAt u.mem p := by rw [keep.mem]; exact limit
  have piece := init.subslice_at lim le bound
  let ⟨k, t, retag, pres, valid⟩ := piece.live.share
  let ⟨z, endOk, stable, last⟩ := endTransient (keep.trans pres.toPreserve) (pres.top top)
    (portion p x y) t
  have result := index_memory plain le bound
  rw [← keep.mem] at result
  refine ⟨z, portion p x y, t, ?_, stable, (piece.retag pres.mem valid).keep last⟩
  dsimp only [execCoreCallTb, indexOp, slice, bytes]
  rw [entry]
  dsimp only
  rw [result]
  dsimp only
  change tbEndTransientSliceCall s.nextFrameId (match tbReborrowVal u none .default_ false
      (.ref .shared bytes) (portion p x y) w {} none [] [] with
    | .error e => (.fault e,.none,u)
    | .ok (z,t) => (.ok (portion p x y) z.mem,t,z)) = _
  rw [retag]
  exact endOk

end Search
