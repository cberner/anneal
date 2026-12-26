-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadPayload

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {branch : Bool} {locals : List MirTy} {s : StateTb} {aid d i : Nat} {off : UInt64} {w : Option Nat}
  {t : TbTagVal} {ls : List LocalSlot} {ts : List TbTagVal}

theorem Width.alias (h : Width s.mem aid off d w (WidthRead.size branch))
    (shared : Shared s (WidthRead.base branch) (argument aid off) t) :
    Shared s widthTy (.ptr (widthPtr aid off d)) (.ptrTag (tbExtractPtrTag? t)) := by
  apply Shared.ptr (n := 16) rfl
  have range := WidthRead.asRange shared
  cases branch <;> cases range with
  | backed alloc parent tag find bound =>
    refine .backed alloc parent tag find ?_
    rw [h.offset]
    exact Nat.le_trans h.bound bound

theorem Width.address (h : Width s.mem aid off d w (WidthRead.size branch))
    (self : Trusted.MirSemantics.getElem? locals 1 = some (WidthRead.object branch))
    (field : projectMemoryLayoutV2 (WidthRead.base branch) [.field i widthTy] = .ok (widthTy,8*d))
    (slot : Trusted.MirSemantics.getElem? ls 1 = some (live (argument aid off)))
    (tag : Trusted.MirSemantics.getElem? ts 1 = some t) :
    placeAddrTb locals ls ts s 1 (widthPlace i).projection =
      .ok (widthTy, .shared, widthPtr aid off d, tbExtractPtrTag? t, ls, ts, s) := by
  let ⟨alloc, base, _⟩ := h.backing
  dsimp only [placeAddrTb, widthPlace]
  rw [slot]
  dsimp only [live]
  rw [tag]
  refine Eq.trans (b := (match (match projectMemoryLayoutV2 (WidthRead.base branch) [.field i widthTy] with
      | .ok (ty, delta) => Except.ok (ty, off.toNat + delta, s)
      | .error _ => projectMemoryPlaceTb s aid (tbExtractPtrTag? t) off.toNat (WidthRead.base branch) []
          [.field i widthTy]) with
    | .error k => Except.error k
    | .ok (ty, pos, u) =>
      match findAllocation aid u.mem.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live || !isInBounds a off.toNat (WidthRead.size branch) || !isAligned a off.toNat 3 then .error .undefined
        else .ok (ty,Mutability.shared,PtrVal.mk (some aid) (UInt64.ofNat pos) .isize,tbExtractPtrTag? t,ls,ts,u))) ?_ ?_
  · rw [self]
    cases branch <;> rfl
  rw [field]
  dsimp only
  have inside : isInBounds alloc off.toNat (WidthRead.size branch) = true := nat_ble_true base.bound
  rw [base.find]
  dsimp only
  rw [base.live, inside, base.aligned]
  rfl

theorem Width.project (h : Width s.mem aid off d w (WidthRead.size branch)) (dst : Nat)
    (shared : Shared s (WidthRead.base branch) (argument aid off) t)
    (self : Trusted.MirSemantics.getElem? locals 1 = some (WidthRead.object branch))
    (field : projectMemoryLayoutV2 (WidthRead.base branch) [.field i widthTy] = .ok (widthTy,8*d))
    (aligned : pathIsUnderAlignedV2 (WidthRead.object branch) [.deref,.field i widthTy] = false)
    (slot : Trusted.MirSemantics.getElem? ls 1 = some (live (argument aid off)))
    (tag : Trusted.MirSemantics.getElem? ts 1 = some t) :
    ∃ u b, evalRvalueTb {} (some dst) locals ls ts s widthRef
      (.ref .shared (widthPlace i)) [] =
      .ok (.ptr (widthPtr aid off d), b, ls, ts, u) ∧ Stable s u ∧
        Shared u widthTy (.ptr (widthPtr aid off d)) b := by
  let ⟨u, b, step, keep, live⟩ := (h.alias shared).share
  refine ⟨u,b,?_,keep,live⟩
  change evalRefRvalueTb {} dst locals ls ts s widthRef .shared (widthPlace i) [] = _
  dsimp only [evalRefRvalueTb, widthPlace, tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2]
  rw [self]
  dsimp only [Option.getD]
  rw [ite_bool_false aligned]
  have addr := h.address self field slot tag
  dsimp only [widthPlace] at addr
  rw [addr]
  dsimp only
  have valid : refValidInMemTb s.mem .shared widthTy (.ptr (widthPtr aid off d)) {} none [] =
      .ok () := h.valid
  rw [show lookupLocalFacts dst [] = {} from rfl, show lookupPointeeSize dst [] = none from rfl,
    valid, step]
  rfl

end Search
