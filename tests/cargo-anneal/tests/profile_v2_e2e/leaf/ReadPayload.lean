-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadTags

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

/-- Both endpoint methods read a present width through a downcast.
The local and tag tails are scratch slots specific to each body. -/
structure WidthRead (branch : Bool := false) where
  isValue : Bool
  tys : List MirTy
  slots : List LocalSlot
  tags : List TbTagVal
  t : TbTagVal

namespace WidthRead

variable {branch : Bool}

/-- This layout is checked by reduction against the captured branch
accessor when instantiated for its separator widths. -/
abbrev branchPage :=
  let arc := MirTy.struct_ ⟨8589934593,16,3,[0]⟩ [.rawPtr .shared bytes]
  let no := MirTy.struct_ ⟨54299340,12,2,[0,4,8]⟩
    [.int .i32 false,.int .i32 false,.int .i8 false]
  MirTy.struct_ ⟨1305463978,32,3,[0,16]⟩ [arc,no]

abbrev base (branch : Bool) :=
  if branch then MirTy.struct_ ⟨1527537814,32,3,[16,24,0]⟩
      [.ref .shared branchPage,uint,widthTy]
    else leaf

abbrev size (branch : Bool) := if branch then 32 else 56
abbrev object (branch : Bool) := MirTy.ref .shared (base branch)

theorem asRange {s : StateTb} {aid : Nat} {off : UInt64} {t : TbTagVal}
    (h : Shared s (base branch) (argument aid off) t) :
    Range s ⟨some aid,off,.isize⟩ t (size branch) := by
  cases branch with
  | false => exact accessor_range h
  | true =>
    cases h with
    | ptr size range =>
      change some 32 = _ at size
      cases size
      exact range

abbrev index (r : WidthRead branch) : Nat := if branch then 2 else if r.isValue then 2 else 1
abbrev delta (r : WidthRead branch) : Nat := if branch then 0 else if r.isValue then 2 else 0
abbrev path (r : WidthRead branch) : List ProjectionElem := [.field r.index widthTy,.downcast 1,.field 0 uint]
abbrev place (r : WidthRead branch) : Place := ⟨1,.deref :: r.path⟩
abbrev locals (r : WidthRead branch) := [.option uint,(object branch)] ++ r.tys
abbrev frame (r : WidthRead branch) (v : Val) := [unset,live v] ++ r.slots
abbrev localTags (r : WidthRead branch) := [TbTagVal.none,r.t] ++ r.tags

variable {m : MemoryState} {s : StateTb} {aid width : Nat} {off : UInt64} {t : TbTagVal}
  {r : WidthRead branch}
theorem payload_pos (h : Width m aid off r.delta (some width) (size branch)) :
    projectMemoryPlaceV2 m aid off.toNat (base branch) [] r.path = .ok (uint, startByte off (r.delta+1)) := by
  have load := h.load
  rw [h.offset] at load
  refine Eq.trans (b := (match loadIndirectV2 m widthTy ⟨aid,startByte off r.delta⟩ with
    | .error k => Except.error k
    | .ok (some (.optionVal (some _))) => .ok (uint,startByte off (r.delta+1))
    | .ok (some (.optionVal none)) | .ok none => .error .unsupported
    | .ok (some _) => .error .unsupported)) ?_ ?_
  · cases r with
    | mk v _ _ _ _ => cases branch <;> cases v <;> rfl
  rw [load]
  rfl

theorem payload_pos_tb (h : Width s.mem aid off r.delta (some width) (size branch))
    (shared : Shared s (base branch) (argument aid off) t) :
    ∃ u, projectMemoryPlaceTb s aid (tbExtractPtrTag? t) off.toNat (base branch) [] r.path =
      .ok (uint, startByte off (r.delta+1),u) ∧ Stable s u := by
  let ⟨u,tag,keep⟩ := downcast_read_range h (asRange shared)
  refine ⟨u,?_,keep⟩
  refine Eq.trans (b := (match tbDowncastOptionTag s aid (startByte off r.delta) (tbExtractPtrTag? t) uint 8 with
    | .error k => Except.error k
    | .ok z => .ok (uint,startByte off (r.delta+1),z))) ?_ ?_
  · cases r with
    | mk v _ _ _ _ => cases branch <;> cases v <;> rfl
  rw [tag]

theorem payload_read (h : Width m aid off r.delta (some width) (size branch))
    (field : Field m aid off (r.delta+1) 8 uint (usize width) (size branch)) :
    let ls := r.frame (argument aid off)
    readPlaceV2 r.locals ls m false r.place =
      .ok (uint,some (usize width),ls,m) := by
  let ls := r.frame (argument aid off)
  refine Eq.trans (b := (match projectMemoryPlaceV2 m aid off.toNat (base branch) [] r.path with
    | .error k => Except.error k
    | .ok (ty,pos) =>
      match layoutOfTyV2 ty, findAllocation aid m.allocations with
      | none,_ => .error .unsupported
      | _,none => .error .undefined
      | some lay, some a =>
        if !isAligned a off.toNat 3 || (true && (!a.live || !isInBounds a off.toNat (size branch))) ||
            (false && Nat.blt 0 lay.size && !a.live) || !Nat.blt pos (Nat.pow 2 64) then
          .error .undefined
        else match loadPlaceLeafAtV2 m (.rawPtr .shared (base branch)) r.place.projection
            ty ⟨aid,pos⟩ with
          | .error k => .error k
          | .ok val => .ok (ty,val,ls,m))) ?_ ?_
  · cases r with
    | mk v _ _ _ _ => cases branch <;> cases v <;> rfl
  rw [payload_pos (r := r) h]
  let ⟨a,base,_⟩ := field.backing
  have result := field.read ls
  unfold readField at result
  rw [base.find] at result
  dsimp only
  rw [base.find]
  cases r with
  | mk v _ _ _ _ => cases branch <;> cases v <;> exact result
theorem copy (r : WidthRead branch) (h : Width s.mem aid off r.delta (some width) (size branch))
    (field : Field s.mem aid off (r.delta+1) 8 uint (usize width) (size branch))
    (shared : Shared s (base branch) (argument aid off) r.t) :
    let ls := r.frame (argument aid off)
    ∃ z, evalOperandToSlotTb r.locals ls r.localTags s (.copy r.place) =
      .ok (uint, some (usize width), .none, ls, r.localTags, z) ∧ Stable s z := by
  let ls := r.frame (argument aid off)
  let t := tbExtractPtrTag? r.t
  let ⟨u,project,prior⟩ := payload_pos_tb (r := r) h shared
  have check : tbCheckDowncastProjs s (object branch) (live (argument aid off))
      (some (argument aid off, t)) r.place.projection = .ok u := by
    change (match projectMemoryPlaceTb s aid t off.toNat (base branch) [] r.path with
      | .error k => Except.error k
      | .ok (_,_,z) => .ok z) = _
    rw [project]
  have data : Width u.mem aid off r.delta (some width) (size branch) := by rw [prior.mem]; exact h
  have payload : Field u.mem aid off (r.delta+1) 8 uint (usize width) (size branch) := by rw [prior.mem]; exact field
  have loan := shared.keep prior.toPreserve
  let ⟨_,whereOk,_⟩ := payload_pos_tb (r := r) data loan
  let ⟨z,copy,keep⟩ := payload.copyRange (asRange loan) ls r.localTags
  unfold readFieldTb at copy
  rw [payload.read] at copy
  dsimp only at copy
  refine ⟨z,?_,prior.trans keep⟩
  change readPlaceTb r.locals ls r.localTags s false r.place = _
  dsimp only [readPlaceTb, place, path]
  rw [show Trusted.MirSemantics.getElem? r.locals 1 = some (object branch) from rfl,
    show Trusted.MirSemantics.getElem? ls 1 = some (live (argument aid off)) from rfl]
  dsimp only [live, object]
  rw [show Trusted.MirSemantics.getElem? r.localTags 1 = some r.t from rfl]
  dsimp only [Option.getD, readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2, consResolvedProjV2]
  dsimp only [place,path,object,live,t] at check
  rw [check]
  dsimp only
  have access := payload_read (r := r) data payload
  dsimp only [place,path] at access
  rw [access]
  dsimp only
  rw [whereOk]
  cases r with
  | mk v _ _ _ _ => cases branch <;> cases v <;> exact copy

end WidthRead

end Search
