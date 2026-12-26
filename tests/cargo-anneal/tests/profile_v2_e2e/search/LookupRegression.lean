-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Lookup
public import BranchExample

@[expose] public section

namespace PinnedLookup.Example
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Anneal.Redb.LookupPath
open Branch.Regression (lane)

/-!
One branch and three nonempty leaves. The query [2] falls between
separators [1] and [3], so the successful lookup must descend into the
middle leaf and recover its byte [42]. The service hypothesis supplies
a real admitted TB invocation for all four pages.
-/

abbrev top := Branch.Regression.sample false
abbrev fmt := top.fmt
abbrev row (k v : UInt8) : List Entry := [([k],[v])]
abbrev raw (k v : UInt8) : Bytes := [1,0,1,0,13,0,0,0,14,0,0,0,k,v]
abbrev contents : List Entry := row 1 10 ++ (row 2 42 ++ row 4 90)
def store (p : PageNo) : Option Bytes :=
  if Nat.beq p 0 then some top.raw
  else if Nat.beq p 5 then some (raw 1 10)
  else if Nat.beq p 7 then some (raw 2 42)
  else if Nat.beq p 9 then some (raw 4 90)
  else none

private theorem fits (k v : UInt8) : LeafFits fmt (raw k v) (row k v) :=
  ⟨(fun bad => by cases bad),(by decide : 1 ≤ 65535),fun _ _ => ⟨True.intro,True.intro⟩,Nat.le_refl 14⟩

private theorem ordered (k v : UInt8) : Ascending byteSlices (row k v) :=
  .cons (fun _ h => by cases h) .nil

theorem valid : ValidTree fmt byteSlices store (some 0) contents := by
  have low : Separates byteSlices (row 1 10) [1] (row 2 42 ++ row 4 90) := by
    constructor
    · intro x hx
      cases hx with
      | head => rfl
      | tail _ bad => cases bad
    · intro x hx
      cases hx with
      | head => rfl
      | tail _ rest =>
        cases rest with
        | head => rfl
        | tail _ bad => cases bad
  have high : Separates byteSlices (row 2 42) [3] (row 4 90) := by
    constructor <;> intro x hx <;> cases hx with
    | head => rfl
    | tail _ bad => cases bad
  have empty (i : Nat) : ¬i ∈ ([] : List PageNo) := fun h => by cases h
  have skip {i j : PageNo} {xs : List PageNo} (diff : i ≠ j) (miss : ¬i ∈ xs) :
      ¬i ∈ j :: xs := by
    intro h
    cases h with
    | head => exact diff rfl
    | tail _ next => exact miss next
  have pages : UniquePages [0,5,7,9] :=
    .cons (skip (by decide) (skip (by decide) (skip (by decide) (empty _))))
      (.cons (skip (by decide) (skip (by decide) (empty _)))
        (.cons (skip (by decide) (empty _)) (.cons (empty _) .nil)))
  have sizes : BranchFits fmt top.raw [[1],[3]] :=
    ⟨(fun bad => by cases bad),by decide,fun _ _ => True.intro,Nat.le_refl 90⟩
  refine ⟨1,_,pages,.branch (ps := [5,7,9]) rfl rfl sizes ?_⟩
  exact .join (.leaf rfl rfl (fits 1 10) (ordered 1 10))
    (.join (.leaf rfl rfl (fits 2 42) (ordered 2 42))
      (.leaf rfl rfl (fits 4 90) (ordered 4 90)) high) low

abbrev allocation (k v : UInt8) : Allocation :=
  ⟨1,3,.shared,List.replicate 32 (.init 0 none) ++ lane 56 (some 1) ++ lane 14 ++ lane 1 ++
    (raw k v ++ [2]).map (fun x => .init x none),true⟩

abbrev sample (k v : UInt8) : Search.Caller.Invocation :=
  ⟨⟨[allocation k v]⟩,1,0,⟨some 1,56,.isize⟩,14,⟨some 1,70,.isize⟩,1,
    fmt,raw k v,row k v,[2]⟩

noncomputable abbrev leaf := Search.leafMethod false fmt [2]
noncomputable abbrev branch := Branch.branchMethod false fmt [2]

private theorem admitted (p : PageNo) (k v : UInt8) :
    leaf.search.accepts p (raw k v) (sample k v).input := by
  let x := sample k v
  let a := allocation k v
  let m := entryMemoryWithCaller x.cm
  have base : SharedBorrow.InMemory m 1 0 56 3 a := ⟨rfl,rfl,Nat.le_add_right 56 15,rfl⟩
  have small : a.bytes.length < Nat.pow 2 64 := Nat.lt_of_le_of_lt
    (Nat.le_refl 71) (by decide)
  have same {id : Nat} {b : Allocation} (eq : some 1 = some id)
      (find : findAllocation id m.allocations = some b) : b = a := by
    cases eq
    exact (Option.some.inj (show some a = some b from find)).symm
  have plain {q : PtrVal} {l : UInt64} {xs : Bytes}
      (checked : sliceRefRawCheck m false 1 0 q l = .ok (some a))
      (id : q.allocId = some 1) (size : l.toNat = xs.length)
      (part : ((a.bytes.drop q.offsetBytes.toNat).take l.toNat) =
        xs.map (fun b => .init b none)) : PlainSlice m (q,l) xs := by
    refine ⟨?_,size,?_⟩
    · have init (ys : Bytes) : isSliceAllInit (ys.map (fun b => .init b none)) = true := by
        induction ys with
        | nil => rfl
        | cons _ _ ih => exact ih
      apply refValidInMem_of_sliceCheck (v := .slicePtr q l)
      change sliceFromRawPartsCheck m false 1 0 q l = _
      unfold sliceFromRawPartsCheck
      rw [checked]
      dsimp only
      rw [Nat.mul_one,part,init]
      rfl
    · intro i b eq find
      rw [same (id.symm.trans eq) find]
      exact part
  have checked (q : PtrVal) (l : UInt64) (ptr : q.allocId = some 1)
      (align : isAligned a q.offsetBytes.toNat 0 = true)
      (h : l.toNat < isizeMaxBytes) (bounds : q.offsetBytes.toNat + l.toNat ≤ 71) :
      sliceRefRawCheck m false 1 0 q l = .ok (some a) := by
    have bound : isInBounds a q.offsetBytes.toNat l.toNat = true := nat_ble_true bounds
    have find : findAllocation 1 m.allocations = some a := rfl
    unfold sliceRefRawCheck
    dsimp only
    rw [Nat.mul_one,nat_blt_true h,ptr]
    dsimp only
    rw [find]
    dsimp only
    rw [bound,align]
    rfl
  have data : PlainSlice m (x.p,x.len) (raw k v) :=
    plain (checked x.p x.len rfl (rfl : isAligned a 56 0 = true) (by decide : 14 < isizeMaxBytes) (by decide : 56+14 ≤ 71))
      rfl rfl rfl
  have query : PlainSlice m (x.q,x.l) [2] :=
    plain (checked x.q x.l rfl (rfl : isAligned a 70 0 = true) (by decide : 1 < isizeMaxBytes) (Nat.le_refl 71))
      rfl rfl rfl
  have rep : Search.Caller.Image m x.aid x.off x.fmt x.raw 1 x.p x.len := by
    refine ⟨⟨rfl,by decide,a,base,small,rfl,rfl⟩,⟨rfl,by decide,a,base,small,rfl,rfl⟩,
      ⟨rfl,by decide,a,base,small,rfl,rfl⟩,⟨a,base,small,rfl,rfl⟩,(fun _ h => by cases h),
      by decide,data,rfl,?_⟩
    intro id b eq find
    rw [same eq find]
    exact small
  let s := Search.Caller.start x.cm []
  let arg := Val.slicePtr x.q x.l
  have mem : s.mem = m := (SharedBorrow.rooted_preserves x.cm).1
  have view : Search.View s arg (tbStampValFromRoots s.allocRootTags arg) [2] := by
    refine ⟨⟨x.q,x.l,rfl,?_⟩,?_,rfl⟩
    · rw [mem]; exact query
    · exact Search.Caller.reference (cm := x.cm) (n := x.l) (lay := ⟨1,0⟩) rfl
        (Search.Caller.resident_byte query) []
  refine ⟨x,rfl,rfl,rfl,rfl,?_,(fun bad => by cases bad),rep,query,rfl⟩
  rw [← mem] at rep
  have args := Search.InputValid (s := s) rep.header view
  rw [mem] at args
  exact ⟨rfl,args.matching,args.refs,fun _ => args.disjoint,args.owned⟩

theorem available : Supplied fmt store byteSlices (some 0) contents leaf branch := by
  intro root h pages _ _ p bs node _ live decode
  have found {k v : UInt8} (read : some (raw k v) = some bs) :
      ∃ input : Query, (match node with | .leaf _ => leaf.search | .branch .. => branch.search).accepts p bs input := by
    cases Option.some.inj read
    have parsed : decodePage fmt (raw k v) = some (.leaf (row k v)) := rfl
    cases Option.some.inj (parsed.symm.trans decode)
    exact ⟨_,admitted p k v⟩
  unfold store at live
  cases zero : Nat.beq p 0 with
  | true =>
    rw [zero] at live
    cases Option.some.inj live
    let first := Branch.Regression.page false
    cases Option.some.inj (first.decoded.symm.trans decode)
    exact ⟨top.input,top,rfl,rfl,rfl,rfl,Nat.eq_of_beq_eq_true zero,
      Branch.Regression.accepted false,(fun bad => by cases bad),first.image,first.plain,
      first.check,first.decoded⟩
  | false =>
    rw [zero] at live
    cases left : Nat.beq p 5 with
    | true => rw [left] at live; exact found (k := 1) (v := 10) live
    | false =>
      rw [left] at live
      cases mid : Nat.beq p 7 with
      | true => rw [mid] at live; exact found (k := 2) (v := 42) live
      | false =>
        rw [mid] at live
        cases right : Nat.beq p 9 with
        | true => rw [right] at live; exact found (k := 4) (v := 90) live
        | false => rw [right] at live; cases live

theorem middle_child :
    ∃ length, Correct fmt store leaf branch (some 0) length (some [42]) :=
  PinnedLookup.lookup_exact false fmt [2] valid available

end PinnedLookup.Example
