-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchRequest

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder

namespace Regression

-- A two-separator page with child page numbers 5, 7 and 9. The query
-- points into the Arc payload. In the fixed case, the byte order of 255
-- and 256 is opposite their numeric order.
abbrev low : Bytes := [255,0,0,0,0,0,0,0]
abbrev high : Bytes := [0,1,0,0,0,0,0,0]
abbrev raw (fixed : Bool) : Bytes :=
  [2,0,2,0] ++ List.replicate 52 0 ++
    [5,0,0,0,0,0,0,0, 7,0,0,0,0,0,0,0, 9,0,0,0,0,0,0,0] ++
    if fixed then low ++ high else [89,0,0,0,90,0,0,0,1,3]

abbrev lane (x : UInt8) (a : Option Nat := none) : List AllocByte :=
  [.init x a] ++ List.replicate 7 (.init 0 a)

-- Two disjoint objects share a single allocation.
abbrev outer (fixed : Bool) : Allocation :=
  ⟨1,3,.shared,(if fixed then lane 1 ++ lane 8 else lane 0 ++ lane 0) ++
    lane 32 (some 1) ++ lane 2 ++ lane 0 (some 2) ++
    lane (if fixed then 96 else 90) ++ lane 0 ++ lane 0,true⟩
abbrev inner (fixed : Bool) : Allocation :=
  ⟨2,3,.shared,lane 1 ++ lane 1 ++ (raw fixed).map (fun x => .init x none) ++
    List.replicate (if fixed then 0 else 6) .uninit,true⟩

abbrev sample (fixed : Bool) : Invocation :=
  ⟨⟨[outer fixed,inner fixed]⟩,⟨1,0,1,32,0,2,0,if fixed then 96 else 90⟩,
    ⟨some 2,if fixed then 96 else 16,.isize⟩,if fixed then 8 else 1,
    ⟨4096,by decide,if fixed then some 8 else none,none⟩,raw fixed,[5,7,9],
    if fixed then [low,high] else [[1],[3]],if fixed then low else [2]⟩

private noncomputable abbrev memory (fixed : Bool) :=
  entryMemoryWithCaller (sample fixed).cm

private theorem same {fixed : Bool} {id : Nat} {a : Allocation} (eq : some 2 = some id)
    (find : findAllocation id (memory fixed).allocations = some a) : a = inner fixed := by
  cases eq
  exact (Option.some.inj (show some (inner fixed) = some a from find)).symm

private theorem ready {fixed : Bool} {p : PtrVal} {l : UInt64} {xs : Bytes}
    (small : l.toNat < isizeMaxBytes)
    (bound : p.offsetBytes.toNat+l.toNat ≤ (inner fixed).bytes.length)
    (align : isAligned (inner fixed) p.offsetBytes.toNat 0 = true)
    (id : p.allocId = some 2) (size : l.toNat = xs.length)
    (data : ((inner fixed).bytes.drop p.offsetBytes.toNat).take l.toNat =
      xs.map (fun x => .init x none)) :
    PlainSlice (memory fixed) (p,l) xs := by
  refine ⟨?_,size,?_⟩
  · have init (ys : Bytes) : isSliceAllInit (ys.map (fun x => .init x none)) = true := by
      induction ys with
      | nil => rfl
      | cons _ _ ih => exact ih
    have checked : sliceRefRawCheck (memory fixed) false 1 0 p l = .ok (some (inner fixed)) := by
      have len : Nat.blt l.toNat isizeMaxBytes = true := nat_blt_true small
      have range : isInBounds (inner fixed) p.offsetBytes.toNat l.toNat = true := nat_ble_true bound
      have find : findAllocation 2 (memory fixed).allocations = some (inner fixed) := rfl
      unfold sliceRefRawCheck
      dsimp only
      rw [Nat.mul_one,len,id]
      dsimp only
      rw [find]
      dsimp only
      rw [range,align]
      rfl
    apply refValidInMem_of_sliceCheck (v := .slicePtr p l)
    change sliceFromRawPartsCheck (memory fixed) false 1 0 p l = _
    unfold sliceFromRawPartsCheck
    rw [checked]
    dsimp only
    rw [Nat.mul_one,data,init]
    rfl
  · intro i a eq find
    rw [same (fixed := fixed) (id.symm.trans eq) find]
    exact data

theorem page (fixed : Bool) : Represents (sample fixed) (orderFor fixed) := by
  let x := sample fixed
  let m := memory fixed
  have ac : SharedBorrow.InMemory m 1 0 32 3 (outer fixed) :=
    ⟨rfl,rfl,by cases fixed <;> decide,rfl⟩
  have pg : SharedBorrow.InMemory m 1 32 32 3 (outer fixed) :=
    ⟨rfl,rfl,by cases fixed <;> decide,rfl⟩
  have small : (outer fixed).bytes.length < Nat.pow 2 64 := by cases fixed <;> decide
  have plain : PlainSlice m (advance x.d.ptr 16,x.d.len) x.raw := by
    refine ready (fixed := fixed) ?_ ?_ ?_ rfl ?_ ?_
    all_goals cases fixed <;> first | rfl | decide
  have query : PlainSlice m (x.q,x.l) x.query := by
    refine ready (fixed := fixed) ?_ ?_ ?_ rfl ?_ ?_
    all_goals cases fixed <;> first | rfl | decide
  have ordered : Sorted (orderFor fixed) x.ks := by
    cases fixed <;> (
      refine .cons ?_ (.cons (fun _ h => by cases h) .nil)
      intro y hy
      cases hy with
      | head => rfl
      | tail _ bad => cases bad)
  have width : ∀ n, x.fmt.keyWidth = some n → Fits n := by
    intro n h
    cases fixed with
    | false => cases h
    | true =>
      change some 8 = some n at h
      cases h
      unfold Fits
      decide
  refine ⟨?_,query,by cases fixed <;> rfl,by cases fixed <;> rfl,ordered⟩
  refine ⟨.inr (.inl (Nat.le_refl 32)),⟨rfl,by decide,outer fixed,ac,small,?_,?_⟩,
    ⟨rfl,by decide,outer fixed,ac,small,?_,?_⟩,⟨rfl,by decide,outer fixed,ac,small,?_,?_⟩,
    width,by cases fixed <;> decide,⟨rfl,by decide,outer fixed,pg,small,?_,?_⟩,
    ⟨outer fixed,pg,?_,?_⟩,?_,⟨inner fixed,rfl,rfl,?_,?_⟩,plain,?_⟩
  all_goals cases fixed <;> first | rfl | decide | unfold Fits; decide

theorem accepted (fixed : Bool) : ValidEntryArgsTb (Entry.entryBody fixed) (sample fixed).input := by
  let x := sample fixed
  have h := page fixed
  have ok : entryRefsValidTb {} (memory fixed) 1 Entry.types x.input.args [] = true := by
    let m := memory fixed
    change ((((match refValidInMemTb m .shared ty_4 x.d.accessor {} none [] with
      | .ok () => match tbEntryNestedRefsValid m receiver x.d.accessor with
        | .ok () => true | .error _ => false
      | .error _ => false) && true) &&
      (((match refValidInMem m .shared bytes (.slicePtr x.q x.l) with
        | .ok () => true | .error _ => false) && true) && true)) && true) = true
    rw [h.image.accessor_valid,h.image.nested,h.plain.valid]
    rfl
  cases fixed <;> exact ⟨rfl,rfl,ok,fun _ => rfl,rfl⟩

end Regression
end Branch
