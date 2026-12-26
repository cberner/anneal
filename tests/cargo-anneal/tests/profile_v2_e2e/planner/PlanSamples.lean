-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanWitness

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

open Anneal.Redb.KeyOrder

namespace Witness

variable {fixed : Bool}

private theorem same {id : Nat} {a : Allocation} (alloc : p.allocId = some id)
    (find : findAllocation id (memory fixed).allocations = some a) : a = page fixed := by
  change some 1 = some id at alloc
  cases alloc
  exact (Option.some.inj (show some (page fixed) = some a from find)).symm

private theorem valid_ref {r : Except FaultKind Unit}
    (ok : (match r with | .ok _ => true | .error _ => false) = true) :
    r = .ok () := by
  cases r with
  | ok => rfl
  | error => cases ok

private theorem all_bytes {n : Nat} (xs : List AllocByte) (h : n = xs.length) :
    xs.take n = xs := by
  subst n
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: xs.take xs.length = x :: xs
    rw [ih]

private theorem leaf {r : Option Anneal.Redb.Page} {xs : List Entry}
    (ok : (match r with | some (.leaf ys) => some ys | _ => none) = some xs) :
    r = some (.leaf xs) := by
  cases r with
  | none => cases ok
  | some page =>
    cases page with
    | leaf ys => cases ok; rfl
    | branch => cases ok

private theorem raw (fixed : Bool) : PlainSlice (memory fixed) (p,len fixed) (bytes fixed) := by
  refine ⟨?_,?_,?_⟩
  · apply valid_ref
    cases fixed <;> decide +kernel
  · cases fixed <;> decide +kernel
  · intro id a alloc find
    rw [same alloc find]
    change ((page fixed).bytes.drop 56).take (len fixed).toNat = _
    have drop : (page fixed).bytes.drop 56 = (bytes fixed).map (fun x => AllocByte.init x none) :=
      by cases fixed <;> rfl
    rw [drop]
    apply all_bytes
    cases fixed <;> decide +kernel

theorem pages (fixed : Bool) :
    (site fixed).Pages (caller fixed) (fmt fixed) (bytes fixed) (rows fixed) [0] p (len fixed) := by
  have base : SharedBorrow.InMemory (memory fixed) 1 0 56 3 (page fixed) :=
    ⟨rfl,rfl,by cases fixed <;> decide +kernel,rfl⟩
  have small : (page fixed).bytes.length < Nat.pow 2 64 := by cases fixed <;> decide +kernel
  have indexList : Buffer (memory fixed) q 0 [0] :=
    .inr ⟨4,index,rfl,⟨rfl,rfl,by decide,rfl⟩,by decide,rfl,rfl,True.intro⟩
  refine ⟨?_,?_,indexList,rfl⟩
  · refine ⟨⟨rfl,?_,page fixed,base,small,?_,?_⟩,
      ⟨rfl,?_,page fixed,base,small,?_,?_⟩,⟨rfl,?_,page fixed,base,small,?_,?_⟩,
      ⟨page fixed,base,small,?_,?_⟩,?_,?_,raw fixed,?_,?_⟩
    · decide
    · cases fixed <;> rfl
    · cases fixed <;> rfl
    · decide
    · cases fixed <;> rfl
    · cases fixed <;> rfl
    · decide
    · cases fixed <;> rfl
    · cases fixed <;> rfl
    · cases fixed <;> rfl
    · cases fixed <;> rfl
    · intro w eq
      cases fixed with
      | false => cases eq
      | true => cases eq; unfold Search.Fits; decide
    · cases fixed <;> decide
    · cases fixed <;> rfl
    · intro id a alloc find
      rw [same alloc find]
      exact small
  · apply leaf
    cases fixed <;> decide +kernel

theorem fit (fixed : Bool) : LeafFits (fmt fixed) (bytes fixed) (rows fixed) := by
  refine ⟨?_,?_,?_,?_⟩
  · cases fixed <;> decide
  · cases fixed <;> decide
  · intro x hx
    cases fixed with
    | false => exact ⟨True.intro,True.intro⟩
    | true =>
      cases hx with
      | head => exact ⟨rfl,rfl⟩
      | tail _ mem =>
        cases mem with
        | head => exact ⟨rfl,rfl⟩
        | tail _ bad => cases bad
  · cases fixed <;> decide +kernel

theorem ordered (fixed : Bool) : Retained.ValidIndices (rows fixed).length 0 [0] := by
  refine ⟨Nat.le_refl _,?_,True.intro⟩
  cases fixed <;> decide

end Witness
end Removals.Plan
