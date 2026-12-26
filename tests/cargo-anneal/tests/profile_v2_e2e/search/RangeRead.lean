-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RangeResult

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

open Anneal.Redb.LookupPath
open Anneal.Redb.BinarySearch (valueAt keys readAt row_bound)
open Search.Caller (Image Invocation)

/-- The next Rust invocation uses exactly the receiver and caller memory
of the first one and consumes its returned index. -/
def requested (inp : Query) (i : Nat) : Query :=
  ⟨match inp.args with | recv :: _ => [recv,usize i] | [] => [],inp.callerMem⟩

def endpoints : Val → Option (Nat × Nat)
  | .adtVal 1 (.tuple [.tuple [.scalar a,.scalar b]]) => some (a.bits.toNat,b.bits.toNat)
  | _ => none

theorem unpack_pair {x y : Nat} (fx : Fits x) (fy : Fits y) :
    endpoints (result x y) = some (x,y) := by
  change some ((BitVec.ofNat 128 x).toNat,(BitVec.ofNat 128 y).toNat) = _
  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans fx (by decide)),
      bv_toNat_ofNat_of_lt (Nat.lt_trans fy (by decide))]

/-- There is no second call after a miss. A hit requires the real
value_range call and a valid byte interval in the same physical page. -/
inductive Extract (observe : Event) (inp : Query) (raw : Bytes) : Val → Option Bytes → Prop where
  | absent : Extract observe inp raw (.optionVal none) none
  | present (idx : ScalarVal) (ret : Val) (low high : Nat)
      (call : observe rangeMethod (requested inp idx.bits.toNat) ret)
      (read : endpoints ret = some (low,high))
      (ok : low ≤ high) (bound : high ≤ raw.length) :
      Extract observe inp raw (.optionVal (some (.scalar idx)))
        (some ((raw.drop low).take (high-low)))

theorem observed {input : Query} {raw : Bytes} {v : Val} {value : Option Bytes}
    (h : Extract Exact input raw v value) : Extract Observed input raw v value := by
  cases h with
  | absent => exact .absent
  | present i v a b call read le hi =>
    exact .present i v a b ((call.2.2 _).mpr rfl) read le hi

theorem count (xs : List Entry) : (keys xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem hit {x : Invocation} {i : Nat} {row : Entry}
    (valid : validCallerMemory x.cm = true)
    (image : Image (entryMemoryWithCaller x.cm) x.aid x.off x.fmt x.raw
      (keys x.rows).length x.p x.len)
    (decode : decodePage x.fmt x.raw = some (.leaf x.rows))
    (fit : LeafFits x.fmt x.raw x.rows) (atIndex : readAt x.rows i = some row) :
    Extract Exact x.input x.raw (.optionVal (some (usize i))) (some row.2) ∧
    ∀ found, Extract Observed x.input x.raw (.optionVal (some (usize i))) found →
      found = some row.2 := by
  rw [count] at image
  let ⟨lo,hi,run,fl,fh,le,limit,bytes⟩ := value_range_exact valid image decode fit atIndex
  have bound := Nat.lt_of_lt_of_le (row_bound atIndex) fit.2.1
  have same : (Retained.scalar i).bits.toNat = i :=
    bv_toNat_ofNat_of_lt (Nat.lt_trans bound (by decide))
  have invoke : Exact rangeMethod (requested x.input (Retained.scalar i).bits.toNat)
      (result lo hi) := by
    rw [same]
    exact run
  rw [bytes]
  refine ⟨.present _ _ _ _ invoke (unpack_pair fl fh) le limit,?_⟩
  intro found e
  cases e with
  | present _ ret a b call read =>
    have equal := invoke.unique call
    rw [equal,unpack_pair fl fh] at read
    cases read
    rfl

theorem extract {x : Invocation} {i : Option Nat} {value : Option Bytes}
    (valid : validCallerMemory x.cm = true)
    (image : Image (entryMemoryWithCaller x.cm) x.aid x.off x.fmt x.raw
      (keys x.rows).length x.p x.len)
    (decode : decodePage x.fmt x.raw = some (.leaf x.rows))
    (fit : LeafFits x.fmt x.raw x.rows) (atIndex : valueAt x.rows i = some value) :
    Extract Exact x.input x.raw (.optionVal (i.map usize)) value ∧
    ∀ found, Extract Observed x.input x.raw (.optionVal (i.map usize)) found → found = value := by
  cases i with
  | none =>
    change some none = some value at atIndex
    cases atIndex
    exact ⟨.absent,by intro _ h; cases h; rfl⟩
  | some i =>
    change (readAt x.rows i).map (fun e => some e.2) = some value at atIndex
    cases eq : readAt x.rows i with
    | none => rw [eq] at atIndex; cases atIndex
    | some row =>
      rw [eq] at atIndex
      cases atIndex
      exact hit (x := x) valid image decode fit eq

end Removals.ValueRange
