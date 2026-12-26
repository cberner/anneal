-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafMakeReturn
public import RangeRead

@[expose] public section

namespace Search
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.LeafField (leaf)
open Insert (Make WidthsOk)
open Caller

namespace MakeEntry

variable {cm : CallerMemory} {p : PtrVal} {len : UInt64} {fmt : Layout}
  {raw : Bytes} {rows : List Entry}

theorem widths (fit : LeafFits fmt raw rows) (size : Fits raw.length) :
    WidthsOk fmt := by
  cases rows with
  | nil => exact False.elim (fit.1 rfl)
  | cons row rest =>
    let ⟨key,val⟩ := fit.2.2.1 row (.head _)
    have payload : Fits (payloadBytes (row :: rest)) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fit.2.2.2) size
    have bound : Fits (row.1.length + row.2.length) :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (payloadBytes rest)) payload
    refine ⟨?_,?_⟩
    · cases eq : fmt.keyWidth with
      | none => rfl
      | some n =>
        rw [eq] at key
        change row.1.length = n at key
        subst n
        exact Fits.option (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound)
    · cases eq : fmt.valueWidth with
      | none => rfl
      | some n =>
        rw [eq] at val
        change row.2.length = n at val
        subst n
        exact Fits.option (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound)

/-- The constructor reads the pair count from the original slice. The
result is determined without assuming any pre-existing accessor. -/
theorem new_exact (valid : validCallerMemory cm = true)
    (plain : PlainSlice (entryMemoryWithCaller cm) (p,len) raw)
    (check : checkValV2 (.slicePtr p len) slice = true)
    (limit : LimitedAt (entryMemoryWithCaller cm) p)
    (parsed : decodePage fmt raw = some (.leaf rows)) (fit : LeafFits fmt raw rows) :
    Caller.Returns Insert.prog ⟨args p len fmt,cm⟩ (contents fmt rows.length p len) := by
  have small : Fits raw.length := by rw [← plain.size]; exact u64_toNat_lt len
  have positive : 0 < raw.length := by
    cases raw with
    | nil => cases parsed
    | cons _ _ => exact Nat.succ_pos _
  have ok := widths fit small
  let ⟨s,t,start,page,top,caller,mem⟩ := enter valid plain check ok
  let a := source p len fmt t
  have bound : LimitedAt s.mem p := by rw [mem]; exact limit
  let ⟨u,y,steps,keep,ret⟩ := Insert.Make.new (a := a) page top.below bound ok (leaf_count parsed)
  have finish := final plain positive valid (keep.mem.trans mem)
    (keep.caller.trans caller) (keep.top top) ret fmt t rows.length
  let ⟨_,run⟩ := Steps.follow steps ⟨1,.done finish⟩
  exact SharedBorrow.Run.exact_result start run

end MakeEntry

namespace Caller

abbrev Invocation.construct (x : Invocation) : Query :=
  ⟨MakeEntry.args x.p x.len x.fmt,x.cm⟩

def Invocation.stored (x : Invocation) (v : Val) : Prop :=
  ∃ a, SharedBorrow.InMemory (entryMemoryWithCaller x.cm) x.aid x.off.toNat 56 3 a ∧
    decodeValV2 .little leaf ((a.bytes.drop x.off.toNat).take 56) = .ok (some v)

theorem Invocation.constructed (x : Invocation) (valid : validCallerMemory x.cm = true)
    (h : Image (entryMemoryWithCaller x.cm) x.aid x.off x.fmt x.raw
      (keys x.rows).length x.p x.len)
    (decoded : decodePage x.fmt x.raw = some (.leaf x.rows)) (fit : LeafFits x.fmt x.raw x.rows) :
    ∃ v, x.stored v ∧ Caller.Returns Insert.prog x.construct v := by
  rw [Removals.ValueRange.count] at h
  exact ⟨_,h.decode,MakeEntry.new_exact valid h.data h.check h.limit decoded fit⟩

end Caller
end Search
