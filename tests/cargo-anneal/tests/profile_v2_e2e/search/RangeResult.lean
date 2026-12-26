-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RangeEntry
public import RangeAnswer
public import SearchResult
public import Anneal.Redb.LookupPath

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

open Anneal.Redb.BinarySearch Anneal.Redb.LookupPath
open Search.Caller (Image)

noncomputable def rangeMethod : Method where
  program := prog
  metadata := tbProgramMeta
  accepts := fun _ _ inp => ValidEntryArgsTb body_17 inp

private theorem completed {cm : CallerMemory} {aid i x y : Nat} {off : UInt64}
    {s z : StateTb} {t : TbTagVal} (valid : validCallerMemory cm = true)
    (start : initStateTbWith prog tbProgramMeta ⟨inputs aid off i,cm⟩ =
      .ok (input (root aid off i t) s))
    (body : Steps prog (input (root aid off i t) s) (output (root aid off i t) z x y))
    (top : Top z 1 []) (mem : z.mem = entryMemoryWithCaller cm) (caller : z.callerMem = cm) :
    Exact rangeMethod ⟨inputs aid off i,cm⟩ (result x y) := by
  have final : Stable z (output (root aid off i t) z x y) := overlay _ _
  let slots := [live (result x y),live (argument aid off),word i,dead] ++ vacant ++ vacant
  exact Search.Caller.returns valid start body (final.top top) mem caller slots (fun _ => rfl) rfl

/-- A real `value_range` call on the same receiver and caller memory as
the successful lookup. Both offsets are decoded from this page, and the
result selects precisely the value in the row at the returned index. -/
theorem value_range_exact {cm : CallerMemory} {aid i : Nat} {off : UInt64}
    {p : PtrVal} {len : UInt64} {fmt : Layout} {raw : Bytes} {xs : List Entry} {e : Entry}
    (valid : validCallerMemory cm = true)
    (image : Image (entryMemoryWithCaller cm) aid off fmt raw xs.length p len)
    (decode : decodePage fmt raw = some (.leaf xs)) (fit : LeafFits fmt raw xs)
    (atRow : readAt xs i = some e) :
    ∃ x y, Exact rangeMethod ⟨inputs aid off i,cm⟩ (result x y) ∧
      Fits x ∧ Fits y ∧ x ≤ y ∧ y ≤ raw.length ∧
      e.2 = (raw.drop x).take (y-x) := by
  letI : UnitEntry := ⟨rangeId⟩
  have bound := row_bound atRow
  have pos : 0 < raw.length := by
    cases raw with
    | nil => cases decode
    | cons _ _ => exact Nat.succ_pos _
  let ⟨s,t,start,ready⟩ := enter image pos bound valid
  let ⟨base,startAt,x,y,left,right,le,inside,bytes⟩ := value_interval decode fit atRow
  have size := ready.page.table.size
  have readers := (ValueEnd.readers fit size).readers fit size
  let ⟨z,body,keep⟩ := range_body (root aid off i t) (readers.values base startAt)
    ready.page ready.top.below bound left right le inside ready.live
  have fy : Fits y := Nat.lt_of_le_of_lt inside size
  exact ⟨x,y,completed valid start body (keep.top ready.top) (keep.mem.trans ready.mem)
    (keep.caller.trans ready.caller),Nat.lt_of_le_of_lt le fy,fy,le,inside,bytes⟩

end Removals.ValueRange
