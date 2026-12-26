-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsExact

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {cm : CallerMemory} {d : Input} {pg inner : Nat} {off len : UInt64} {raw : Bytes}

/-- For a physical order-zero page of ordinary size, the method's
decision is exactly the complement of the row-count/byte-count split
predicate on the new contents. A higher-order page deliberately has a
different policy, covered by accepts_pair. -/
theorem regular_page {left right : List Anneal.Redb.Entry} {e : Anneal.Redb.Entry}
    (valid : ValidEntryArgsTb body_2 (d.query cm))
    (image : Image (entryMemoryWithCaller cm) d pg inner off len raw)
    (decode : decodePage d.fmt raw = some (.leaf (left ++ right)))
    (fits : LeafFits d.fmt raw (left ++ right)) (position : d.pos = left.length)
    (key : PlainSlice (entryMemoryWithCaller cm) (d.key,d.keyLen) e.1)
    (val : PlainSlice (entryMemoryWithCaller cm) (d.value,d.valLen) e.2)
    (wk : widthOk d.fmt.keyWidth e.1) (wv : widthOk d.fmt.valueWidth e.2)
    (pair : e.1.length + e.2.length ≤ 4026531840)
    (page : PageShape d.fmt pg raw) (zero : pageOrder pg = 0)
    (size : d.fmt.pageSize ≤ 4294967295) :
    let rows := left ++ e :: right
    BehaviorTbWith prog tbProgramMeta (d.query cm) (.returned ⟨.bool true,cm⟩) ↔
      ¬NeedsSplit d.fmt rows.length (payloadBytes rows) := by
  let rows := left ++ e :: right
  have limit := page.2.2
  unfold pageCapacity at limit
  rw [zero,show Nat.pow 2 0 = 1 from rfl,Nat.mul_one] at limit
  have two : 1 < rows.length := by
    have nonempty : 0 < (left ++ right).length := by
      cases h : left ++ right with
      | nil => exact False.elim (fits.1 h)
      | cons _ _ => exact Nat.zero_lt_succ _
    unfold rows
    rw [Space.length]
    exact Nat.succ_lt_succ nonempty
  have guard := accepts_pair (e := e) valid image decode fits position key val wk wv pair
  dsimp only
  rw [guard]
  constructor
  · intro ok split
    have bytes : Space.occupied d.fmt rows ≤ d.fmt.pageSize :=
      Nat.le_trans ok.1.2.2.2 (Nat.le_of_eq limit.symm)
    cases split.2 with
    | inl large => exact Nat.not_lt_of_ge bytes large
    | inr many => exact Nat.not_lt_of_ge ok.1.2.1 many
  · intro no
    have bytes : Space.occupied d.fmt rows ≤ d.fmt.pageSize :=
      Nat.le_of_not_lt (fun h => no ⟨two,.inl h⟩)
    have count : rows.length ≤ 65535 := Nat.le_of_not_lt (fun h => no ⟨two,.inr h⟩)
    apply (Space.accepts fits wk wv (pageOrder pg)).mp
    rw [Space.conditions (used := Space.occupied d.fmt (left ++ right)) fits.2.2.2,← Space.length left right e,← Space.increase d.fmt left right e]
    exact ⟨count,fun big => False.elim (Nat.lt_irrefl 0 (zero ▸ big)),
      Nat.le_trans bytes size,Nat.le_trans bytes (Nat.le_of_eq limit)⟩

end Insert
