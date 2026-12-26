-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsBill
public import InsBefore

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec (Restored)
open Search.Caller (Resident)
variable {s : StateTb} {f : Inspect} {raw : Bytes} {rows : List Anneal.Redb.Entry}
    {pg : Nat} {p : PtrVal} {len : UInt64} {t y : TbTagVal}

abbrev decision (d : Input) (pg : Nat) (raw : Bytes) (rows : List Anneal.Redb.Entry) :=
  Space.allowed rows.length (pageOrder pg) d.pos raw.length (Space.occupied d.fmt rows) d.total

theorem run (facts : Facts f.d raw rows) (top : Top s 1 [])
    (restore : Restored s.callerMem s.mem) (loc : Codec.Located (advance p 16))
    (h : PageRef s f.d f.pt p len raw) (number : Number.Stored s.mem f.d.pid f.d.off pg)
    (key : Ref s bytes f.d.k f.kt) (val : Ref s bytes f.d.v f.vt)
    (k : Resident s.mem f.d.key (f.d.keyLen.toNat * 1))
    (v : Resident s.mem f.d.value (f.d.valLen.toNat * 1))
    (view : View s (Branch.data p len) y raw) (t : TbTagVal) :
    Result s.callerMem (f.acquired s (Branch.data p len) t y rows.length)
      (decision f.d pg raw rows) := by
  let id := s.mem.nextAllocId
  let ⟨u,first,book,own⟩ := place (f := f) facts top restore loc h.buffer.limit view t
  unfold decision Space.allowed
  cases Decidable.em (65535 ≤ rows.length) with
  | inl fullPage =>
    rw [decide_eq_true fullPage] at first
    rw [ite_eq_left fullPage]
    exact (Mode.early.close f false false book).before (first.thenDo (f.full u id))
  | inr space =>
    rw [decide_eq_false space] at first
    rw [ite_eq_right space]
    let page := h.grow number book.grow
    let ⟨z,order,keep⟩ := policy (f := f) facts page (number.grow book.grow) own book.current.below
    let last := book.stable keep
    cases Decidable.em (0 < pageOrder pg ∧ f.d.pos < rows.length) with
    | inl blocked =>
      rw [ite_eq_left blocked] at order ⊢
      exact (Mode.early.close f false false last).before (first.thenDo order)
    | inr accepted =>
      rw [ite_eq_right accepted] at order ⊢
      let final := room (f := f) facts last (h.grow number last.grow) (growRef key k last.grow)
        (growRef val v last.grow) (own.grow (Grows.ofPreserve keep.toPreserve)) pg
      exact final.before (first.thenDo order)

end Insert.Inspect
