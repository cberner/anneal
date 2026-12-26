-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsBook
public import InsFacts

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec (Restored)
open Branch (address data)
variable {s : StateTb} {f : Inspect} {raw : Bytes} {rows : List Anneal.Redb.Entry}
    {pg : Nat} {p : PtrVal} {len : UInt64} {t y : TbTagVal}

/-- Registration of the accessor as the first protected stack slot.
The stored pair count was decoded by the actual constructor from the
same page as the borrowed key and value offset tables. -/
theorem place (facts : Facts f.d raw rows) (top : Top s 1 [])
    (restore : Restored s.callerMem s.mem) (loc : Codec.Located p)
    (limit : LimitedAt s.mem p) (view : View s (.slicePtr p len) y raw) (t : TbTagVal) :
    let id := s.mem.nextAllocId
    ∃ u, Steps prog (f.acquired s (.slicePtr p len) t y rows.length)
        (f.afterMax u id (decide (65535 ≤ rows.length))) ∧
      Book s u [f.block p len rows.length] ∧ Owner u id f.d.fmt raw rows.length := by
  let ⟨tag,eq⟩ := pageLabel loc view
  subst y
  let book := Book.beginAt top restore
  have fresh := book.ledger.fresh
  let ⟨w,b,spent,pres,own,loan⟩ :=
    spill (f := f) fresh facts.ok facts.width facts.fit.2.1 view loc limit
  let saved := (book.add (x := f.block p len rows.length)
    (Codec.size f.d.fmt p len rows.length) (f.spillGrow p len rows.length tag fresh)).stable pres
  let ⟨u,run,keep⟩ := capacity (f := f) own saved.current.below loan
  exact ⟨u,(f.discard s _ _ _ _).thenDo (spent.thenDo run),saved.stable keep,
    own.grow (Grows.ofPreserve keep.toPreserve)⟩

theorem policy (facts : Facts f.d raw rows) (h : PageRef s f.d f.pt p len raw)
    (number : Number.Stored s.mem f.d.pid f.d.off pg)
    {id : Nat} (own : Owner s id f.d.fmt raw rows.length)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps prog (f.afterMax s id false)
      (if 0 < pageOrder pg ∧ f.d.pos < rows.length then f.refused u id
       else f.more u id (if 0 < pageOrder pg then unset else dead)) ∧ Stable s u := by
  let ⟨_,_,lent,first,loan⟩ := lendNumber (f := f) h id
  let num := number.grow (Grows.ofPreserve first.toPreserve)
  let ⟨_,projected,second⟩ := callNumber (f := f) loan num (Make.limitBelow first below) id
  let prior := first.trans second
  let here := own.grow (Grows.ofPreserve prior.toPreserve)
  let ⟨u,safe,last⟩ := lastOnly (f := f) here (Make.limitBelow prior below) facts.pos pg number.order
  exact ⟨u,lent.thenDo (projected.thenDo safe),prior.trans last⟩

end Insert.Inspect
