-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsAfter
public import InsFree
public import InsFinal

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s start : StateTb} {f : Inspect} {raw : Bytes} {rows : List Anneal.Redb.Entry}
    {ac : Pad} {p : PtrVal} {len : UInt64}

theorem room (facts : Facts f.d raw rows) (book : Book start s [ac])
    (h : PageRef s f.d f.pt p len raw)
    (key : Ref s bytes f.d.k f.kt) (val : Ref s bytes f.d.v f.vt)
    (own : Owner s start.mem.nextAllocId f.d.fmt raw rows.length) (pg : Nat) :
    let id := start.mem.nextAllocId
    let used := Space.occupied f.d.fmt rows
    let free := raw.length - used
    Result start.callerMem (f.more s id (if 0 < pageOrder pg then unset else dead))
      (if 4294967295 < used + f.d.total then false else decide (f.d.total ≤ free)) := by
  let id := start.mem.nextAllocId
  let used := Space.occupied f.d.fmt rows
  let free := raw.length - used
  let ⟨u,t,measured,keep⟩ := capacityBytes (f := f) h book.current.below id (0 < pageOrder pg)
  let here := own.grow (Grows.ofPreserve keep.toPreserve)
  let ⟨v,total,check⟩ := firstTotal (f := f) here (Branch.data p len) t facts.page facts.fit
    facts.size (book.stable keep).current.below
  let prior := keep.trans check
  have diff := f.subtract v id (Branch.data p len) t facts.size facts.fit.2.2.2
  let ⟨w,pair,same⟩ := sumLengths (f := f) (key.keep prior.toPreserve) (val.keep prior.toPreserve)
    (book.stable prior).current.below id free facts.payload
  let stable := prior.trans same
  let active := own.grow (Grows.ofPreserve stable.toPreserve)
  let ⟨z,k,y,widths,book',last⟩ := Column.both (f := f) facts (book.stable stable) active free
  have endRun := Tail.finish (f := f) facts book' last
  exact endRun.before (measured.thenDo (total.thenDo (diff.thenDo (pair.thenDo widths))))

end Insert.Inspect
