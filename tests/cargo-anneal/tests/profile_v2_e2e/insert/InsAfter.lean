-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsColumnRead
public import InsColumnCost
public import InsBook
public import InsPayload
public import InsFinalFrame
public import InsFacts

@[expose] public section

namespace Insert.Column

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Search.Spill (Slot layout)
variable {s start : StateTb} {f : Inspect} {raw : Bytes} {rows : List Anneal.Redb.Entry}
    {id free : Nat} {ac : Pad} {pads : List Pad}

noncomputable abbrev pad (c : Column) (ok : WidthsOk c.f.d.fmt) : Pad :=
  ⟨layout,(c.entry ok).encoded⟩

theorem charge (c : Column) (ok : WidthsOk c.f.d.fmt) (book : Book start s pads)
    {a : Nat} (sum : Fits (a + c.fee)) :
    ∃ u, Steps prog (c.prior s a)
      (c.after u (a + c.fee) (start.mem.nextAllocId + pads.length)) ∧
      Book start u (pads ++ [c.pad ok]) ∧ Grows s u := by
  let e := c.entry ok
  have fresh := book.ledger.fresh
  let ⟨u,tested,keep⟩ := c.test ok a fresh book.current.below
  let grow := e.growth fresh
  let next := book.add (x := c.pad ok) e.readable.1.bytes.2.1 grow
  refine ⟨u,?_,next.stable keep,grow.trans (Grows.ofPreserve keep.toPreserve)⟩
  rw [← book.ledger.last]
  exact tested.thenDo (c.cost u _ sum)

theorem both (facts : Facts f.d raw rows) (book : Book start s [ac])
    (owner : Inspect.Owner s start.mem.nextAllocId f.d.fmt raw rows.length) (free : Nat) :
    let id := start.mem.nextAllocId
    let e : Tail := ⟨f,id,free⟩
    ∃ u k v, Steps prog (f.summed s id free) (e.ready u) ∧
      Book start u [ac,k,v] ∧ Inspect.Owner u id f.d.fmt raw rows.length := by
  let id := start.mem.nextAllocId
  let first : Column := ⟨f,id,free,none⟩
  let second : Column := ⟨f,id,free,some (id+1)⟩
  have small : Fits (f.payload + first.fee + second.fee) := facts.extra
  let ⟨w,key,b,g⟩ := first.charge facts.ok book
    (show Fits (f.payload + first.fee) from Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small)
  let ⟨u,val,c,h⟩ := second.charge facts.ok b small
  exact ⟨u,first.pad facts.ok,second.pad facts.ok,key.thenDo val,c,owner.grow (g.trans h)⟩

end Insert.Column
