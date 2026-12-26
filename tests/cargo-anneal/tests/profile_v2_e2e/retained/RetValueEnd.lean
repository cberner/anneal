-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueArray
public import LeafEnd

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (Table View LimitedAt bytes slice pageTag pagePlace portion halfOpen packedSlice packedTag
  get_core try_core packed_valid disc disc_valid eval_switch use_slice binary)

theorem variableEnd [UnitEntry] (p : ValueArgs) {s : StateTb} {raw : Bytes} {fmt : Layout}
    {n base x : Nat}
    (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) (bound : p.i < n)
    (eq : fmt.valueWidth = none)
    (measure : Retained.valuePositions fmt raw n base (p.i+1) = some x) (le : x ≤ raw.length) :
    ∃ z ls ts, Steps selected (arm p s none) (getterOut false true p.k z x ls ts) ∧
      Stable s z ∧ ∀ st, tbRetireSlots st ls = .ok st := by
  let ⟨stop,value⟩ := position (p := p) eq measure
  have hi : Fits (offset p fmt n + 4) := Nat.lt_of_le_of_lt stop page.table.size
  have fit : Fits x := Nat.lt_of_le_of_lt le page.table.size
  let ⟨u,find,prior⟩ := locate p page shared below bound (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)
  let b : Scan := ⟨p,offset p fmt n⟩
  let ⟨z,ptr,len,t,a,load,keep,view,limit⟩ := load_borrow (b := b)
    (page.table.keep prior.toPreserve) (shared.keep prior.toPreserve)
  let w : Window := ⟨b,ptr,len,t,a⟩
  let before := prior.trans keep
  let ⟨r,tag,fetch,seen,data⟩ := Window.get_step (w := w) view limit (stillBelow before below) stop
  let got := before.trans seen
  let ⟨v,c,choose,more,piece⟩ := Window.try_step (w := w) data (stillBelow got below)
  let good := got.trans more
  have size : (w.chunk raw).length = 4 := by
    have h := Search.slice_size (a := offset p fmt n) stop
    rw [Nat.add_sub_cancel_left] at h
    exact h
  change Search.wordValue (w.chunk raw) = x at value
  rw [← value] at fit
  let ⟨y,finish,after⟩ := Window.finish (w := w) piece (stillBelow good below) size fit
  rw [value] at finish
  have steps := find.thenDo (load.thenDo ((offset_range w z hi).thenDo
    (fetch.thenDo (choose.thenDo ((take_success w v c).thenDo finish)))))
  exact ⟨y,_,_,steps,good.trans after,fun _ => rfl⟩

theorem valueEnd [UnitEntry] {fmt : Layout} {raw : Bytes} {n base : Nat}
    (keys : Reader true true fmt raw n (Retained.keyPositions fmt raw n))
    (pos : Retained.keyPositions fmt raw n n = some base) :
    Reader false true fmt raw n (Retained.valuePositions fmt raw n base) := by
  intro s v t i x k page shared below bound measure le
  let p : ValueArgs := ⟨k,v,t,i⟩
  let ⟨u,start,prior⟩ := select p page shared below bound
  have input := page.keep prior.toPreserve
  have loan := shared.keep prior.toPreserve
  have fresh := stillBelow prior below
  cases eq : fmt.valueWidth with
  | some w =>
    rw [eq] at start
    let ⟨z,body,keep⟩ := fixed p input loan fresh bound keys pos eq measure le
    exact ⟨z,_,_,start.thenDo body,prior.trans keep,fun _ => rfl⟩
  | none =>
    rw [eq] at start
    let ⟨z,ls,ts,body,keep,clean⟩ := variableEnd p input loan fresh bound eq measure le
    exact ⟨z,ls,ts,start.thenDo body,prior.trans keep,clean⟩

/-- With both endpoint branches connected to the bytes in the decoded
page, the caller no longer needs to supply any position-reader contracts. -/
theorem readers [UnitEntry] {fmt : Layout} {raw : Bytes} {xs : List Entry}
    (fit : LeafFits fmt raw xs) (small : raw.length < Retained.limit) :
    EndReaders fmt raw xs.length := by
  have ends : ∀ {s v}, Page s v fmt raw xs.length → Search.EndCalls s v fmt raw xs.length :=
    fun page => Search.end_calls page.table (page.widths fit small) xs.length
  exact ⟨ends, fun _ eq => valueEnd (keyPositions fit small ends true) eq⟩

end Removals.ValueEnd
