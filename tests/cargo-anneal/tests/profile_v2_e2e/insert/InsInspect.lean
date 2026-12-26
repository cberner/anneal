-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsAsk
public import InsPop
public import InsNew

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {p : PtrVal} {len : UInt64} {raw : Bytes} {n : Nat}

abbrev contents (f : Inspect) (v : Val) (n : Nat) :=
  Val.tuple [v,f.d.wk,f.d.wv,usize n]

abbrev resultTag (f : Inspect) (y : TbTagVal) :=
  TbTagVal.seq [y,f.d.tk,f.d.tv,.none]

abbrev acquired (f : Inspect) (s : StateTb) (v : Val) (t y : TbTagVal) (n : Nat) :=
  outer.atPc s 2 2 0 (f.opening (live (f.contents v n)) unset (live v) dead unset unset)
    (f.tags (f.resultTag y) .none t .none .none .none)

theorem construct (f : Inspect) (t : TbTagVal) {b : TbTagVal}
    (page : View s (.slicePtr p len) b raw) (below : Below s.nextFrameId s.tbState.frames)
    (limit : LimitedAt s.mem p) (ok : WidthsOk f.d.fmt) (fit : Fits n)
    (count : readWord raw 2 2 = some n) :
    ∃ u y, Steps prog (f.ask s (.slicePtr p len) t b) (f.acquired u (.slicePtr p len) t y n) ∧
      Stable s u ∧ View u (.slicePtr p len) y raw := by
  let v := Val.slicePtr p len
  let ⟨u,x,first,keep,top,fresh⟩ := pushed (t := t) f ok page below
  let a := f.requestNew s p len t x
  let ⟨z,r,body,pres,result⟩ := Make.new (a := a) fresh top.below
    (by rw [keep.mem]; exact limit) ok count
  let ls := f.opening unset unset (live v) dead unset unset
  let ts := f.tags .none .none t .none .none .none
  let ⟨w,y,out,last,final⟩ := Make.popNew (caller := outer) (ls := ls) (ts := ts)
    (ls' := f.opening (live (f.contents v n)) unset (live v) dead unset unset)
    (ts' := fun y => f.tags (f.resultTag y) .none t .none .none .none)
    a result ok fit (keep.trans pres.toPreserve) (pres.top top)
    (fun _ => rfl) rfl rfl (fun _ => rfl) rfl
  exact ⟨w,y,first.thenDo (body.thenDo out),last,final⟩

open Branch (data)

theorem accessorNew {f : Inspect} (h : PageRef s f.d f.pt p len raw)
    (below : Below s.nextFrameId s.tbState.frames)
    (ok : WidthsOk f.d.fmt) (fit : Fits n) (count : readWord raw 2 2 = some n) :
    ∃ u t y, Steps prog (f.initial s) (f.acquired u (data p len) t y n) ∧
      Stable s u ∧ View u (data p len) y raw := by
  let ⟨w,t,readPage,start,bytesView⟩ := fetch h below
  let ⟨z,b,prepare,mid,page⟩ := copyArgs bytesView f ok
  let prior := start.trans mid
  let ⟨u,y,created,last,result⟩ := construct f t page (Make.limitBelow prior below)
    (h.buffer.keep prior.toPreserve).limit ok fit count
  exact ⟨u,t,y,readPage.thenDo (prepare.thenDo created),prior.trans last,result⟩

end Insert.Inspect
