-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsMemory
public import RetPage
public import Anneal.MirWp.TbTransient

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {p : PtrVal} {len : UInt64} {tag : TbTagVal}

theorem bytesLen (ref : Ref s bytes (.slicePtr p len) tag)
    (below : Below s.nextFrameId s.tbState.frames) (dst : Nat) :
    ∃ z : StateTb, execCoreCallTb {} dst {} s .sliceLen [(slice,.slicePtr p len)] [tag] uint [] =
        (.ok (usizeScalarVal len.toNat) z.mem,.none,z) ∧ Stable s z := by
  let ⟨mid,child,enter,keep,top,_⟩ := transient ref.live below
  let ⟨z,close,stable,_⟩ := endTransient keep top (usizeScalarVal len.toNat) .none
  have ok : refValidInMem mid.mem .shared bytes (.slicePtr p len) = .ok () := (ref.keep keep).valid
  refine ⟨z,?_,stable⟩
  change (match tbBeginTransientSliceCall {} {} s slice (.slicePtr p len) tag with
    | .error k => (CoreCallOutcome.fault k,TbTagVal.none,s)
    | .ok (fid,st,_) => tbEndTransientSliceCall fid
      (match (match refValidInMem st.mem .shared bytes (.slicePtr p len) with
        | .error k => Except.error k
        | .ok () => .ok (usizeScalarVal len.toNat)) with
      | .error k => (.fault k,.none,st)
      | .ok v => (.ok v st.mem,.none,st))) = _
  rw [enter]
  dsimp only
  rw [ok]
  exact close

end Insert
