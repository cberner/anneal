-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsOpen
public import InsInvoke

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {f : Inspect} {s : StateTb} {raw : Bytes} {p : PtrVal} {len : UInt64}

abbrev paired (f : Inspect) (s : StateTb) (v : Val) (t b : TbTagVal) :=
  outer.atPc s 2 1 1 (f.opening unset (live v) (live v) unset dead dead)
    (f.tags .none b t .none .none .none)

abbrev ask (f : Inspect) (s : StateTb) (v : Val) (t b : TbTagVal) :=
  outer.atPc s 2 1 6 (f.opening unset (live v) (live v) dead (live f.d.wk) (live f.d.wv))
    (f.tags .none b t .none f.d.tk f.d.tv)

abbrev suspended (f : Inspect) (v : Val) (t : TbTagVal) :=
  outer.frame 2 1 6 (f.opening unset unset (live v) dead unset unset)
    (f.tags .none .none t .none .none .none)

abbrev requestNew (f : Inspect) (s : StateTb) (p : PtrVal) (len : UInt64)
    (t b : TbTagVal) : Make :=
  ⟨nextLink s (f.suspended (.slicePtr p len) t) outer.rest 7 2,
    p,len,f.d.fmt,b,f.d.tk,f.d.tv⟩

theorem copyArgs {v : Val} {t : TbTagVal} (page : View s v t raw)
    (f : Inspect) (ok : WidthsOk f.d.fmt) :
    ∃ u b, Steps prog (f.obtained s v t) (f.ask u v t b) ∧ Stable s u ∧ View u v b raw := by
  have phase : ∃ u b, Steps prog (f.obtained s v t) (f.paired u v t b) ∧
      Stable s u ∧ Ref u bytes v b := by
    exact borrow (src := 9) (dst := 8)
      (ts' := fun b => f.tags .none b t .none .none .none)
      page.ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,b,step,keep,child⟩ := phase
  have args : Steps prog (f.paired u v t b) (f.ask u v t b) := by
    let ready := outer.atPc u 2 1 3 (f.opening unset (live v) (live v) dead unset dead)
      (f.tags .none b t .none .none .none)
    refine Steps.move rfl (Steps.move (t := ready) rfl ?_)
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl ok.key rfl rfl rfl rfl) ?_
    let last := outer.atPc u 2 1 5 (f.opening unset (live v) (live v) dead (live f.d.wk) unset)
      (f.tags .none b t .none f.d.tk .none)
    refine Steps.move (t := last) rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl ok.val rfl rfl rfl rfl)
  exact ⟨u,b,step.thenDo args,keep,page.retag keep.mem child.live⟩

theorem pushed {t b : TbTagVal} (f : Inspect)
    (ok : WidthsOk f.d.fmt) (page : View s (.slicePtr p len) b raw)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u x, let a := f.requestNew s p len t x
      Steps prog (f.ask s (.slicePtr p len) t b) (a.initial u) ∧
      Preserve s u ∧ Top u s.nextFrameId s.tbState.frames ∧ View u a.page x raw := by
  let st := f.ask s (.slicePtr p len) t b
  have eq : Stable s st := overlay _ _
  let a := f.requestNew s p len t b
  let ⟨u,x,step,keep,top,child⟩ := Make.pushNew (a := a) (s := st)
    (caller := f.suspended (.slicePtr p len) t) (rest := outer.rest) (dst := 7) (target := 2)
    (page.keep eq.toPreserve) below ok rfl rfl
  exact ⟨u,x,step,eq.toPreserve.trans keep,top,child⟩

end Insert.Inspect
