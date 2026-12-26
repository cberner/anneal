-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsDecision

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {f : Inspect} {id n : Nat} {t : TbTagVal} {raw : Bytes}

abbrev gapSlots (f : Inspect) (id : Nat) (cmp pos count loan : LocalSlot) :=
  f.post id ++ [Search.unit,unset,dead,dead,dead,cmp,pos,count,loan,unset] ++ tail29

abbrev askGap (f : Inspect) (s : StateTb) (id : Nat) :=
  outer.atPc s 2 8 7 (f.gapSlots id unset (word f.d.pos) unset unset) f.clean

abbrev gapTags (f : Inspect) (t : TbTagVal) :=
  f.entryTags ++ List.replicate 19 .none ++ [t] ++ List.replicate 38 .none

abbrev queryGap (f : Inspect) (s : StateTb) (id : Nat) (t : TbTagVal) :=
  outer.atPc s 2 8 8 (f.gapSlots id unset (word f.d.pos) unset (live (addr id)))
    (f.gapTags t)

abbrev counted (f : Inspect) (s : StateTb) (id n : Nat) :=
  outer.atPc s 2 9 0 (f.gapSlots id unset (word f.d.pos) (word n) unset) f.clean

theorem prepareGap (f : Inspect) (s : StateTb) (id pg : Nat) (fit : Fits f.d.pos) :
    Steps prog (f.boundary s id pg true) (f.askGap s id) := by
  let cleared := outer.atPc s 2 8 2 (f.gapSlots id dead dead dead dead) f.clean
  let ready := outer.atPc s 2 8 4 (f.gapSlots id unset unset dead dead) f.clean
  let next := outer.atPc s 2 8 5 (f.gapSlots id unset (word f.d.pos) dead dead) f.clean
  refine Steps.thenDo (t := ready) ?_ ?_
  · exact Steps.move rfl (Steps.move (t := cleared) rfl (Steps.move rfl (Steps.one rfl)))
  · exact Steps.move (t := next)
      (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl)
      (Steps.move rfl (Steps.one rfl))

theorem borrowGap (access : Owner s id f.d.fmt raw n) :
    ∃ u t, Steps prog (f.askGap s id) (f.queryGap u id t) ∧
      Stable s u ∧ Shared u leaf (addr id) t := by
  let src := f.askGap s id
  have eq : Stable s src := overlay _ _
  let here := access.grow (Grows.ofPreserve eq.toPreserve)
  let ls := f.gapSlots id unset (word f.d.pos) unset unset
  let ⟨u,t,run,keep,loan⟩ := here.borrow (ls := ls) f.clean rfl 27
  refine ⟨u,t,Steps.one ?_,eq.trans keep,loan⟩
  exact statement (body := body_2) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl run (write_local rfl rfl rfl rfl) rfl)

theorem countGap (access : Owner s id f.d.fmt raw n) (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u, Steps prog (f.askGap s id) (f.counted u id n) ∧ Stable s u := by
  letI : Removals.UnitEntry := ⟨2⟩
  let ⟨v,y,step,same,child⟩ := borrowGap access
  let st := f.queryGap v id y
  have eq : Stable v st := overlay _ _
  let prior := same.trans eq
  have result : ∃ u, Steps prog st (f.counted u id n) ∧ Stable st u := by
    exact Removals.getCount (outer := outer) (owner := 2) (tys := body_2.locals)
      (src := 8) (i := 8) (dst := 26) (target := 9)
      (ls := f.gapSlots id unset (word f.d.pos) unset unset) (ts := f.clean)
      (access.page.header.keep prior.toPreserve) (Make.limitBelow prior below)
      (child.keep eq.toPreserve) rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨u,steps,last⟩ := result
  exact ⟨u,step.thenDo steps,prior.trans last⟩

end Insert.Inspect
