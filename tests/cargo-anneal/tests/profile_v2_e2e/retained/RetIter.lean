-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLen

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

abbrev Arguments.loopLocals (a : Arguments) (cut map it source env ref : LocalSlot) :=
  [unset, live a.handle, live a.slice, cut, map, it, source, env, ref, dead, dead, dead,
    dead, dead, unset, dead, dead, dead, dead, dead, dead, unset, dead, dead]

noncomputable abbrev Arguments.build (a : Arguments) (s : StateTb) (i : Nat)
    (cut map it source : LocalSlot) (tag : TbTagVal) :=
  a.k.atPc s retainId 0 i (a.loopLocals cut map it source dead dead) (a.bufTags 6 tag)

abbrev Arguments.iterator (a : Arguments) := Val.tuple [a.slice]

noncomputable abbrev Arguments.atMapper (a : Arguments) (s : StateTb) (parent : TbTagVal) :=
  a.k.atPc s retainId 1 1 (a.loopLocals unset unset (live a.iterator) dead dead dead)
    (a.bufTags 5 (.seq [parent]))

theorem iterator [UnitEntry] (a : Arguments) {s : StateTb} (h : Ready a s) :
    ∃ t parent, Steps selected (a.atInput s) (a.atMapper t parent) ∧
      Stable s t ∧ Ref t indicesTy a.slice parent := by
  have before : Steps selected (a.atInput s) (a.build s 4 unset unset unset unset .none) := by
    refine Steps.move (t := a.build s 1 unset dead dead dead .none) rfl ?_
    refine Steps.move (t := a.build s 2 unset unset dead dead .none) rfl ?_
    refine Steps.move (t := a.build s 3 unset unset unset dead .none) rfl ?_
    exact Steps.one rfl
  have lent : ∃ u tag, Steps selected (a.build s 4 unset unset unset unset .none)
      (a.build u 5 unset unset unset (live a.slice) tag) ∧ Stable s u ∧
      Ref u indicesTy a.slice tag := by
    exact borrow (src := 2) (dst := 6) (ts' := a.bufTags 6) h.ids rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, tag, loan, prior, ref⟩ := lent
  let q := a.build u 5 unset unset unset (live a.slice) tag
  have view : Stable u q := overlay _ _
  have stage := (h.keep prior).keep view
  let ⟨z, parent, call, done, it⟩ := iterCall a (ref.keep view.toPreserve) stage.below
  let post := a.k.atPc z retainId 1 0 (a.loopLocals unset unset (live a.iterator) unset dead dead)
    (a.bufTags 5 (.seq [parent]))
  have measured : Steps selected q post := by
    exact Steps.one (eval_core (s' := q) (s'' := z) (d := 5)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call
      (write_at (cursorValid a ref) rfl rfl rfl rfl))
  have last : Steps selected post (a.atMapper z parent) := Steps.one rfl
  exact ⟨z, parent, before.thenDo (loan.thenDo (measured.thenDo last)), (prior.trans view).trans done, it⟩

end Removals
