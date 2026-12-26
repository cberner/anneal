-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetSlice

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

noncomputable abbrev Arguments.bufTags (a : Arguments) (d : Nat) (tag : TbTagVal) :=
  (Borrowed.set a.tags d tag).getD []

noncomputable abbrev Arguments.lenPc (a : Arguments) (s : StateTb) (i cut count : Nat)
    (old length input : LocalSlot) (tag : TbTagVal) :=
  a.k.atPc s retainId 4 i [unset, live a.handle, live a.slice, word cut, dead, dead, dead, dead, dead,
    unset, word count, old, length, input, unset, dead, dead, dead, dead, dead, dead,
    unset, dead, dead] (a.bufTags 13 tag)

noncomputable abbrev Arguments.gotCount (a : Arguments) (s : StateTb) (cut count : Nat) :=
  a.lenPc s 0 cut count unset dead dead .none

theorem length [UnitEntry] (a : Arguments) {s : StateTb} (h : Ready a s) (cut n len : Nat)
    (lenEq : len = a.n.toNat) (small : len < Retained.limit) :
    ∃ t, Steps selected (a.gotCount s cut n) (a.atAssert t cut n len) ∧ Stable s t := by
  have before : Steps selected (a.gotCount s cut n)
      (a.lenPc s 3 cut n dead unset unset .none) := by
    refine Steps.move (t := a.lenPc s 1 cut n dead dead dead .none) rfl ?_
    refine Steps.move (t := a.lenPc s 2 cut n dead unset dead .none) rfl ?_
    exact Steps.one rfl

  have lent : ∃ u tag, Steps selected (a.lenPc s 3 cut n dead unset unset .none)
      (a.lenPc u 4 cut n dead unset (live a.slice) tag) ∧ Stable s u ∧
      Ref u indicesTy a.slice tag := by
    exact borrow (src := 2) (dst := 13) (ts' := a.bufTags 13) h.ids rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, tag, loan, prior, ref⟩ := lent
  let q := a.lenPc u 4 cut n dead unset (live a.slice) tag
  have view : Stable u q := overlay _ _
  have stage := (h.keep prior).keep view
  let ⟨z, call, done⟩ := lenCall a (ref.keep view.toPreserve) stage.below
  let post := a.k.atPc z retainId 5 0 [unset, live a.handle, live a.slice, word cut,
    dead, dead, dead, dead, dead, unset, word n, dead, word len, unset, unset, dead, dead,
    dead, dead, dead, dead, unset, dead, dead] a.tags
  rw [← lenEq, emitted small] at call
  have measured : Steps selected q post := by
    exact Steps.one (eval_core (s' := q) (s'' := z) (d := 12)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call
      (write_at (valid small) rfl rfl rfl rfl))
  have last : Steps selected post (a.atAssert z cut n len) := Steps.one rfl
  exact ⟨z, before.thenDo (loan.thenDo (measured.thenDo last)), (prior.trans view).trans done⟩

end Removals
