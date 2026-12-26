-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetGet
public import RetLen

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafHeader

noncomputable abbrev Arguments.first (a : Arguments) (s : StateTb) (i cut : Nat)
    (remaining n leaf : LocalSlot) (tag : TbTagVal) :=
  a.k.atPc s retainId 3 i [unset, live a.handle, live a.slice, word cut, dead, dead, dead, dead,
    dead, remaining, n, leaf, dead, dead, unset, dead, dead, dead, dead, dead, dead, unset,
    dead, dead] (a.bufTags 11 tag)

theorem firstCount [UnitEntry] {a : Arguments} {s : StateTb} {n : Nat}
    (header : Header s.mem a.handle n) (h : Ready a s) (cut : Nat) :
    ∃ z, Steps selected (a.atCount s cut) (a.gotCount z cut n) ∧ Stable s z := by
  have before : Steps selected (a.atCount s cut) (a.first s 4 cut unset unset unset .none) := by
    refine Steps.move (t := a.first s 2 cut unset dead dead .none) rfl ?_
    refine Steps.move (t := a.first s 3 cut unset unset dead .none) rfl ?_
    exact Steps.one rfl
  have lent : ∃ u tag, Steps selected (a.first s 4 cut unset unset unset .none)
      (a.first u 5 cut unset unset (live a.handle) tag) ∧ Stable s u ∧
      Ref u accessorStruct a.handle tag := by
    exact borrow (src := 1) (dst := 11) (ts' := a.bufTags 11) h.leaf
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, tag, loan, prior, ref⟩ := lent
  let q := a.first u 5 cut unset unset (live a.handle) tag
  have view : Stable u q := overlay _ _
  let ls := [unset, live a.handle, live a.slice, word cut, dead, dead, dead, dead, dead,
    unset, unset, unset, dead, dead, unset, dead, dead, dead, dead, dead, dead, unset,
    dead, dead]
  have seen : ∃ z, Steps selected q (a.gotCount z cut n) ∧ Stable q z := by
    exact getCount (outer := a.k) (owner := retainId) (tys := retainBody.locals)
      (src := 3) (i := 5) (dst := 10) (target := 4) (ls := ls) (ts := a.tags)
      (header.keep (prior.trans view).toPreserve) (h.keep (prior.trans view)).below
      (ref.live.keep view.toPreserve) rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z, done, keep⟩ := seen
  exact ⟨z, before.thenDo (loan.thenDo done), (prior.trans view).trans keep⟩

end Removals
