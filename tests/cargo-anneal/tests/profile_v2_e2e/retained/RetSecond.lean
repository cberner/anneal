-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetFirst

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafHeader

abbrev Arguments.secondSlots (a : Arguments) (cut kept : Nat)
    (out total x n y : LocalSlot) :=
  [unset, live a.handle, live a.slice, word cut, dead, dead, dead, dead, dead, word kept,
   dead, dead, dead, dead, unset, out, total, x, n, y, dead, unset, dead, dead]

abbrev Arguments.secondTags (a : Arguments) (x y : TbTagVal) :=
  [TbTagVal.none, a.accessor, a.indices, .none, .none, .none, .none, .none, .none, .none,
   .none, .none, .none, .none, .none, .none, .none, x, .none, y, .none, .none, .none, .none]

abbrev Arguments.second (a : Arguments) (s : StateTb) (i cut kept : Nat)
    (out total x n y : LocalSlot) (tx ty : TbTagVal) :=
  a.k.atPc s retainId 6 i (a.secondSlots cut kept out total x n y) (a.secondTags tx ty)

abbrev Arguments.atTotal (a : Arguments) (s : StateTb) (cut kept n : Nat) (tag : TbTagVal) :=
  a.k.atPc s retainId 7 1 (a.secondSlots cut kept unset unset (live a.handle) (word n) dead)
    (a.secondTags tag .none)

theorem secondCount [UnitEntry] {a : Arguments} {s : StateTb} {n : Nat}
    (header : Header s.mem a.handle n) (h : Ready a s) (cut kept : Nat) :
    ∃ z tag, Steps selected (a.afterAssert s cut kept) (a.atTotal z cut kept n tag) ∧
      Stable s z ∧ Ref z accessorStruct a.handle tag := by
  let pc := a.second s
  have before : Steps selected (a.afterAssert s cut kept)
      (pc 6 cut kept unset unset unset dead dead .none .none) := by
    refine Steps.move (t := pc 4 cut kept unset dead dead dead dead .none .none) rfl ?_
    refine Steps.move (t := pc 5 cut kept unset unset dead dead dead .none .none) rfl ?_
    exact Steps.one rfl
  let continueAt := fun s i n y tx ty =>
    a.second s i cut kept unset unset (live a.handle) n y tx ty
  have lent : ∃ u x, Steps selected (pc 6 cut kept unset unset unset dead dead .none .none)
      (continueAt u 7 dead dead x .none) ∧ Stable s u ∧ Ref u accessorStruct a.handle x := by
    exact borrow (src := 1) (dst := 17) (ts' := fun tx => a.secondTags tx .none) h.leaf
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, first, keep, leaf⟩ := lent
  have setup : Steps selected (continueAt u 7 dead dead x .none)
      (continueAt u 9 unset unset x .none) := by
    refine Steps.move (t := continueAt u 8 unset dead x .none) rfl ?_
    exact Steps.one rfl
  have again : ∃ v y, Steps selected (continueAt u 9 unset unset x .none)
      (continueAt v 10 unset (live a.handle) x y) ∧ Stable u v ∧ Ref v accessorStruct a.handle y := by
    exact borrow (src := 1) (dst := 19) (ts' := a.secondTags x) (h.keep keep).leaf
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨v, y, second, rest, ref⟩ := again
  let q := continueAt v 10 unset (live a.handle) x y
  have view : Stable v q := overlay _ _
  let prior := (keep.trans rest).trans view
  let ls := a.secondSlots cut kept unset unset (live a.handle) unset unset
  let endAt := fun z => a.k.atPc z retainId 7 0
    (a.secondSlots cut kept unset unset (live a.handle) (word n) unset)
    (a.secondTags x .none)
  have seen : ∃ z, Steps selected q (endAt z) ∧ Stable q z := by
    exact getCount (outer := a.k) (owner := retainId) (tys := retainBody.locals)
      (src := 6) (i := 10) (dst := 18) (target := 7) (ls := ls)
      (ts := a.secondTags x .none) (header.keep prior.toPreserve) (h.keep prior).below
      (ref.live.keep view.toPreserve) rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z, done, final⟩ := seen
  have last : Steps selected (endAt z) (a.atTotal z cut kept n x) := Steps.one rfl
  exact ⟨z, x, before.thenDo (first.thenDo (setup.thenDo (second.thenDo (done.thenDo last)))),
    prior.trans final, leaf.keep ((rest.trans view).trans final).toPreserve⟩

end Removals
