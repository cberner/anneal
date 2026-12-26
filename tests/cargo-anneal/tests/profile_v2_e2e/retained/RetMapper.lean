-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetCapture

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

abbrev Arguments.mapTags (a : Arguments) (parent env tag : TbTagVal) :=
  [.none, a.accessor, a.indices, .none, .none, TbTagVal.seq [parent], .none, env, tag, .none,
   .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none]

abbrev Arguments.capturePc (a : Arguments) (s : StateTb) (parent : TbTagVal)
    (i : Nat) (env source : LocalSlot) (envTag tag : TbTagVal) :=
  a.k.atPc s retainId 1 i (a.loopLocals unset unset (live a.iterator) dead env source)
    (a.mapTags parent envTag tag)

abbrev Arguments.built (a : Arguments) (s : StateTb) (parent child : TbTagVal) :=
  a.capturePc s parent 6 (live a.closure) dead (.seq [child]) .none

theorem mapper [UnitEntry] (a : Arguments) {s : StateTb} (h : Ready a s) (parent : TbTagVal) :
    ∃ z child, Steps selected (a.atMapper s parent) (a.built z parent child) ∧
      Stable s z ∧ Ref z accessorStruct a.handle child := by
  have before : Steps selected (a.atMapper s parent)
      (a.capturePc s parent 3 unset unset .none .none) := by
    refine Steps.move (t := a.capturePc s parent 2 unset dead .none .none) rfl ?_
    exact Steps.one rfl
  have lent : ∃ u tag, Steps selected (a.capturePc s parent 3 unset unset .none .none)
      (a.capturePc u parent 4 unset (live a.handle) .none tag) ∧ Stable s u ∧
      Ref u accessorStruct a.handle tag := by
    exact borrow (src := 1) (dst := 8) (ts' := a.mapTags parent .none) h.leaf
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, tag, loan, prior, ref⟩ := lent
  let q := a.capturePc u parent 4 unset (live a.handle) .none tag
  have view : Stable u q := overlay _ _
  let ⟨z, child, create, done, childOk⟩ := capture a (ref.keep view.toPreserve)
  let ls := a.loopLocals unset unset (live a.iterator) dead unset unset
  let ts := a.mapTags parent .none .none
  let op := Rvalue.aggregateStruct closureTy [.move (localPlace 8)]
  have rhs : evalRvalueTb {} (some 7) retainBody.locals
      (a.loopLocals unset unset (live a.iterator) dead unset (live a.handle))
      (a.mapTags parent .none tag) q closureTy op [] =
      .ok (a.closure, .seq [child], ls, ts, z) := by
    have valid : checkValV2List [a.handle] [accessorTy] = true := envCheck a ref.check
    have read : evalArgOperandsTb retainBody.locals
        (a.loopLocals unset unset (live a.iterator) dead unset (live a.handle))
        (a.mapTags parent .none tag) q [.move (localPlace 8)] =
        .ok ([(accessorTy, a.handle)], [tag], ls, ts, q) := by rfl
    unfold evalRvalueTb
    dsimp only [op, closureTy]
    rw [read]
    dsimp only
    change checkValV2List (argValues [(accessorTy, a.handle)]) [.ref .shared accessorStruct] = true at valid
    change tbValidateAndRetagAggregate q closureTy (.tuple (argValues [(accessorTy, a.handle)]))
      (.seq [tag]) (lookupLocalFacts 7 []) (lookupPointeeSize 7 []) = .ok (.seq [child], z)
      at create
    unfold closureTy at create
    rw [valid, create]
    rfl
  let after := a.capturePc z parent 5 (live a.closure) unset (.seq [child]) .none
  have made : Steps selected q after := by
    exact Steps.one (statement rfl rfl rfl rfl (assign (s' := z)
      rfl rfl rhs (write_local (envCheck a ref.check) rfl rfl rfl) rfl))
  exact ⟨z, child, before.thenDo (loan.thenDo (made.thenDo (Steps.one rfl))),
    prior.trans (view.trans done), childOk⟩

end Removals
