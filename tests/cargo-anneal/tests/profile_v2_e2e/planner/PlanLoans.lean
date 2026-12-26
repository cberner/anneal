-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanRows

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

namespace Frame

abbrev loanTags (f : Frame) (x y : TbTagVal) :=
  f.tags .none x y .none .none .none .none

abbrev lending (f : Frame) (s : StateTb) (i : Nat) (a q : LocalSlot) (x y : TbTagVal) :=
  f.k.atPc s f.id 0 i (f.fromPair dead dead unset a q) (f.loanTags x y)

abbrev ask (f : Frame) (s : StateTb) (x y : TbTagVal) :=
  f.lending s 5 (live f.leaf) (live f.indices) x y

theorem initial_slots (f : Frame) :
    initLocalsLoop f.method f.args 0 f.method.locals =
      f.slots unset dead dead dead dead dead dead dead dead dead dead dead dead dead dead
        dead dead dead unset ∧
    tbInitCallLocalTags 3 f.argTags 0 f.method.locals = f.noTags := by
  cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact ⟨rfl,rfl⟩

theorem loans (f : Frame) {s : StateTb}
    (leaf : Ref s accessorStruct f.leaf f.leafTag)
    (slice : Ref s (.slice unsigned) f.indices f.indicesTag) :
    ∃ z x y, Steps f.prog (f.initial s) (f.ask z x y) ∧ Stable s z ∧
      Shared z accessorStruct f.leaf x ∧ Ref z (.slice unsigned) f.indices y := by
  have first : Steps f.prog (f.initial s) (f.lending s 2 unset dead .none .none) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact Steps.move rfl (.one rfl)
  let tags := f.loanTags
  have lend : ∃ u x, Steps f.prog (f.lending s 2 unset dead .none .none)
      (f.lending u 3 (live f.leaf) dead x .none) ∧ Stable s u ∧
      Ref u accessorStruct f.leaf x := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact borrow (src := 2) (dst := 7)
        (ts' := fun x => tags x .none) leaf rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,x,one,prior,left⟩ := lend
  have next : Steps f.prog (f.lending u 3 (live f.leaf) dead x .none)
      (f.lending u 4 (live f.leaf) unset x .none) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact .one rfl
  have right : ∃ z y, Steps f.prog (f.lending u 4 (live f.leaf) unset x .none)
      (f.ask z x y) ∧ Stable u z ∧ Ref z (.slice unsigned) f.indices y := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact borrow (src := 3) (dst := 8)
        (ts' := tags x) (slice.keep prior.toPreserve) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,y,two,after,loan⟩ := right
  exact ⟨z,x,y,first.thenDo (one.thenDo (next.thenDo two)),prior.trans after,
    left.live.keep after.toPreserve,loan⟩

end Frame
end Removals.Plan
