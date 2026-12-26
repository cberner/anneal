-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetReads

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev Callback.callPc (c : Callback) (s : StateTb) (b i j : Nat)
    (v : Val) (t x : TbTagVal) (first excl copy pair : LocalSlot) :=
  c.k.atPc s callbackId b i (c.slots unset (word j) (live v) first excl copy pair (live v))
    (c.tags x t)

abbrev Callback.call (c : Callback) (s : StateTb) (j : Nat) (v : Val) (t x : TbTagVal) :=
  c.callPc s 1 2 j v t x (word j) (word (j + 1)) dead unset

theorem exclusive [UnitEntry] {c : Callback} {s : StateTb} {j : Nat} {v : Val} {t : TbTagVal}
    (borrowed : Ref s accessorStruct v t)
    (small : j + 1 < Retained.limit)
    (added : evalBinOp .addWithOverflow (usize j) (usize 1) = .ok (okVal (j + 1))) :
    ∃ u x, Steps selected (c.operand s j v t) (c.call u j v t x) ∧ Stable s u ∧ Ref u accessorStruct v x := by
  have lent : ∃ u x, Steps selected (c.operand s j v t)
      (c.callPc u 0 5 j v t x dead dead dead unset) ∧ Stable s u ∧ Ref u accessorStruct v x := by
    exact borrow (src := 9) (dst := 4) (ts' := fun x => c.tags x t) borrowed
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, x, step, keep, new⟩ := lent
  have fits := valid (Nat.lt_trans (Nat.lt_succ_self j) small)
  let pc := fun b i => c.callPc u b i j v t x
  let n := word j
  refine ⟨u, x, step.thenDo ?_, keep, new⟩
  refine Steps.move (t := pc 0 6 unset dead dead unset) rfl ?_
  refine Steps.move (t := pc 0 7 n dead dead unset) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl fits rfl rfl rfl rfl
  refine Steps.move (t := pc 0 8 n unset dead unset) rfl ?_
  refine Steps.move (t := pc 0 9 n unset unset unset) rfl ?_
  refine Steps.move (t := pc 0 10 n unset n unset) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl fits rfl rfl rfl rfl
  refine Steps.move (t := pc 0 11 n unset n (live (okVal (j+1)))) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl (checked (.inr rfl) rfl rfl added)
      (validPair small) rfl rfl rfl rfl
  refine Steps.move (t := pc 1 0 n unset n (pendingPair (j+1))) rfl ?_
  refine Steps.move (t := pc 1 1 n (word (j+1)) n unset) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid small) rfl rfl rfl rfl
  exact Steps.one rfl

end Removals
