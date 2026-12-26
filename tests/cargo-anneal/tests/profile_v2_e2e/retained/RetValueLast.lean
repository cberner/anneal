-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueRead

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

abbrev prevPc (p : ValueArgs) (s : StateTb) (w : Nat) (t : TbTagVal) (bb pc : Nat)
    (j c m k : LocalSlot) :=
  p.k.atPc s valueEndId bb pc (countAgain p w (live p.v) j c m k) (held p t)

abbrev beforeKey (p : ValueArgs) (s : StateTb) (w j : Nat) (t : TbTagVal) :=
  prevPc p s w t 8 4 (word j) (live (flow j)) dead dead

theorem lastIndex [UnitEntry] (p : ValueArgs) (s : StateTb) (w : Nat) (t : TbTagVal) {j : Nat}
    (fit : Fits (j+1)) :
    Steps selected (numPc p w s 13 (word (j+1)) t) (beforeKey p s w j t) := by
  have index : Fits j := Nat.lt_trans (Nat.lt_succ_self _) fit
  let cur := prevPc p s w t
  let small := live (optionWord j)
  let out := live (flow j)
  have pred : Steps selected (numPc p w s 13 (word (j+1)) t)
      (cur 5 0 unset unset small unset) := by
    exact Steps.one (eval_core (s'' := numPc p w s 13 (word (j+1)) t)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (checkedPred _ fit)
      (write_at index.valid rfl rfl rfl rfl))
  have tr : Steps selected (cur 5 0 unset unset small unset) (cur 6 0 unset out unset dead) := by
    refine Steps.move rfl ?_
    exact Steps.one (eval_core (s'' := cur 5 1 unset unset small dead)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (tryWord _ 17 .none j)
      (write_at (flowValid index) rfl rfl rfl rfl))
  have take : Steps selected (cur 6 0 unset out unset dead) (cur 8 0 unset out dead dead) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (Search.disc_valid none)
      rfl rfl rfl rfl) ?_
    exact Steps.one (Search.eval_switch (bits := BitVec.ofNat 128 0)
      rfl rfl rfl rfl rfl rfl rfl rfl)
  refine pred.thenDo (tr.thenDo (take.thenDo ?_))
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl index.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl index.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Removals.ValueEnd
