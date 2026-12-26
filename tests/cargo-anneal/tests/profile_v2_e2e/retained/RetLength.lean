-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetRange

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Shared entry, retag, execution and frame restoration for both direct calls
to length_of_pairs (from the mapper and from its caller). -/
theorem getLength [UnitEntry] {v : Val} {n i j amount : Nat} {st : StateTb}
    {fmt : Layout} {raw : Bytes}
    (contract : Measures fmt raw n) (page : Page st v fmt raw n)
    (below : Below st.nextFrameId st.tbState.frames)
    (range : i < j) (bound : j ≤ n) (fit : amount < Retained.limit)
    (measure : Retained.lengthOfPairs fmt raw n i j = some amount)
    {tag : TbTagVal} (share : Shared st accessorStruct v tag)
    {outer : Link} {id src ix dst target : Nat} {tys : List MirTy}
    {ls ls' : List LocalSlot} {ts : List TbTagVal}
    (call : evalStepTbWith selected {} 0 st = continuing (enterCalleeTb {} selected
      (outer.frame id src ix ls ts) outer.rest st lengthPairsId lengthPairsBody
      [(accessor,v),(unsigned,usize i),(unsigned,usize j)] [tag,.none,.none]
      (localPlace dst) (some target)))
    (output : ∀ u, resolvePlaceDestTb tys ls ts u (localPlace dst) machine =
      .ok (imm dst, u))
    (prev : get ls dst = some unset) (wr : Borrowed.set ls dst (word amount) = some ls')
    (tags : Borrowed.set ts dst .none = some ts)
    (ret : ∀ z tv, let k := nextLink st (outer.frame id src ix ls ts) outer.rest dst target
      let current := lengthOut k z v tv i j amount
      evalStepTbWithState selected {} 0 current =
        retDirect current st.nextFrameId (lengthSlots v i j (word amount) unset) outer id
          target dst tys ls ts machine (usize amount) .none) :
    ∃ u, Steps selected st (outer.atPc u id target 0 ls' ts) ∧ Stable st u := by
  let k := nextLink st (outer.frame id src ix ls ts) outer.rest dst target
  have args : Params st [accessor,unsigned,unsigned] [v,usize i,usize j] [tag,.none,.none] :=
    .shared share (.plain rfl (.plain rfl .nil))
  have small : j < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound page.header.fit) (by decide)
  have ok := rangeArgs page.header (Nat.lt_trans range small) small
  let ⟨u, _, push, pres, top, ready⟩ := direct (s := st) (p := selected) (id := lengthPairsId)
    (body := lengthPairsBody) ok below args rfl rfl rfl call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more with
    | plain _ more =>
      cases more with
      | plain _ more =>
        cases more
        let ⟨z, body, same⟩ := contract k (page.keep pres) inner top.below range bound fit measure
        let cur := lengthOut k z v tv i j amount
        have eq : Stable z cur := overlay _ _
        let ⟨last, done, keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
          (eq.top (same.top top)) (slots := lengthSlots v i j (word amount) unset) (tys := tys)
          (ls := ls) (ts := ts) (dst := dst) (fun _ => rfl) (valid fit)
          output prev wr tags (ret z tv)
        exact ⟨last, push.thenDo (body.thenDo done), keep⟩

end Removals
