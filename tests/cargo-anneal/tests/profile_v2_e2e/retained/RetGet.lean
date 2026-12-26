-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetPage
public import Anneal.Redb.LeafHeader

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Common call and return proof for direct reads of num_pairs. -/
theorem getCount [UnitEntry] {outer : Link} {owner : Nat} {tys : List MirTy} {v : Val} {n : Nat} {st : StateTb}
    (header : Header st.mem v n) (below : Below st.nextFrameId st.tbState.frames)
    {tag : TbTagVal} (share : Shared st accessorStruct v tag)
    {src i dst target : Nat} {ls ls' : List LocalSlot} {ts : List TbTagVal}
    (call : evalStepTbWith selected {} 0 st = continuing (enterCalleeTb {} selected
      (outer.frame owner src i ls ts) outer.rest st Search.countId Search.countBody [(accessor, v)] [tag]
      (localPlace dst) (some target)))
    (output : ∀ u, resolvePlaceDestTb tys ls ts u (localPlace dst) machine =
      .ok (imm dst, u))
    (prev : get ls dst = some unset) (wr : Borrowed.set ls dst (word n) = some ls')
    (tags : Borrowed.set ts dst .none = some ts)
    (ret : ∀ z tv, let k := nextLink st (outer.frame owner src i ls ts) outer.rest dst target
      let current := numAt k Search.countId z v tv 1 (word n)
      evalStepTbWithState selected {} 0 current =
        retDirect current st.nextFrameId [word n, live v] outer owner target dst
          tys ls ts machine (usize n) .none) :
    ∃ u, Steps selected st (outer.atPc u owner target 0 ls' ts) ∧ Stable st u := by
  let k := nextLink st (outer.frame owner src i ls ts) outer.rest dst target
  have args : Params st [accessor] [v] [tag] := .shared share .nil
  let ⟨u, _, push, pres, top, ready⟩ := direct (s := st) (p := selected) (id := Search.countId)
    (body := Search.countBody) header.call below args rfl rfl rfl call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more
    let ⟨z, body, same⟩ := num_pairs (p := selected) (id := Search.countId) k (header.keep pres) inner
      rfl rfl rfl rfl rfl rfl
    let cur := numAt k Search.countId z v tv 1 (word n)
    have eq : Stable z cur := overlay _ _
    have small : n < Retained.limit := Nat.lt_of_le_of_lt header.fit (by decide)
    let ⟨last, done, keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
      (eq.top (same.top top)) (slots := [word n, live v]) (tys := tys)
      (ls := ls) (ts := ts) (dst := dst) (fun _ => rfl) (valid small)
      output prev wr tags (ret z tv)
    exact ⟨last, push.thenDo (body.thenDo done), keep⟩

end Removals
