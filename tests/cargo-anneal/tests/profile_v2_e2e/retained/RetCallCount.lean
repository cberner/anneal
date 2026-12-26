-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetPrevious

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev ValueArgs.query (p : ValueArgs) (s : StateTb) (x y : TbTagVal) :=
  p.first s 1 7 (live p.v) unset unset (live p.v) unset x y

abbrev ValueArgs.counted (p : ValueArgs) (s : StateTb) (n : Nat) (x : TbTagVal) :=
  p.first s 2 0 (live p.v) unset (word n) unset unset x .none

theorem callCount [UnitEntry] {p : ValueArgs} {n : Nat} {s : StateTb} {x y : TbTagVal}
    (header : Header s.mem p.v n) (below : Below s.nextFrameId s.tbState.frames)
    (loan : Ref s accessorStruct p.v y) :
    ∃ z, Steps selected (p.query s x y) (p.counted z n x) ∧ Stable s z := by
  let st := p.query s x y
  have view : Stable s st := overlay _ _
  let ls := p.slots unset unset dead (live p.v) unset unset unset unset dead dead dead unset
  let ts := p.tags .none x .none .none
  let suspended := p.k.frame valueStartId 1 7 ls ts
  let k := nextLink st suspended p.k.rest 7 2
  have args : Params st [accessor] [p.v] [y] := .shared (loan.live.keep view.toPreserve) .nil
  have call : evalStepTbWith selected {} 0 st = continuing
      (enterCalleeTb {} selected suspended p.k.rest st Search.countId Search.countBody [(accessor,p.v)] [y]
        (localPlace 7) (some 2)) := by rfl
  let ⟨u, _, push, pres, top, ready⟩ := direct (s := st) (p := selected) (id := Search.countId)
    (body := Search.countBody) (header.keep view.toPreserve).call below args rfl rfl rfl call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more
    let ⟨z, body, same⟩ := num_pairs (p := selected) (id := Search.countId) k
      (header.keep (view.toPreserve.trans pres)) inner rfl rfl rfl rfl rfl rfl
    let cur := numAt k Search.countId z p.v tv 1 (word n)
    have eq : Stable z cur := overlay _ _
    have small : n < Retained.limit := Nat.lt_of_le_of_lt header.fit (by decide)
    have ret : evalStepTbWithState selected {} 0 cur =
        retDirect cur st.nextFrameId [word n,live p.v] p.k valueStartId 2 7 valueStartBody.locals ls ts
          unsigned (usize n) .none := by rfl
    let ⟨last, done, keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
      (eq.top (same.top top)) (slots := [word n, live p.v]) (tys := valueStartBody.locals)
      (ls := ls) (ts := ts) (dst := 7) (fun _ => rfl) (valid small)
      (fun _ => rfl) (old := none) rfl rfl rfl ret
    exact ⟨last, push.thenDo (body.thenDo done), view.trans keep⟩

end Removals
