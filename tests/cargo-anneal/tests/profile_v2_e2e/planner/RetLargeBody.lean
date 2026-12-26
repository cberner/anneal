-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLargeTest
public import RetLargeTotal

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

namespace Guard
variable {g : Guard} {s : StateTb} {n x : Nat} {t : TbTagVal}
  {fmt : Layout} {raw : Bytes} {pos : Nat → Option Nat}

theorem call [UnitEntry] (contract : Reader false true fmt raw n pos)
    (page : Page s g.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (loan : Ref s accessorStruct g.v t) (positive : 0 < n)
    (fit : raw.length < Retained.limit) (measure : pos n = some x) (le : x ≤ raw.length) :
    ∃ z, Steps selected (g.ask s t) (g.measured z x) ∧ Stable s z := by
  let st := g.ask s t
  have view : Stable s st := overlay _ _
  let ls := g.slots unset unset dead dead unset unset dead
  let ts := g.tags .none .none
  let suspended := g.k.frame singleLargeId 2 4 ls ts
  let k := nextLink st suspended g.k.rest 6 4
  have args : Params st [accessor] [g.v] [t] := .shared (loan.live.keep view.toPreserve) .nil
  have go : evalStepTbWith selected {} 0 st = continuing
      (enterCalleeTb {} selected suspended g.k.rest st totalLengthId totalLengthBody
        [(accessor,g.v)] [t] (localPlace 6) (some 4)) := by rfl
  let ⟨u,_,push,pres,top,ready⟩ := direct (s := st) (p := selected) (id := totalLengthId)
    (body := totalLengthBody) (page.header.keep view.toPreserve).call below args rfl rfl rfl go
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more
    let r : Receiver := ⟨k,g.v,tv⟩
    have input := page.keep (view.toPreserve.trans pres)
    let ⟨z,body,same⟩ := Receiver.total (r := r) contract input top.below
      (input.header.ref inner) positive fit measure le
    let cur := r.finished z x
    have eq : Stable z cur := overlay _ _
    have small := Nat.lt_of_le_of_lt le fit
    have ret : evalStepTbWithState selected {} 0 cur =
        retDirect cur st.nextFrameId (r.finalSlots x) g.k singleLargeId 4 6 singleLargeBody.locals
          ls ts unsigned (usize x) .none := by rfl
    let ⟨last,done,keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
      (eq.top (same.top top)) (slots := r.finalSlots x) (tys := singleLargeBody.locals)
      (ls := ls) (ts := ts) (dst := 6) (fun _ => rfl) (valid small)
      (fun _ => rfl) (old := none) rfl rfl rfl ret
    exact ⟨last,push.thenDo (body.thenDo done),view.trans keep⟩

/-- The non-singleton arm avoids the total_length call altogether. -/
theorem body [UnitEntry] (reader : Reader false true fmt raw n pos)
    (page : Page s g.v fmt raw n) (below : Below s.nextFrameId s.tbState.frames)
    (ref : Ref s accessorStruct g.v g.t) (threshold : g.sz < Retained.limit)
    (fit : raw.length < Retained.limit) (measure : pos n = some x) (le : x ≤ raw.length) :
    ∃ z, Steps selected (g.initial s)
      (g.finished z (if n = 1 then decide (g.sz ≤ x) else false)) ∧ Stable s z := by
  let ⟨u,start,prior⟩ := count page.header below ref
  have safe : n < Retained.limit := Nat.lt_of_le_of_lt page.header.fit (by decide)
  have test := testCount g u safe
  unfold jump at test
  cases Decidable.em (n = 1) with
  | inr miss =>
    rw [ite_eq_right miss] at test
    rw [ite_eq_right miss]
    exact ⟨u,start.thenDo (test.thenDo (many g u)),prior⟩
  | inl once =>
    rw [ite_eq_left once] at test
    rw [ite_eq_left once]
    let ⟨v,y,loan,keep,arg⟩ := one (g := g) (ref.keep prior.toPreserve)
    let ready := prior.trans keep
    let ⟨z,done,result⟩ := call (g := g) reader (page.keep ready.toPreserve)
      (stillBelow ready below) arg (by rw [once]; exact Nat.zero_lt_succ _) fit measure le
    have check := Guard.check g z (Nat.lt_of_le_of_lt le fit) threshold
    exact ⟨z,start.thenDo (test.thenDo (loan.thenDo (done.thenDo check))),ready.trans result⟩

end Guard
end Removals.Large
