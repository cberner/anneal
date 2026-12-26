-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueStart
public import LeafBounds
public import LeafSlice
public import LeafReadBytes

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp)

/-- value_end leaves its checked arithmetic pairs uninitialized until
their assignment. The fixed and variable cases have disjoint temporaries. -/
abbrev conversionSlots :=
  List.replicate 14 dead ++ [unset,unset,dead,unset,dead,dead,dead,unset]

abbrev offsetSlots :=
  [dead,dead,dead,dead,unset,unset,dead,dead,dead,dead,dead,dead,unset,unset] ++ conversionSlots

abbrev mathSlots :=
  [unset,dead,unset,dead,dead,unset,dead,unset,dead,dead,dead,dead,dead,dead,
   unset,unset,unset] ++ offsetSlots

abbrev scratch :=
  [dead,unset,dead,dead,dead,dead,dead,dead,dead,dead,dead] ++ mathSlots

abbrev flags (p : ValueArgs) :=
  [TbTagVal.none,p.t] ++ List.replicate 71 TbTagVal.none

abbrev head (p : ValueArgs) :=
  [unset,live p.v,word p.i,unset,dead,dead,dead]

abbrev countSlots (p : ValueArgs) (c ref : LocalSlot) :=
  [unset,live p.v,word p.i,unset,word p.i,c,ref,dead,unset] ++ scratch

abbrev countTags (p : ValueArgs) (t : TbTagVal) :=
  [TbTagVal.none,p.t,.none,.none,.none,.none,t] ++ List.replicate 66 TbTagVal.none

abbrev countPc (p : ValueArgs) (s : StateTb) (bb i : Nat)
    (c ref : LocalSlot) (t : TbTagVal) :=
  p.k.atPc s valueEndId bb i (countSlots p c ref) (countTags p t)

noncomputable abbrev input (p : ValueArgs) (s : StateTb) :=
  getterIn false true p.k s p.v p.t p.i

abbrev tagSlots (p : ValueArgs) (d : LocalSlot) :=
  head p ++ [unit,d] ++ scratch

abbrev mention (p : ValueArgs) (s : StateTb) :=
  p.k.atPc s valueEndId 3 3 (tagSlots p unset) (flags p)

theorem getCount [UnitEntry] (p : ValueArgs) {s : StateTb} {n : Nat} {tag : TbTagVal}
    (header : Header s.mem p.v n) (below : Below s.nextFrameId s.tbState.frames)
    (loan : Ref s accessorStruct p.v tag) :
    ∃ z, Steps selected (countPc p s 0 6 unset (live p.v) tag)
      (countPc p z 1 0 (word n) unset .none) ∧ Stable s z := by
  let st := countPc p s 0 6 unset (live p.v) tag
  have view : Stable s st := overlay _ _
  let ls := countSlots p unset unset
  let ts := flags p
  let suspended := p.k.frame valueEndId 0 6 ls ts
  let k := nextLink st suspended p.k.rest 5 1
  have args : Params st [accessor] [p.v] [tag] := .shared (loan.live.keep view.toPreserve) .nil
  have call : evalStepTbWith selected {} 0 st = continuing
      (enterCalleeTb {} selected suspended p.k.rest st Search.countId Search.countBody [(accessor,p.v)] [tag]
        (localPlace 5) (some 1)) := by rfl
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
        retDirect cur st.nextFrameId [word n,live p.v] p.k valueEndId 1 5 valueEndBody.locals ls ts
          unsigned (usize n) .none := by rfl
    let ⟨last, done, keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
      (eq.top (same.top top)) (slots := [word n, live p.v]) (tys := valueEndBody.locals)
      (ls := ls) (ts := ts) (dst := 5) (fun _ => rfl) (valid small)
      (fun _ => rfl) (old := none) rfl rfl rfl ret
    exact ⟨last, push.thenDo (body.thenDo done), view.trans keep⟩

theorem inBounds [UnitEntry] (p : ValueArgs) {s : StateTb} {n : Nat}
    (header : Header s.mem p.v n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) (index : p.i < n) :
    ∃ z, Steps selected (input p s) (mention p z) ∧ Stable s z := by
  have size : Fits n := Nat.lt_of_le_of_lt header.fit (by decide)
  have fit : Fits p.i := Nat.lt_trans index size
  have before : Steps selected (input p s) (countPc p s 0 5 unset unset .none) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
    exact Steps.move rfl (Steps.one rfl)
  have lent : ∃ u t, Steps selected (countPc p s 0 5 unset unset .none)
      (countPc p u 0 6 unset (live p.v) t) ∧ Stable s u ∧ Ref u accessorStruct p.v t := by
    exact borrow (src := 1) (dst := 6) (ts' := countTags p) (header.ref shared)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u, t, step, keep, loan⟩ := lent
  let ⟨z, count, done⟩ := getCount p (header.keep keep.toPreserve) (stillBelow keep below) loan
  refine ⟨z, before.thenDo (step.thenDo (count.thenDo ?_)), keep.trans done⟩
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inr (.inr rfl)) rfl rfl (fit.ge_false size index)) rfl rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Removals.ValueEnd
