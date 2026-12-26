-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetExec

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev columnTags (t : TbTagVal) :=
  [TbTagVal.none,t,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,
   .none,.none,.none,.none,.none,.none,.none,.none]

abbrev columnSlots (v : Val) (i j : Nat) (out : LocalSlot) :=
  [out, live v, word i, word j, dead, dead, dead, unset, dead, dead, dead, dead,
   dead, unset, dead, dead, dead, dead, dead, dead, unset]

abbrev columnIn (id : Nat) (k : Link) (s : StateTb) (v : Val) (tag : TbTagVal) (i j : Nat) :=
  k.atPc s id 0 0 (columnSlots v i j unset) (columnTags tag)

abbrev columnOut (id : Nat) (k : Link) (s : StateTb) (v : Val) (tag : TbTagVal) (i j x : Nat) :=
  k.atPc s id 9 0 (columnSlots v i j (word x)) (columnTags tag)

/-- Interface of length_of_values and length_of_keys. Each is responsible
for its own two endpoint lookups and their checked difference. -/
def Column [UnitEntry] (id : Nat) (fmt : Layout) (raw : Bytes) (n : Nat)
    (positions : Nat → Option Nat) : Prop :=
  ∀ {s : StateTb} {v : Val} {t : TbTagVal} {i j amount : Nat} (k : Link),
    Page s v fmt raw n → Shared s accessorStruct v t → Below s.nextFrameId s.tbState.frames →
    i < j → j ≤ n → amount < Retained.limit →
    Retained.distance raw.length positions i j = some amount →
    ∃ u, Steps selected (columnIn id k s v t i j) (columnOut id k u v t i j amount) ∧ Stable s u

abbrev columnId (key : Bool) : Nat := if key then lengthKeysId else lengthValuesId

abbrev columnBody (key : Bool) : Body := if key then lengthKeysBody else lengthValuesBody

theorem columnCall [UnitEntry] {v : Val} {n i j amount : Nat} {st : StateTb}
    {fmt : Layout} {raw : Bytes} {positions : Nat → Option Nat}
    (key : Bool) (contract : Column (columnId key) fmt raw n positions)
    (page : Page st v fmt raw n) (below : Below st.nextFrameId st.tbState.frames)
    (range : i < j) (bound : j ≤ n) (fit : amount < Retained.limit)
    (measure : Retained.distance raw.length positions i j = some amount)
    {tag : TbTagVal} (share : Shared st accessorStruct v tag)
    {outer : Link} {src ix dst target : Nat} {ls ls' : List LocalSlot} {ts : List TbTagVal}
    (call : evalStepTbWith selected {} 0 st = continuing (enterCalleeTb {} selected
      (outer.frame lengthPairsId src ix ls ts) outer.rest st (columnId key) (columnBody key)
      [(accessor,v),(unsigned,usize i),(unsigned,usize j)] [tag,.none,.none]
      (localPlace dst) (some target)))
    (output : ∀ u, resolvePlaceDestTb lengthPairsBody.locals ls ts u (localPlace dst) machine =
      .ok (imm dst, u))
    (prev : get ls dst = some unset) (wr : Borrowed.set ls dst (word amount) = some ls')
    (tags : Borrowed.set ts dst .none = some ts)
    (ret : ∀ z tv, let k := nextLink st (outer.frame lengthPairsId src ix ls ts) outer.rest dst target
      let current := columnOut (columnId key) k z v tv i j amount
      evalStepTbWithState selected {} 0 current =
        retDirect current st.nextFrameId (columnSlots v i j (word amount)) outer lengthPairsId
          target dst lengthPairsBody.locals ls ts machine (usize amount) .none) :
    ∃ u, Steps selected st (outer.atPc u lengthPairsId target 0 ls' ts) ∧ Stable st u := by
  let k := nextLink st (outer.frame lengthPairsId src ix ls ts) outer.rest dst target
  have args : Params st [accessor,unsigned,unsigned] [v,usize i,usize j] [tag,.none,.none] :=
    .shared share (.plain rfl (.plain rfl .nil))
  have small : j < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans bound page.header.fit) (by decide)
  have ok := rangeArgs page.header (Nat.lt_trans range small) small
  let ⟨u, _, push, pres, top, ready⟩ := direct (s := st) (p := selected) (id := columnId key)
    (body := columnBody key) ok below args rfl (by cases key <;> rfl) (by cases key <;> rfl) call
  cases ready with
  | plain bad _ => cases bad
  | @shared _ _ tv _ _ _ inner more =>
    cases more with
    | plain _ more =>
      cases more with
      | plain _ more =>
        cases more
        let ⟨z, body, same⟩ := contract k (page.keep pres) inner top.below range bound fit measure
        let cur := columnOut (columnId key) k z v tv i j amount
        have eq : Stable z cur := overlay _ _
        let ⟨last, done, keep⟩ := pop ((pres.trans same.toPreserve).trans eq.toPreserve)
          (eq.top (same.top top)) (slots := columnSlots v i j (word amount))
          (tys := lengthPairsBody.locals) (ls := ls) (ts := ts) (dst := dst)
          (fun _ => rfl) (valid fit) output prev wr tags (ret z tv)
        have introStep : Steps selected st (columnIn (columnId key) k u v tv i j) := by
          unfold k
          cases key <;> exact push
        exact ⟨last, introStep.thenDo (body.thenDo done), keep⟩

end Removals
