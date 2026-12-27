-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetSecond
public import RetStart

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafHeader Anneal.Redb.LeafField

theorem rangeArgs {m : MemoryState} {v : Val} {n i j : Nat}
    (h : Header m v n) (left : i < Retained.limit) (right : j < Retained.limit) :
    Valid m [(accessor,v),(unsigned,usize i),(unsigned,usize j)] [accessor,unsigned,unsigned]
      [v,usize i,usize j] := by
  let ⟨aid, off, _, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, ?_, Anneal.Redb.LeafHeader.accessor_refs h.nested [] rfl rfl ?_,
    h.call.owned, h.call.disjoint⟩
  · change (true && (checkValV2 (usize i) unsigned && (checkValV2 (usize j) unsigned && true))) = true
    rw [valid left, valid right]
    rfl
  · have ok : refsValidInMemTb m accessor (argument aid off) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
    dsimp only [tbRefsValidList]
    rw [ok, h.nested]
    rfl

abbrev lengthTags (tag : TbTagVal) :=
  [TbTagVal.none,tag,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none,.none]

abbrev lengthSlots (v : Val) (i j : Nat) (out pair : LocalSlot) :=
  [out, live v, word i, word j, dead, dead, dead, dead, dead, dead, dead, dead, pair]

abbrev lengthIn (k : Link) (s : StateTb) (v : Val) (tag : TbTagVal) (i j : Nat) :=
  k.atPc s lengthPairsId 0 0 (lengthSlots v i j unset unset) (lengthTags tag)

abbrev lengthOut (k : Link) (s : StateTb) (v : Val) (tag : TbTagVal) (i j result : Nat) :=
  k.atPc s lengthPairsId 3 3 (lengthSlots v i j (word result) unset) (lengthTags tag)

/-- Contract on length_of_pairs from function entry to the return instruction.
Its arguments are restricted to nonempty ranges in the decoded page. -/
def Measures [UnitEntry] (fmt : Layout) (raw : Bytes) (n : Nat) : Prop :=
  ∀ {s : StateTb} {v : Val} {t : TbTagVal} {i j result : Nat} (k : Link),
    Page s v fmt raw n → Shared s accessorStruct v t → Below s.nextFrameId s.tbState.frames →
    i < j → j ≤ n → result < Retained.limit →
    Retained.lengthOfPairs fmt raw n i j = some result →
    ∃ u, Steps selected (lengthIn k s v t i j) (lengthOut k u v t i j result) ∧ Stable s u

end Removals
