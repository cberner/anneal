-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueFixed

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (tableAt widthPtr)

/-- The value offset table follows the key offset table when one exists. -/
abbrev offset (p : ValueArgs) (fmt : Layout) (n : Nat) :=
  tableAt p.i + offsets fmt.keyWidth n

theorem position {base x n : Nat} {p : ValueArgs} {fmt : Layout} {raw : Bytes}
    (eq : fmt.valueWidth = none)
    (pos : Retained.valuePositions fmt raw n base (p.i+1) = some x) :
    offset p fmt n + 4 ≤ raw.length ∧ Search.wordValue ((raw.drop (offset p fmt n)).take 4) = x := by
  unfold Retained.valuePositions at pos
  rw [eq] at pos
  change readWord raw (4 + offsets fmt.keyWidth n + 4*p.i) 4 = some x at pos
  rw [Nat.add_assoc, Nat.add_comm (offsets fmt.keyWidth n), ← Nat.add_assoc] at pos
  change readWord raw (offset p fmt n) 4 = some x at pos
  unfold readWord at pos
  cases Nat.lt_or_ge raw.length (offset p fmt n + 4) with
  | inl outside => rw [ite_eq_right (Nat.not_le_of_lt outside)] at pos; cases pos
  | inr inside =>
    rw [ite_eq_left inside] at pos
    exact ⟨inside,Option.some.inj pos⟩

abbrev initialSlots (p : ValueArgs) :=
  head p ++ [dead,unset,dead,unset] ++ List.replicate 9 dead ++
    [unset,dead,unset,dead,dead,unset,dead,unset,dead,dead,dead,dead,dead,dead,unset,unset,unset]

abbrev stepsAt (p : ValueArgs) (s : StateTb) (bb pc : Nat) (xs : List LocalSlot) :=
  p.k.atPc s valueEndId bb pc (initialSlots p ++ xs ++ conversionSlots) (flags p)

abbrev noExtra := [dead,dead,dead,dead,dead,dead,unset,unset]

abbrev marker (p : ValueArgs) (a b c : LocalSlot) :=
  initialSlots p ++ [word (tableAt p.i),dead,dead,dead,unset,unset,a,b,c] ++
    [dead,dead,dead,unset,unset] ++ conversionSlots

abbrev testing (p : ValueArgs) (s : StateTb) :=
  p.k.atPc s valueEndId 22 5 (marker p unit unset unset) (flags p)

abbrev checking (p : ValueArgs) (s : StateTb) (ptr : PtrVal) (tag : TbTagVal) :=
  p.k.atPc s valueEndId 22 6 (marker p unit unset (live (.ptr ptr)))
    ([TbTagVal.none,p.t] ++ List.replicate 43 .none ++ [tag] ++ List.replicate 27 .none)

abbrev wide (p : ValueArgs) (s : StateTb) (w : Option Nat) :=
  p.k.atPc s valueEndId 23 0 (marker p unit (live (.bool w.isNone)) unset) (flags p)

abbrev scale (p : ValueArgs) (s : StateTb) :=
  stepsAt p s 20 2 ([unset,unset,word 4,word p.i,unset,unset] ++ noExtra)

abbrev add (p : ValueArgs) (s : StateTb) :=
  stepsAt p s 21 3 ([unset,word (4*p.i),dead,dead,unset,unset] ++ noExtra)

theorem size_position [UnitEntry] (b : ValueArgs) (s : StateTb) (fit : Fits b.i) :
    Steps selected (arm b s none) (scale b s) := by
  let frame := stepsAt b s 19 5 ([unset,unset,unset,dead,unset,unset] ++ noExtra)
  have init : Steps selected (arm b s none) frame :=
    Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))
  apply init.thenDo
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl)

theorem scale_position [UnitEntry] (b : ValueArgs) (s : StateTb) (fit : Fits b.i) (prod : Fits (4*b.i)) :
    Steps selected (scale b s) (add b s) := by
  have four : Fits 4 := by unfold Fits; decide
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl (Fits.mul four fit prod)) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem find_position [UnitEntry] (b : ValueArgs) (s : StateTb) (fit : Fits b.i) (limit : Fits (tableAt b.i)) :
    Steps selected (arm b s none) (testing b s) := by
  have four : Fits 4 := by unfold Fits; decide
  have prod : Fits (4*b.i) := Nat.lt_of_le_of_lt (Nat.le_add_left _ 4) limit
  apply Steps.thenDo (size_position b s fit)
  apply Steps.thenDo (scale_position b s fit prod)
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Search.binary (.inr rfl) rfl rfl (Fits.add four prod limit)) limit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl limit.valid rfl rfl rfl rfl) ?_
  let mid := stepsAt b s 22 2 ([word (tableAt b.i),dead,dead,dead,unset,unset] ++ noExtra)
  refine Steps.move (t := mid) rfl ?_
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

end Removals.ValueEnd
