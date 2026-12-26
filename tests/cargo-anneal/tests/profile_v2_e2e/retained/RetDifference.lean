-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetBegin

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev Pair.finalPc (p : Pair) (key : Bool) (s : StateTb) (b i : Nat)
    (out a x y m n diff : LocalSlot) :=
  p.k.atPc s (columnId key) b i
    (p.columnSlots out dead dead dead a dead dead dead dead unset x y dead dead m n diff)
    (Removals.columnTags p.t)

theorem subtractPositions [UnitEntry] (p : Pair) (key : Bool) (s : StateTb) {x y : Nat}
    (le : y ≤ x) (fit : x < Retained.limit) :
    Steps selected (p.gotStart key s x y)
      (columnOut (columnId key) p.k s p.v p.t p.i p.j (x - y)) := by
  let pc := p.finalPc key s
  let operands := pc 7 5 unset (word x) (word y) dead (word x) (word y) unset
  have small := Nat.lt_of_le_of_lt le fit
  have begin : Steps selected (p.gotStart key s x y) operands := by
    cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.move
      (assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl)
      (Steps.move rfl (Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl
        (valid small) rfl rfl rfl rfl)))))
  let returned := pc 8 1 (word (x-y)) (word x) (word y) dead (word x) (word y) unset
  have size := Nat.lt_of_le_of_lt (Nat.sub_le x y) fit
  have diff := difference fit (Nat.sub_add_cancel le).symm
  have math : Steps selected operands returned := by
    cases key <;> exact Steps.move (assignAt rfl rfl rfl rfl rfl rfl
      (checked (.inl rfl) rfl rfl diff) (validPair size) rfl rfl rfl rfl)
      (Steps.move rfl (Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl
        (valid size) rfl rfl rfl rfl)))
  refine begin.thenDo (math.thenDo ?_)
  cases key <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl
    (Steps.move rfl (Steps.one rfl))))

end Removals
