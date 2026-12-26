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

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev occupied (fmt : Layout) (xs : List Entry) :=
  leafBytes fmt xs.length (payloadBytes xs)

private theorem origin (raw : Bytes) (w : Option Nat) (table base : Nat) :
    Retained.boundary raw w table base 0 = some base := by
  cases w <;> rfl

/-- The last value ends exactly at redb's occupied-byte count. In
particular, an unused suffix of the page does not make a value large. -/
theorem measured {fmt : Layout} {raw : Bytes} {xs : List Entry}
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs) :
    ∃ base, Retained.keyPositions fmt raw xs.length xs.length = some base ∧
      Retained.valuePositions fmt raw xs.length base xs.length = some (occupied fmt xs) := by
  have pos : 0 < xs.length := by
    cases xs with
    | nil => exact False.elim (fits.1 rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  let ⟨base,values,keys,start,v,k,size⟩ :=
    splitMeasurement pos (Nat.le_refl _) (Retained.measurements decoded fits).2
  let ⟨cut,first,k₁,k₀,valid,_,keyBytes⟩ := endpoints k
  let ⟨finish,pivot,v₁,v₀,sorted,_,valueBytes⟩ := endpoints v
  have same : cut = base := Option.some.inj (k₁.symm.trans start)
  have begin : first = 4 + offsets fmt.keyWidth xs.length + offsets fmt.valueWidth xs.length :=
    Option.some.inj (k₀.symm.trans (origin _ _ _ _))
  have mid : pivot = base := Option.some.inj (v₀.symm.trans (origin _ _ _ _))
  subst cut pivot
  refine ⟨base,start,?_⟩
  unfold occupied leafBytes
  rw [← begin,size,keyBytes,valueBytes,Nat.add_comm (finish - base),← Nat.add_assoc,
    Nat.add_sub_of_le valid,Nat.add_sub_of_le sorted]
  exact v₁

end Removals.Large
