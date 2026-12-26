-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueMath

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

/-- The fixed-width path checks the previous pair index, looks up the end
of that pair's key and uses Rust checked arithmetic to advance to the requested
value boundary. The final page bound covers each intermediate. -/
theorem fixed [UnitEntry] (p : ValueArgs) {s : StateTb} {raw : Bytes} {fmt : Layout}
    {n base w x : Nat}
    (page : Page s p.v fmt raw n) (shared : Shared s accessorStruct p.v p.t)
    (below : Below s.nextFrameId s.tbState.frames) (bound : p.i < n)
    (keys : Reader true true fmt raw n (Retained.keyPositions fmt raw n))
    (pos : Retained.keyPositions fmt raw n n = some base)
    (eq : fmt.valueWidth = some w)
    (measure : Retained.valuePositions fmt raw n base (p.i+1) = some x) (le : x ≤ raw.length) :
    ∃ z, Steps selected (arm p s (some w)) (complete p z x) ∧ Stable s z := by
  unfold Retained.valuePositions at measure
  rw [eq] at measure
  change some (base + w*(p.i+1)) = some x at measure
  cases measure
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ j =>
    have fit : Fits (base + w*(p.i+1)) := Nat.lt_of_le_of_lt le page.table.size
    have mul : Fits (w*(p.i+1)) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
    have width : Fits w := by
      rw [Nat.mul_succ] at mul
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) mul
    have enough := Nat.le_trans (Nat.le_add_right base _) le
    have start : Fits base := Nat.lt_of_le_of_lt enough page.table.size
    have size : Fits (j+1) := Nat.lt_of_le_of_lt page.header.fit (by decide)
    have idx : Fits (p.i+1) := Nat.lt_of_le_of_lt bound size
    let ⟨u,copy,keep⟩ := fetch (p := p) page shared eq width
    let ⟨v,t,borrow,loaned,loan⟩ := countView (p := p) (page.header.keep keep.toPreserve)
      (shared.keep keep.toPreserve) w
    let seen := keep.trans loaned
    let ⟨r,load,readOk⟩ := readFixed (p := p) (page.header.keep seen.toPreserve)
      (shared.keep seen.toPreserve) w t
    let before := seen.trans readOk
    let ⟨z,call,final⟩ := keyCall p w (page.keep before.toPreserve) (stillBelow before below)
      keys pos enough (loan.keep readOk.toPreserve)
    refine ⟨z,copy.thenDo (borrow.thenDo (load.thenDo ?_)),before.trans final⟩
    refine (lastIndex p r w t size).thenDo (call.thenDo ((keyPosition p z w j start).thenDo ?_))
    exact (fixed_plus_one p z j base idx width).thenDo
      ((fixed_mul p z j base idx width mul).thenDo (fixed_add p z j start mul fit))

end Removals.ValueEnd
