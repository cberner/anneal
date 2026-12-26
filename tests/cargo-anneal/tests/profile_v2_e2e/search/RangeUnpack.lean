-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RangeCall

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

variable [UnitEntry]

abbrev cont (last : Bool) := if last then 9 else 4

abbrev after (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) :=
  pc p s last x (target last) 2 (row unset unset (live (optionWord y)) dead dead dead) someTag

abbrev unpack (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) :=
  pc p s last x (target last+1) 0 (row unset (live (flow y)) unset dead dead dead)

abbrev project (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) :=
  pc p s last x (cont last) 0 (row unset (live (flow y)) dead dead dead dead)

theorem split (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) (fit : Fits y) :
    Steps selected (response p s last x y) (unpack p s last x y) := by
  have clear : Steps selected (response p s last x y) (after p s last x y) := by
    cases last <;> exact Steps.move rfl (Steps.one rfl)
  refine clear.thenDo ?_
  cases last with
  | false =>
    exact Steps.one (eval_core (s'' := after p s false x y)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (tryWord _ 5 someTag y)
      (write_at (flowValid fit) rfl rfl rfl rfl))
  | true =>
    exact Steps.one (eval_core (s'' := after p s true x y)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (tryWord _ 15 someTag y)
      (write_at (flowValid fit) rfl rfl rfl rfl))

theorem take_some (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) :
    Steps selected (unpack p s last x y) (project p s last x y) := by
  cases last <;> (
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (Search.disc_valid none)
      rfl rfl rfl rfl) ?_
    exact Steps.one (Search.eval_switch (bits := BitVec.ofNat 128 0)
      rfl rfl rfl rfl rfl rfl rfl rfl))

theorem endpoint (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) (fit : Fits y) :
    Steps selected (response p s last x y) (finish p s last x y) := by
  refine (split p s last x y fit).thenDo ((take_some p s last x y).thenDo ?_)
  cases last <;> (
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
    exact Steps.one rfl)

theorem read (p : ValueArgs) {s : StateTb} {fmt : Layout} {raw : Bytes}
    {n x y : Nat} {pos : Nat → Option Nat} {last : Bool}
    (reader : Reader false last fmt raw n pos) (page : Page s p.v fmt raw n)
    (below : Below s.nextFrameId s.tbState.frames) (bound : p.i < n)
    (measured : pos (if last then p.i+1 else p.i) = some y) (le : y ≤ raw.length)
    (base : Shared s accessorStruct p.v p.t) :
    ∃ u, Steps selected (lending p s last x) (finish p u last x y) ∧ Stable s u := by
  have index : Fits p.i := Nat.lt_trans bound (Nat.lt_of_le_of_lt page.header.fit (by decide))
  let ⟨u,t,setup,keep,loan⟩ := share p last x (page.header.ref base) index
  let ⟨z,exec,final⟩ := invoke_reader (x := x) p reader (page.keep keep.toPreserve)
    (stillBelow keep below) bound measured le loan
  exact ⟨z,setup.thenDo (exec.thenDo
    (endpoint p z last x y (Nat.lt_of_le_of_lt le page.table.size))),keep.trans final⟩

end Removals.ValueRange
