-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueLast

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

abbrev afterSlots (p : ValueArgs) (w j : Nat) (a y x l r : LocalSlot) :=
  fixedHead p w ++ [unset,a,y,x,l,r,live (flow j),dead,dead] ++ mathSlots

abbrev afterTags (p : ValueArgs) :=
  [TbTagVal.none,p.t] ++ List.replicate 12 .none ++ [someTag] ++ List.replicate 58 .none

abbrev afterKey (p : ValueArgs) (s : StateTb) (w j base : Nat) :=
  p.k.atPc s valueEndId 11 0 (afterSlots p w j unset unset (live (optionWord base)) unset unset) (afterTags p)

abbrev divide (p : ValueArgs) (s : StateTb) (w j base : Nat) :=
  p.k.atPc s valueEndId 11 2 (afterSlots p w j unset unset (live (optionWord base)) dead dead) (afterTags p)

abbrev inner (p : ValueArgs) (s : StateTb) (w j : Nat) (bb pc : Nat) (a y x : LocalSlot) :=
  p.k.atPc s valueEndId bb pc (afterSlots p w j a y x dead dead) (flags p)

abbrev readyVal (p : ValueArgs) (s : StateTb) (w j base : Nat) :=
  inner p s w j 13 4 (word base) (live (flow base)) dead

theorem keyCall [UnitEntry] (p : ValueArgs) {s : StateTb} {raw : Bytes} {fmt : Layout}
    {base j : Nat} {t : TbTagVal} (w : Nat)
    (page : Page s p.v fmt raw (j+1)) (below : Below s.nextFrameId s.tbState.frames)
    (keys : Reader true true fmt raw (j+1) (Retained.keyPositions fmt raw (j+1)))
    (pos : Retained.keyPositions fmt raw (j+1) (j+1) = some base)
    (le : base ≤ raw.length) (loan : Ref s accessorStruct p.v t) :
    ∃ z, Steps selected (beforeKey p s w j t) (afterKey p z w j base) ∧ Stable s z := by
  let st := beforeKey p s w j t
  have view : Stable s st := overlay _ _
  have step : ∃ z, Steps selected st (afterKey p z w j base) ∧ Stable st z := by
    exact getterCall (outer := p.k) (owner := valueEndId) (tys := valueEndBody.locals)
      (src := 8) (ix := 4) (dst := 14) (target := 11)
      (ls := afterSlots p w j unset unset unset unset unset) (ts := flags p)
      true keys (page.keep view.toPreserve) (stillBelow view below) (Nat.lt_succ_self j)
      page.table.size pos le (loan.live.keep view.toPreserve) rfl (fun _ => rfl)
      rfl rfl rfl (fun _ _ _ => rfl)
  let ⟨z,done,keep⟩ := step
  exact ⟨z,done,view.trans keep⟩

theorem keyPosition [UnitEntry] (p : ValueArgs) (s : StateTb) (w j : Nat) {base : Nat}
    (fits : Fits base) :
    Steps selected (afterKey p s w j base) (readyVal p s w j base) := by
  let result := live (flow base)
  let pos := inner p s w j
  have clear : Steps selected (afterKey p s w j base) (divide p s w j base) :=
    Steps.move rfl (Steps.one rfl)
  have unpack : Steps selected (divide p s w j base) (pos 12 0 unset result unset) :=
    Steps.one (eval_core (s'' := divide p s w j base)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (tryWord _ 13 someTag base)
      (write_at (flowValid fits) rfl rfl rfl rfl))
  have take : Steps selected (pos 12 0 unset result unset) (pos 13 0 unset result dead) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl (Search.disc_valid none)
      rfl rfl rfl rfl) ?_
    exact Steps.one (Search.eval_switch (bits := BitVec.ofNat 128 0)
      rfl rfl rfl rfl rfl rfl rfl rfl)
  refine clear.thenDo (unpack.thenDo (take.thenDo ?_))
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fits.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fits.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Removals.ValueEnd
