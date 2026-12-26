-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueKey

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

abbrev carry (p : ValueArgs) (w j base : Nat) :=
  fixedHead p w ++ [unset,word base,live (flow base),dead,dead,dead,live (flow j),dead,dead,
    unset,dead,unset,dead,dead,unset,dead,unset,dead,dead]

abbrev scaling (p : ValueArgs) (s : StateTb) (w j base : Nat) :=
  p.k.atPc s valueEndId 16 2 (carry p w j base ++
    [unset,word w,word (p.i+1),dead,unset,unset,unset] ++ offsetSlots) (flags p)

abbrev adding (p : ValueArgs) (s : StateTb) (w j base : Nat) :=
  p.k.atPc s valueEndId 17 3 (carry p w j base ++
    [word (w*(p.i+1)),dead,dead,dead,unset,unset,unset] ++ offsetSlots) (flags p)

abbrev complete (p : ValueArgs) (s : StateTb) (x : Nat) :=
  getterOut false true p.k s x
    ([live p.v,word p.i,dead,dead,dead,dead,dead,unset] ++ scratch)
    ([p.t] ++ List.replicate 71 .none)

variable {base w : Nat}

theorem fixed_plus_one [UnitEntry] (b : ValueArgs) (s : StateTb) (j : Nat) (base : Nat) (fit : Fits (b.i+1))
    (width : Fits w) :
    Steps selected (readyVal b s w j base) (scaling b s w j base) := by
  have left : Fits b.i := Nat.lt_trans (Nat.lt_succ_self _) fit
  have one : Fits 1 := by unfold Fits; decide
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl width.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl left.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Search.binary (.inr rfl) rfl rfl (Fits.add left one fit)) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  exact Steps.one rfl

theorem fixed_mul [UnitEntry] (b : ValueArgs) (s : StateTb) (j : Nat) (base : Nat) (fit : Fits (b.i+1))
    (width : Fits w) (prod : Fits (w*(b.i+1))) :
    Steps selected (scaling b s w j base) (adding b s w j base) := by
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl (Fits.mul width fit prod)) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem fixed_add [UnitEntry] (b : ValueArgs) (s : StateTb) (j : Nat) (start : Fits base)
    (prod : Fits (w*(b.i+1))) (fit : Fits (base + w*(b.i+1))) :
    Steps selected (adding b s w j base) (complete b s (base + w*(b.i+1))) := by
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (Search.binary (.inr rfl) rfl rfl (Fits.add start prod fit)) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (fit.someResult rfl) fit.option rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

end Removals.ValueEnd
