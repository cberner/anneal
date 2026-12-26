-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetKeys

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

theorem checkedSum {a b : Nat} (fits : a + b < Retained.limit) :
    evalBinOp .addWithOverflow (usize a) (usize b) = .ok (okVal (a + b)) := by
  have left := Nat.lt_of_le_of_lt (Nat.le_add_right a b) fits
  have right := Nat.lt_of_le_of_lt (Nat.le_add_left b a) fits
  have bound : a + b < intWidthModulus .isize := fits
  rw [evalBinOp_addWithOverflow_unsigned_eq .isize (small left) (small right),
    bv_toNat_ofNat_of_lt (Nat.lt_trans left (by decide : Retained.limit < Nat.pow 2 128)),
    bv_toNat_ofNat_of_lt (Nat.lt_trans right (by decide : Retained.limit < Nat.pow 2 128)),
    nat_mod_eq_of_lt bound, decide_eq_false (Nat.not_le_of_lt bound)]

abbrev Pair.added (p : Pair) (s : StateTb) (b i : Nat) (out x y pair : LocalSlot) :=
  p.k.atPc s lengthPairsId b i [out,live p.v,word p.i,word p.j,x,dead,dead,dead,y,dead,dead,dead,pair]
    (lengthTags p.t)

theorem addColumns [UnitEntry] (p : Pair) (s : StateTb) (a b : Nat) (fit : a + b < Retained.limit) :
    Steps selected (p.sum s 3 a b dead dead dead)
      (lengthOut p.k s p.v p.t p.i p.j (a + b)) := by
  let pc := p.added s
  refine Steps.move (t := pc 2 4 unset (word a) (word b) (live (okVal (a+b)))) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl (checked (.inr rfl) rfl rfl (checkedSum fit))
      (validPair fit) rfl rfl rfl rfl
  refine Steps.move (t := pc 3 0 unset (word a) (word b) (pendingPair (a+b))) rfl ?_
  refine Steps.move (t := pc 3 1 (word (a+b)) (word a) (word b) unset) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid fit) rfl rfl rfl rfl
  refine Steps.move (t := pc 3 2 (word (a+b)) (word a) dead unset) rfl ?_
  exact Steps.one rfl

end Removals
