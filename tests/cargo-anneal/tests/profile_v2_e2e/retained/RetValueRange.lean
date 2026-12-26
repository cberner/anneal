-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueLoad

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (Table View LimitedAt bytes slice pageTag pagePlace portion halfOpen packedSlice packedTag
  get_core try_core packed_valid disc disc_valid eval_switch use_slice binary)

abbrev Window.rangeSlots (w : Window) (x : LocalSlot) (tail : List LocalSlot) :=
  w.k.scan (List.replicate 8 unset ++ [live w.page,x] ++ tail ++
    [unset,unset,dead,unset,dead,dead,dead,live w.page])

abbrev Window.sizing (w : Window) (s : StateTb) :=
  w.k.p.k.atPc s valueEndId 30 0 (w.rangeSlots unset [word w.start,unset,word w.start,word 4])
    (w.k.loadTags w.loan w.original)

abbrev Window.ends (w : Window) (s : StateTb) :=
  w.k.p.k.atPc s valueEndId 31 3 (w.rangeSlots unset [word w.start,word w.stop,dead,dead])
    (w.k.loadTags w.loan w.original)

abbrev Window.rangeCall (w : Window) (s : StateTb) :=
  w.k.p.k.atPc s valueEndId 31 6 (w.rangeSlots (live (halfOpen w.start w.stop)) [dead,dead,dead,dead])
    (w.k.loadTags w.loan w.original)

theorem start_range [UnitEntry] (w : Window) (s : StateTb) (fit : Fits w.start) :
    Steps selected (w.loaded s) (w.sizing s) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem end_range [UnitEntry] (w : Window) (s : StateTb) (lo : Fits w.start) (hi : Fits w.stop) :
    Steps selected (w.sizing s) (w.ends s) := by
  have four : Fits 4 := by unfold Fits; decide
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add lo four hi)) hi.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl hi.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem make_range [UnitEntry] (w : Window) (s : StateTb) (lo : Fits w.start) (hi : Fits w.stop) :
    Steps selected (w.ends s) (w.rangeCall s) := by
  unfold Window.rangeCall halfOpen
  rw [show UInt64.ofNat w.start = UInt64.ofNat (BitVec.ofNat 128 w.start).toNat from
    congrArg _ lo.bits.symm, show UInt64.ofNat w.stop =
      UInt64.ofNat (BitVec.ofNat 128 w.stop).toNat from congrArg _ hi.bits.symm]
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem offset_range [UnitEntry] (w : Window) (s : StateTb) (hi : Fits w.stop) :
    Steps selected (w.loaded s) (w.rangeCall s) := by
  have lo : Fits w.start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  exact Steps.thenDo (start_range w s lo) (Steps.thenDo (end_range w s lo hi) (make_range w s lo hi))

end Removals.ValueEnd
