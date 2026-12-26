-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueRange

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (Table View LimitedAt bytes slice pageTag pagePlace portion halfOpen packedSlice packedTag
  get_core try_core packed_valid disc disc_valid eval_switch use_slice binary)

abbrev Window.getSlots (w : Window) (x y : LocalSlot) :=
  w.k.scan (List.replicate 7 unset ++ [live (packedSlice false w.piece),x,y] ++
    [dead,dead,dead,dead,unset,unset,dead,unset,dead,dead,dead,live w.page])

abbrev Window.getTags (w : Window) (t : TbTagVal) :=
  w.k.scanTags (List.replicate 7 .none ++ [packedTag t] ++ List.replicate 13 .none ++ [w.original])

abbrev Window.fromGet (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 32 0 (w.getSlots unset unset) (w.getTags t)

abbrev Window.toTry (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 32 2 (w.getSlots dead dead) (w.getTags t)

abbrev Window.decideSlots (w : Window) (x y : LocalSlot) :=
  w.k.scan (List.replicate 6 unset ++ [live (packedSlice true w.piece),x] ++
    List.replicate 6 dead ++ [unset,y,dead,unset,dead,dead,dead,live w.page])

abbrev Window.decideTags (w : Window) (t : TbTagVal) :=
  w.k.scanTags (List.replicate 6 .none ++ [packedTag t] ++ List.replicate 14 .none ++ [w.original])

abbrev Window.fromTry (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 33 0 (w.decideSlots unset unset) (w.decideTags t)

abbrev Window.branch (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 33 3 (w.decideSlots dead (live (disc none))) (w.decideTags t)

abbrev Window.good (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 34 0 (w.decideSlots dead unset) (w.decideTags t)

abbrev Window.chunk (w : Window) (raw : Bytes) := (raw.drop w.start).take 4

variable {w : Window} {s : StateTb} {raw xs : Bytes} {t : TbTagVal}

theorem Window.get_step [UnitEntry] (page : View s w.page w.loan raw) (limit : LimitedAt s.mem w.p)
    (below : Below s.nextFrameId s.tbState.frames) (bound : w.stop ≤ raw.length) :
    ∃ u t, Steps selected (w.rangeCall s) (w.fromGet u t) ∧ Stable s u ∧
      View u w.piece t (w.chunk raw) := by
  let st := w.rangeCall s
  have ready : Stable s st := overlay _ _
  let ⟨u,t,exec,keep,piece⟩ := get_core (p := w.p) (len := w.len)
    (page.keep ready.toPreserve) below limit (Nat.le_add_right w.start 4) bound 58
  have diff : w.start + 4 - w.start = 4 := Nat.add_sub_cancel_left _ _
  rw [diff] at piece
  refine ⟨u,t,Steps.one ?_,ready.trans keep,piece⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (packed_valid piece false) rfl rfl rfl rfl)

theorem Window.try_step [UnitEntry] (piece : View s w.piece t xs)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u b, Steps selected (w.fromGet s t) (w.fromTry u b) ∧ Stable s u ∧
      View u w.piece b xs := by
  let st := w.toTry s t
  have clear : Steps selected (w.fromGet s t) st := Steps.move rfl (Steps.one rfl)
  have ready : Stable s st := overlay _ _
  let ⟨u,b,exec,keep,active⟩ := try_core (piece.keep ready.toPreserve) below 57
  refine ⟨u,b,Steps.thenDo clear (Steps.one ?_),ready.trans keep,active⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (packed_valid active true) rfl rfl rfl rfl)

theorem take_success [UnitEntry] (w : Window) (s : StateTb) (t : TbTagVal) :
    Steps selected (w.fromTry s t) (w.good s t) := by
  have test : Steps selected (w.fromTry s t) (w.branch s t) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (disc_valid none) rfl rfl rfl rfl)
  exact Steps.thenDo test (Steps.one (eval_switch (bits := BitVec.ofNat 128 0)
    rfl rfl rfl rfl rfl rfl rfl rfl))

end Removals.ValueEnd
