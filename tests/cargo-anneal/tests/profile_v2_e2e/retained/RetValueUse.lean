-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueGet

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (Table View LimitedAt bytes slice pageTag pagePlace portion halfOpen packedSlice packedTag
  get_core try_core packed_valid disc disc_valid eval_switch use_slice binary)

abbrev Window.retagLocals (w : Window) (arg a tmp : LocalSlot) :=
  w.k.scan ([unset,unset,unset,unset,arg,a,live (packedSlice true w.piece)] ++
    List.replicate 7 dead ++ [unset,unset,dead,unset,dead,tmp,dead,live w.page])

abbrev Window.retagTags (w : Window) (t arg a tmp : TbTagVal) :=
  w.k.scanTags ([.none,.none,.none,.none,arg,a,packedTag t] ++
    List.replicate 12 .none ++ [tmp,.none,w.original])

abbrev Window.unpack (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 34 1 (w.retagLocals unset unset unset) (w.decideTags t)

abbrev Window.first (w : Window) (s : StateTb) (t a : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 34 2 (w.retagLocals unset unset (live w.piece))
    (w.retagTags t .none .none a)

abbrev Window.second (w : Window) (s : StateTb) (t a : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 34 4 (w.retagLocals unset (live w.piece) dead)
    (w.retagTags t .none a .none)

abbrev Window.toArray (w : Window) (s : StateTb) (t a b : TbTagVal) :=
  w.k.p.k.atPc s valueEndId 34 5 (w.retagLocals (live w.piece) (live w.piece) dead)
    (w.retagTags t b a .none)

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.unpack_step [UnitEntry] (view : View s w.piece t xs) :
    ∃ u a, Steps selected (w.good s t) (w.first u t a) ∧ Stable s u ∧ View u w.piece a xs := by
  let st := w.unpack s t
  have live70 : Steps selected (w.good s t) st := Steps.one rfl
  have ready : Stable s st := overlay _ _
  let ⟨u,a,exec,keep,piece⟩ := use_slice (tys := valueEndBody.locals)
    (ls := w.retagLocals unset unset unset) (ts := w.decideTags t)
    (op := .copy ⟨57,[.downcast 0,.field 0 slice]⟩) (view.keep ready.toPreserve) 70 rfl
  refine ⟨u,a,Steps.thenDo live70 (Steps.one ?_),ready.trans keep,piece⟩
  exact statement (body := valueEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl exec (write_local view.check rfl rfl rfl) rfl)

theorem Window.copy_step [UnitEntry] (t : TbTagVal) {a : TbTagVal} (view : View s w.piece a xs) :
    ∃ u b, Steps selected (w.first s t a) (w.second u t b) ∧ Stable s u ∧ View u w.piece b xs := by
  let st := w.first s t a
  have ready : Stable s st := overlay _ _
  let ⟨u,b,exec,keep,piece⟩ := use_slice (tys := valueEndBody.locals)
    (ls := w.retagLocals unset unset (live w.piece)) (ts := w.retagTags t .none .none a)
    (op := .copy ⟨70,[]⟩) (view.keep ready.toPreserve) 56 rfl
  refine ⟨u,b,Steps.move
    (t := w.k.p.k.atPc u valueEndId 34 3
      (w.retagLocals unset (live w.piece) (live w.piece)) (w.retagTags t .none b a)) ?_ ?_,ready.trans keep,piece⟩
  exact statement (body := valueEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl exec (write_local view.check rfl rfl rfl) rfl)
  exact Steps.one rfl

theorem Window.read_step [UnitEntry] (view : View s w.piece t xs) :
    ∃ u a b, Steps selected (w.good s t) (w.toArray u t a b) ∧ Stable s u ∧ View u w.piece b xs := by
  let ⟨z,r,load,keep,fst⟩ := Window.unpack_step (w := w) view
  let ⟨v,a,copy,after,snd⟩ := Window.copy_step (w := w) t fst
  have loan : ∃ u b, Steps selected (w.second v t a) (w.toArray u t a b) ∧ Stable v u ∧
      Ref u bytes w.piece b :=
    borrow (p := selected) (k := w.k.p.k) (body := valueEndBody) (id := valueEndId) (b := 34) (i := 4)
      (ts' := fun b => w.retagTags t b a .none) snd.ref rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,b,step,stay,fresh⟩ := loan
  exact ⟨u,a,b,Steps.thenDo load (Steps.thenDo copy step),keep.trans (after.trans stay),
    snd.retag stay.mem fresh.live⟩

end Removals.ValueEnd
