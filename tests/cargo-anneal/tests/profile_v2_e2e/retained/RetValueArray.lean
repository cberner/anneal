-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueUse

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

open Search (Table View LimitedAt bytes slice pageTag pagePlace portion halfOpen packedSlice packedTag
  get_core try_core packed_valid disc disc_valid eval_switch use_slice binary)
open Search (arrayResult arrayBytes word32 array_from_slice array_unwrap int_from_array
  arrayResultValid arrayValid word32Valid wordValue cast_word)

abbrev Window.readLocals (w : Window) (x y z arg : LocalSlot) :=
  w.k.scan ([unset,x,y,z,arg,live w.piece,live (packedSlice true w.piece)] ++
    List.replicate 7 dead ++ [unset,unset,dead,unset,dead,dead,dead,live w.page])

abbrev Window.readTags (w : Window) (t a : TbTagVal) :=
  w.retagTags t .none a .none

abbrev Window.fromArray (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.p.k.atPc s valueEndId 37 0 (w.readLocals unset unset (live (arrayResult xs)) unset)
    (w.readTags t a)

abbrev Window.afterArray (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.p.k.atPc s valueEndId 37 1 (w.readLocals unset unset (live (arrayResult xs)) dead)
    (w.readTags t a)

abbrev Window.fromUnwrap (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.p.k.atPc s valueEndId 38 0 (w.readLocals unset (live (arrayBytes xs)) unset dead)
    (w.readTags t a)

abbrev Window.afterUnwrap (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.p.k.atPc s valueEndId 38 1 (w.readLocals unset (live (arrayBytes xs)) dead dead)
    (w.readTags t a)

abbrev Window.fromWord (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.p.k.atPc s valueEndId 39 0 (w.readLocals (live (word32 xs)) unset dead dead)
    (w.readTags t a)

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.array_step [UnitEntry] (t a : TbTagVal) {b : TbTagVal} (view : View s w.piece b xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 4) :
    ∃ u, Steps selected (w.toArray s t a b) (w.fromArray u t a xs) ∧ Stable s u := by
  let st := w.toArray s t a b
  have ready : Stable s st := overlay _ _
  let ⟨u,exec,keep⟩ := array_from_slice (view.keep ready.toPreserve) below size 54
  refine ⟨u,Steps.one ?_,ready.trans keep⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (arrayResultValid size) rfl rfl rfl rfl)

theorem Window.unwrap_step [UnitEntry] (w : Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) :
    Steps selected (w.fromArray s t a xs) (w.fromUnwrap s t a xs) := by
  let st := w.afterArray s t a xs
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (array_unwrap st 53 size) (write_at (arrayValid size) rfl rfl rfl rfl)

theorem Window.word_step [UnitEntry] (w : Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) :
    Steps selected (w.fromUnwrap s t a xs) (w.fromWord s t a xs) := by
  let st := w.afterUnwrap s t a xs
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (int_from_array st 52 size) (write_at (word32Valid size) rfl rfl rfl rfl)

abbrev Window.varDone (w : Window) (s : StateTb) (x : Nat) :=
  getterOut false true w.k.p.k s x
    ([live w.k.p.v,word w.k.p.i,dead,dead,dead,dead,dead,unset,dead,unset] ++
      List.replicate 9 dead ++ [unset,dead,unset,dead,dead,unset,dead,unset,dead,dead,dead,
        dead,dead,dead,unset,unset,unset,dead,dead,dead,dead,unset,unset] ++ noExtra ++
      List.replicate 14 dead ++ [unset,unset,dead,unset,dead,dead,dead,live w.page])
    ([w.k.p.t] ++ List.replicate 70 .none ++ [w.original])

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.widen [UnitEntry] (w : Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) (fit : Fits (wordValue xs)) :
    Steps selected (w.fromWord s t a xs) (w.varDone s (wordValue xs)) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (cast_word rfl size) fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (fit.someResult rfl) fit.option rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem Window.finish [UnitEntry] (piece : View s w.piece t xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 4)
    (fit : Fits (wordValue xs)) :
    ∃ u, Steps selected (w.good s t) (w.varDone u (wordValue xs)) ∧ Stable s u := by
  let ⟨z,a,b,loan,before,view⟩ := Window.read_step (w := w) piece
  have fresh : Below z.nextFrameId z.tbState.frames := by
    rw [before.frames]
    exact fun f h => Nat.lt_of_lt_of_le (below f h) before.next
  let ⟨u,call,keep⟩ := Window.array_step (w := w) t a view fresh size
  exact ⟨u,Steps.thenDo loan (Steps.thenDo call (Steps.thenDo (w.unwrap_step u t a size)
    (Steps.thenDo (w.word_step u t a size) (w.widen u t a size fit)))),before.trans keep⟩

end Removals.ValueEnd
