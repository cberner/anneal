-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafGet
public import LeafReadBytes

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

section

abbrev Window.rangeSlots (w : Window) (x : LocalSlot) (tail : List LocalSlot) :=
  w.scan (List.replicate 8 unset ++ [live w.page]) ([x] ++ tail ++ [unset,unset,dead,unset,dead])

abbrev Window.sizing (w : Window) (s : StateTb) :=
  w.k.k.atPc s keyEndId offsetBlock 0 (w.rangeSlots unset [word w.start,unset,word w.start,word 4])
    (w.tags (List.replicate 8 .none ++ [w.loan]))

abbrev Window.ends (w : Window) (s : StateTb) :=
  w.k.k.atPc s keyEndId (offsetBlock+1) 3 (w.rangeSlots unset [word w.start,word w.stop,dead,dead])
    (w.tags (List.replicate 8 .none ++ [w.loan]))

abbrev Window.rangeCall (w : Window) (s : StateTb) :=
  w.k.k.atPc s keyEndId (offsetBlock+1) 6 (w.rangeSlots (live (halfOpen w.start w.stop)) [dead,dead,dead,dead])
    (w.tags (List.replicate 8 .none ++ [w.loan]))

theorem start_range (w : Window) (s : StateTb) (fit : Fits w.start) :
    Steps w.k.prog (w.loaded s) (w.sizing s) := by
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem end_range (w : Window) (s : StateTb) (lo : Fits w.start) (hi : Fits w.stop) :
    Steps w.k.prog (w.sizing s) (w.ends s) := by
  have four : Fits 4 := by unfold Fits; decide
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add lo four hi)) hi.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl hi.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem make_range (w : Window) (s : StateTb) (lo : Fits w.start) (hi : Fits w.stop) :
    Steps w.k.prog (w.ends s) (w.rangeCall s) := by
  unfold Window.rangeCall halfOpen
  rw [show UInt64.ofNat w.start = UInt64.ofNat (BitVec.ofNat 128 w.start).toNat from
    congrArg _ lo.bits.symm, show UInt64.ofNat w.stop =
      UInt64.ofNat (BitVec.ofNat 128 w.stop).toNat from congrArg _ hi.bits.symm]
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem offset_range (w : Window) (s : StateTb) (hi : Fits w.stop) :
    Steps w.k.prog (w.loaded s) (w.rangeCall s) := by
  have lo : Fits w.start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi
  exact Steps.thenDo (start_range w s lo) (Steps.thenDo (end_range w s lo hi) (make_range w s lo hi))

end

section

abbrev Window.getSlots (w : Window) (x y : LocalSlot) :=
  w.scan (List.replicate 7 unset ++ [live (packedSlice false w.piece),x])
    [y,dead,dead,dead,dead,unset,unset,dead,unset,dead]

abbrev Window.getTags (w : Window) (t : TbTagVal) :=
  w.tags (List.replicate 7 .none ++ [packedTag t,.none])

abbrev Window.fromGet (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+2) 0 (w.getSlots unset unset) (w.getTags t)

abbrev Window.toTry (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+2) 2 (w.getSlots dead dead) (w.getTags t)

abbrev Window.decideSlots (w : Window) (x y : LocalSlot) :=
  w.scan (List.replicate 6 unset ++ [live (packedSlice true w.piece),x,dead])
    [dead,dead,dead,dead,dead,unset,y,dead,unset,dead]

abbrev Window.decideTags (w : Window) (t : TbTagVal) :=
  w.tags (List.replicate 6 .none ++ [packedTag t,.none,.none])

abbrev Window.fromTry (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+3) 0 (w.decideSlots unset unset) (w.decideTags t)

abbrev Window.branch (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+3) 3 (w.decideSlots dead (live (disc none))) (w.decideTags t)

abbrev Window.good (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+5) 0 (w.decideSlots dead unset) (w.decideTags t)

abbrev Window.chunk (w : Window) (raw : Bytes) := (raw.drop w.start).take 4

variable {w : Window} {s : StateTb} {raw xs : Bytes} {t : TbTagVal}

theorem Window.get_step (page : View s w.page w.loan raw) (limit : LimitedAt s.mem w.p)
    (below : Below s.nextFrameId s.tbState.frames) (bound : w.stop ≤ raw.length) :
    ∃ u t, Steps w.k.prog (w.rangeCall s) (w.fromGet u t) ∧ Stable s u ∧
      View u w.piece t (w.chunk raw) := by
  let st := w.rangeCall s
  have ready : Stable s st := overlay _ _
  let ⟨u,t,exec,keep,piece⟩ := get_core (p := w.p) (len := w.len)
    (page.keep ready.toPreserve) below limit (Nat.le_add_right w.start 4) bound (offsetWord+6)
  have diff : w.start + 4 - w.start = 4 := Nat.add_sub_cancel_left _ _
  rw [diff] at piece
  refine ⟨u,t,Steps.one ?_,ready.trans keep,piece⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (packed_valid piece false) rfl rfl rfl rfl)

theorem Window.try_step (piece : View s w.piece t xs)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ u b, Steps w.k.prog (w.fromGet s t) (w.fromTry u b) ∧ Stable s u ∧
      View u w.piece b xs := by
  let st := w.toTry s t
  have clear : Steps w.k.prog (w.fromGet s t) st := Steps.move rfl (Steps.one rfl)
  have ready : Stable s st := overlay _ _
  let ⟨u,b,exec,keep,active⟩ := try_core (piece.keep ready.toPreserve) below (offsetWord+5)
  refine ⟨u,b,Steps.thenDo clear (Steps.one ?_),ready.trans keep,active⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (packed_valid active true) rfl rfl rfl rfl)

theorem take_success (w : Window) (s : StateTb) (t : TbTagVal) :
    Steps w.k.prog (w.fromTry s t) (w.good s t) := by
  have test : Steps w.k.prog (w.fromTry s t) (w.branch s t) := by
    refine Steps.move rfl ?_
    refine Steps.move rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (disc_valid none) rfl rfl rfl rfl)
  exact Steps.thenDo test (Steps.one (eval_switch (bits := BitVec.ofNat 128 0)
    rfl rfl rfl rfl rfl rfl rfl rfl))

end

section

abbrev Window.retagLocals (w : Window) (arg a tmp : LocalSlot) :=
  w.scan [unset,unset,unset,unset,arg,a,live (packedSlice true w.piece),dead,dead]
    [dead,dead,dead,dead,dead,unset,unset,dead,unset,dead] tmp

abbrev Window.retagTags (w : Window) (t arg a tmp : TbTagVal) :=
  w.tags [.none,.none,.none,.none,arg,a,packedTag t,.none,.none] tmp

abbrev Window.unpack (w : Window) (s : StateTb) (t : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+5) 1 (w.retagLocals unset unset unset) (w.decideTags t)

abbrev Window.first (w : Window) (s : StateTb) (t a : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+5) 2 (w.retagLocals unset unset (live w.piece))
    (w.retagTags t .none .none a)

abbrev Window.second (w : Window) (s : StateTb) (t a : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+5) 4 (w.retagLocals unset (live w.piece) dead)
    (w.retagTags t .none a .none)

abbrev Window.toArray (w : Window) (s : StateTb) (t a b : TbTagVal) :=
  w.k.k.atPc s keyEndId (offsetBlock+5) 5 (w.retagLocals (live w.piece) (live w.piece) dead)
    (w.retagTags t b a .none)

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.unpack_step (view : View s w.piece t xs) :
    ∃ u a, Steps w.k.prog (w.good s t) (w.first u t a) ∧ Stable s u ∧ View u w.piece a xs := by
  let st := w.unpack s t
  have activate : Steps w.k.prog (w.good s t) st := Steps.one rfl
  have ready : Stable s st := overlay _ _
  let ⟨u,a,exec,keep,piece⟩ := use_slice (tys := keyEndBody.locals)
    (ls := w.retagLocals unset unset unset) (ts := w.decideTags t)
    (op := .copy ⟨(offsetWord+5),[.downcast 0,.field 0 slice]⟩) (view.keep ready.toPreserve) offsetTemp rfl
  refine ⟨u,a,Steps.thenDo activate (Steps.one ?_),ready.trans keep,piece⟩
  exact statement (body := keyEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl exec (write_local view.check rfl rfl rfl) rfl)

theorem Window.copy_step (t : TbTagVal) {a : TbTagVal} (view : View s w.piece a xs) :
    ∃ u b, Steps w.k.prog (w.first s t a) (w.second u t b) ∧ Stable s u ∧ View u w.piece b xs := by
  let st := w.first s t a
  have ready : Stable s st := overlay _ _
  let ⟨u,b,exec,keep,piece⟩ := use_slice (tys := keyEndBody.locals)
    (ls := w.retagLocals unset unset (live w.piece)) (ts := w.retagTags t .none .none a)
    (op := .copy ⟨offsetTemp,[]⟩) (view.keep ready.toPreserve) (offsetWord+4) rfl
  refine ⟨u,b,Steps.move
    (t := w.k.k.atPc u keyEndId (offsetBlock+5) 3
      (w.retagLocals unset (live w.piece) (live w.piece)) (w.retagTags t .none b a)) ?_ ?_,ready.trans keep,piece⟩
  exact statement (body := keyEndBody) rfl rfl rfl rfl
    (assign (s' := u) rfl rfl exec (write_local view.check rfl rfl rfl) rfl)
  exact Steps.one rfl

theorem Window.read_step (view : View s w.piece t xs) :
    ∃ u a b, Steps w.k.prog (w.good s t) (w.toArray u t a b) ∧ Stable s u ∧ View u w.piece b xs := by
  let ⟨z,r,load,keep,fst⟩ := Window.unpack_step (w := w) view
  let ⟨v,a,copy,after,snd⟩ := Window.copy_step (w := w) t fst
  have loan : ∃ u b, Steps w.k.prog (w.second v t a) (w.toArray u t a b) ∧ Stable v u ∧
      Ref u bytes w.piece b :=
    borrow (p := w.k.prog) (k := w.k.k) (body := keyEndBody) (id := keyEndId) (b := (offsetBlock+5)) (i := 4)
      (ts' := fun b => w.retagTags t b a .none) snd.ref rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,b,step,stay,fresh⟩ := loan
  exact ⟨u,a,b,Steps.thenDo load (Steps.thenDo copy step),keep.trans (after.trans stay),
    snd.retag stay.mem fresh.live⟩

end

section

abbrev Window.readLocals (w : Window) (x y z arg : LocalSlot) :=
  w.scan [unset,x,y,z,arg,live w.piece,live (packedSlice true w.piece),dead,dead]
    [dead,dead,dead,dead,dead,unset,unset,dead,unset,dead]

abbrev Window.readTags (w : Window) (t a : TbTagVal) :=
  w.retagTags t .none a .none

abbrev Window.fromArray (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.k.atPc s keyEndId (offsetBlock+8) 0 (w.readLocals unset unset (live (arrayResult xs)) unset)
    (w.readTags t a)

abbrev Window.afterArray (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.k.atPc s keyEndId (offsetBlock+8) 1 (w.readLocals unset unset (live (arrayResult xs)) dead)
    (w.readTags t a)

abbrev Window.fromUnwrap (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.k.atPc s keyEndId (offsetBlock+9) 0 (w.readLocals unset (live (arrayBytes xs)) unset dead)
    (w.readTags t a)

abbrev Window.afterUnwrap (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.k.atPc s keyEndId (offsetBlock+9) 1 (w.readLocals unset (live (arrayBytes xs)) dead dead)
    (w.readTags t a)

abbrev Window.fromWord (w : Window) (s : StateTb) (t a : TbTagVal) (xs : Bytes) :=
  w.k.k.atPc s keyEndId (offsetBlock+10) 0 (w.readLocals (live (word32 xs)) unset dead dead)
    (w.readTags t a)

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.array_step (t a : TbTagVal) {b : TbTagVal} (view : View s w.piece b xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 4) :
    ∃ u, Steps w.k.prog (w.toArray s t a b) (w.fromArray u t a xs) ∧ Stable s u := by
  let st := w.toArray s t a b
  have ready : Stable s st := overlay _ _
  let ⟨u,exec,keep⟩ := array_from_slice (view.keep ready.toPreserve) below size (offsetWord+2)
  refine ⟨u,Steps.one ?_,ready.trans keep⟩
  exact eval_core (s'' := u) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exec (write_at (arrayResultValid size) rfl rfl rfl rfl)

theorem Window.unwrap_step (w : Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) :
    Steps w.k.prog (w.fromArray s t a xs) (w.fromUnwrap s t a xs) := by
  let st := w.afterArray s t a xs
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (array_unwrap st (offsetWord+1) size) (write_at (arrayValid size) rfl rfl rfl rfl)

theorem Window.word_step (w : Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) :
    Steps w.k.prog (w.fromUnwrap s t a xs) (w.fromWord s t a xs) := by
  let st := w.afterUnwrap s t a xs
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (int_from_array st offsetWord size) (write_at (word32Valid size) rfl rfl rfl rfl)

end

section

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.word (piece : View s w.piece t xs)
    (below : Below s.nextFrameId s.tbState.frames) (size : xs.length = 4) :
    ∃ u a, Steps w.k.prog (w.good s t) (w.fromWord u t a xs) ∧ Stable s u := by
  let ⟨z,a,b,loan,before,view⟩ := Window.read_step (w := w) piece
  have fresh : Below z.nextFrameId z.tbState.frames := by
    rw [before.frames]
    exact fun f h => Nat.lt_of_lt_of_le (below f h) before.next
  let ⟨u,call,keep⟩ := Window.array_step (w := w) t a view fresh size
  exact ⟨u,a,Steps.thenDo loan (Steps.thenDo call (Steps.thenDo (w.unwrap_step u t a size)
    (w.word_step u t a size))),before.trans keep⟩

private theorem advance_below {u : StateTb} (h : Below s.nextFrameId s.tbState.frames)
    (pres : Stable s u) : Below u.nextFrameId u.tbState.frames := by
  rw [pres.frames]
  exact fun f h' => Nat.lt_of_lt_of_le (h f h') pres.next

/-- From a borrowed page through the actual checked range get, successful
Option branch, array conversion and little-endian u32 decode. -/
theorem Window.read_offset {raw : Bytes} (page : View s w.page w.loan raw)
    (limit : LimitedAt s.mem w.p) (below : Below s.nextFrameId s.tbState.frames)
    (bound : w.stop ≤ raw.length) (fit : Fits w.stop) :
    ∃ u t a, Steps w.k.prog (w.loaded s) (w.fromWord u t a (w.chunk raw)) ∧
      Stable s u ∧ (w.chunk raw).length = 4 := by
  let ⟨r,tag,fetch,seen,data⟩ := Window.get_step (w := w) page limit below bound
  let ⟨v,t,choose,more,piece⟩ := Window.try_step (w := w) data (advance_below below seen)
  have good := seen.trans more
  have size : (w.chunk raw).length = 4 := by
    have h := slice_size (a := w.start) (b := w.start + 4) bound
    rw [Nat.add_sub_cancel_left] at h
    exact h
  let ⟨u,a,finish,keep⟩ := Window.word (w := w) piece (advance_below below good) size
  exact ⟨u,t,a,Steps.thenDo (offset_range w s fit) (Steps.thenDo fetch
    (Steps.thenDo choose (Steps.thenDo (take_success w v t) finish))),good.trans keep,size⟩

end
end Search
