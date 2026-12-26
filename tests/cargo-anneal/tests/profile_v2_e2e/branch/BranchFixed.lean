-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchTag

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace End

abbrev liveWidth (b : Indexed) (x : LocalSlot) :=
  [unset,live b.ac,word b.i,unit,unset,x,unset,dead,dead,dead,dead,dead,dead,dead,
   unset,unset,unset] ++ tail

abbrev widthAt (b : Indexed) (s : StateTb) (pc : Nat) (x : LocalSlot) :=
  b.k.atPc s 6 1 pc (liveWidth b x) (tags b)

noncomputable abbrev payload (b : Indexed) : WidthRead true :=
  ⟨false,body_6.locals.drop 2,(liveWidth b unset).drop 2,(tags b).drop 2,b.t⟩

abbrev sizeSlots (b : Indexed) (w : Nat) (x y : LocalSlot) :=
  [unset,live b.ac,word b.i,unit,unset,word w,unset,unset,x,y,dead,dead,dead,dead,
   unset,unset,unset] ++ tail

abbrev sizeTags (b : Indexed) (t : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate 7 .none ++ [t] ++ List.replicate 46 .none

noncomputable abbrev firstSite (b : Indexed) (w : Nat) : Site :=
  ⟨b.entry,b.k,6,body_6.locals,1,6,8,sizeSlots b w,sizeTags b⟩

abbrev fixedResult (b : Indexed) (s : StateTb) (x : Nat) :=
  done b s x ([live b.ac,word b.i,dead,unset] ++ fixed ++ tail)
    (b.t :: List.replicate 54 .none)

variable {s : StateTb} {b : Indexed} {n w x : Nat} {raw : Bytes}

theorem load_fixed (h : Receiver s b.ac b.t n) (width : Widths s.mem b.ac (some w)) :
    ∃ u, Steps b.prog (arm b s (some w)) ((firstSite b w).before u) ∧ Stable s u := by
  let st := widthAt b s 1 unset
  have init : Stable s st := overlay _ _
  let ⟨aid,off,arg,field,fit⟩ := width.keep init.toPreserve
  have shared := h.shared.keep init.toPreserve
  rw [arg] at shared
  let ⟨u,copy,keep⟩ := (payload b).copy (asWidth field) (payloadWidth field) shared
  rw [← arg] at copy
  let ls := liveWidth b unset
  have actual : evalOperandToSlotTb body_6.locals ls (tags b) st (.copy (payload b).place) =
      .ok (uint,some (usize w),.none,ls,tags b,u) := copy
  have rhs : evalRvalueTb {} (some 5) body_6.locals ls (tags b) st uint
      (.use (.copy (payload b).place)) [] = .ok (usize w,.none,ls,tags b,u) := by
    dsimp only [evalRvalueTb]
    rw [actual]
    rfl
  have step : Steps b.prog st (widthAt b u 2 (word w)) :=
    Steps.one (statement (body := body_6) rfl rfl rfl rfl
      (assign (s' := u) rfl rfl rhs (write_local (fit w rfl).valid rfl rfl rfl) rfl))
  refine ⟨u,Steps.move rfl (Steps.thenDo step ?_),init.trans keep⟩
  exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem scale (b : Indexed) (s : StateTb) (base : Nat) (start : Fits base)
    (width : Fits w) (fit : Fits (b.i+1)) (bound : Fits (base + w*(b.i+1))) :
    Steps b.prog ((firstSite b w).after s base) (fixedResult b s (base + w*(b.i+1))) := by
  have left : Fits b.i := Nat.lt_trans (Nat.lt_succ_self _) fit
  have one : Fits 1 := by unfold Fits; decide
  have prod : Fits (w*(b.i+1)) := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 2 4
    ([unset,live b.ac,word b.i,unit,unset,word w,unset,unset,word base,dead,unset,word w,dead,dead,
      unset,unset,unset] ++ tail) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl width.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 2 7
    ([unset,live b.ac,word b.i,unit,unset,word w,unset,unset,word base,dead,unset,word w,unset,word b.i,
      unset,unset,unset] ++ tail) (tags b))
    (assignAt rfl rfl rfl rfl rfl rfl rfl left.valid rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add left one fit)) fit.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move (t := b.k.atPc s 6 3 2
    ([unset,live b.ac,word b.i,unit,unset,word w,unset,unset,word base,dead,unset,word w,word (b.i+1),dead,
      unset,unset,unset] ++ tail) (tags b)) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (sizeOp (.inl rfl) rfl rfl (Fits.mul width fit prod)) prod.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl prod.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 4 3
    ([unset,live b.ac,word b.i,unit,unset,word w,unset,unset,word base,dead,word (w*(b.i+1)),dead,dead,dead,
      unset,unset,unset] ++ tail) (tags b)) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (binary (.inr rfl) rfl rfl (Fits.add start prod bound)) bound.pair rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl bound.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := b.k.atPc s 6 5 3
    ([unset,live b.ac,word b.i,unit,unset,word w,unset,word (base + w*(b.i+1)),dead,dead,dead,dead,dead,dead,
      unset,unset,unset] ++ tail) (tags b)) rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (bound.someResult rfl) bound.option rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem fixed_end (h : Receiver s b.ac b.t n) (width : Widths s.mem b.ac (some w))
    (clear : Clear b.k) (hi : b.i < n)
    (pos : branchPositions (some w) raw n (b.i+1) = some x) (fit : Fits x) :
    Run b s x := by
  have actual : x = branchStart (some w) n + w*(b.i+1) := (Option.some.inj pos).symm
  subst x
  let ⟨_,_,_,_,widthFit⟩ := width
  let ⟨v,choice,kv⟩ := choose (b := b) h width
  let ⟨z,load,kz⟩ := load_fixed (b := b) (h.keep kv) (width.keep kv.toPreserve)
  have keep := kv.trans kz
  have self := h.keep keep
  let ⟨u,call,ku⟩ := (firstSite b w).run self
    (Section.read_start (b := b) (width.keep keep.toPreserve) h.header.fit)
    clear (fun _ => clear) (borrow (ts' := sizeTags b) (self.header.ref self.shared)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
    (fun _ _ => rfl) (fun _ => rfl) rfl rfl rfl (fun _ _ _ => rfl)
  let result := scale b u _ (fit_base h.header.fit (some w)) (widthFit w rfl)
    (fit_count (Nat.le_trans hi h.header.fit)) fit
  exact ⟨u,_,_,Steps.thenDo choice (Steps.thenDo load (Steps.thenDo call result)),
    keep.trans ku,fun _ => rfl⟩

end End
end Branch
