-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchVariable
public import BranchFixed
public import BranchReadOffset

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace End

abbrev varDone (w : BranchOffset.Window) (s : StateTb) (x : Nat) :=
  done w.k s x
    ([live w.k.ac,Anneal.MirWp.Borrowed.word w.k.i,dead,unset] ++ fixed ++
      [dead,dead,dead,dead,dead,dead,unset,dead,dead,unset,unset,dead,dead,dead,unset,unset] ++
      List.replicate 16 dead ++ [unset,unset,dead,unset,dead,dead,live w.backing.object])
    ([w.k.t] ++ List.replicate 53 .none ++ [w.backing.original])

variable {b : Indexed} {s : StateTb} {xs raw : Bytes} {n i x : Nat}

theorem widen (w : BranchOffset.Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) (fit : Fits (wordValue xs)) :
    Steps w.k.prog (w.fromWord s t a xs) (varDone w s (wordValue xs)) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (cast_word rfl size) fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (t := w.k.k.atPc s 6 27 4
    (live (someWord (wordValue xs)) :: (w.readLocals dead dead dead dead).tail)
    (tagged :: (w.readTags t a).tail))
    (assignAt rfl rfl rfl rfl rfl rfl
    (fit.someResult rfl) fit.option rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem at_offset (pos : branchPositions none raw n (i+1) = some x) :
    offset n i + 4 ≤ raw.length ∧ wordValue ((raw.drop (offset n i)).take 4) = x := by
  change readWord raw (offset n i) 4 = some x at pos
  unfold readWord at pos
  cases Nat.lt_or_ge raw.length (offset n i + 4) with
  | inl outside => rw [ite_eq_right (Nat.not_le_of_lt outside)] at pos; cases pos
  | inr inside =>
    rw [ite_eq_left inside] at pos
    exact ⟨inside,Option.some.inj pos⟩

theorem variable_end (h : Receiver s b.ac b.t n) (width : Widths s.mem b.ac none)
    (page : Table s b.ac raw) (clear : Clear b.k) (hi : b.i < n)
    (pos : branchPositions none raw n (b.i+1) = some x) (fit : Fits x) :
    Run b s x := by
  let ⟨bound,value⟩ := at_offset pos
  have stop : Fits (offset n b.i + 4) := Nat.lt_of_le_of_lt bound page.size
  let ⟨v,test,kv⟩ := choose (b := b) h width
  let ⟨r,find,kr⟩ := locate (b := b) (h.keep kv) clear hi
  have before := kv.trans kr
  let ⟨z,window,load,kz,view,limit⟩ := (Load.endpoint (offset n b.i)).window (b := b)
    (h.keep before) (page.keep before.toPreserve) clear
  let w : BranchOffset.Window := ⟨b,offset n b.i,window⟩
  have keep := before.trans kz
  let ⟨u,tag,c,access,seen,size⟩ := BranchOffset.Window.read_offset (w := w) view limit
    (h.keep keep).below bound stop
  have word : wordValue (w.chunk raw) = x := value
  rw [← word] at fit
  have finish := widen w u tag c size fit
  rw [word] at finish
  have steps := Steps.thenDo test (Steps.thenDo find (Steps.thenDo load
    (Steps.thenDo (w.trim z) (Steps.thenDo access finish))))
  exact ⟨u,_,_,steps,keep.trans seen,fun _ => rfl⟩

theorem key_end {width : Option Nat} (h : Receiver s b.ac b.t n)
    (widths : Widths s.mem b.ac width) (page : Table s b.ac raw)
    (clear : Clear b.k) (hi : b.i < n) (pos : branchPositions width raw n (b.i+1) = some x)
    (fit : Fits x) : Run b s x := by
  cases width with
  | some _ => exact fixed_end (b := b) h widths clear hi pos fit
  | none => exact variable_end (b := b) h widths page clear hi pos fit

end End
end Branch
