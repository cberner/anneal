-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadOffset

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

abbrev Window.varDone (w : Window) (s : StateTb) (x : Nat) :=
  w.k.boundDone s true x
    ([live w.k.ac,Anneal.MirWp.Borrowed.word w.k.i,dead,dead,dead,dead,dead,unset,dead,unset,dead,dead,dead] ++
      slotsBeforeRead ++ List.replicate 4 dead ++ [unset,unset] ++ List.replicate 14 dead ++
      [unset,unset,dead,unset,dead,dead,dead,live w.page])
    ([w.k.t] ++ List.replicate 46 .none ++ [w.original])

variable {w : Window} {s : StateTb} {t : TbTagVal} {xs : Bytes}

theorem Window.widen (w : Window) (s : StateTb) (t a : TbTagVal)
    (size : xs.length = 4) (fit : Fits (wordValue xs)) :
    Steps w.k.prog (w.fromWord s t a xs) (w.varDone s (wordValue xs)) := by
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

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {fmt : Layout} {raw : Bytes} {b : Key} {s : StateTb} {n x : Nat} {ac : Val}

theorem variable_end (self : Receiver s b.ac b.t n) (widths : Widths s.mem b.ac fmt)
    (table : Table s b.ac raw) (bound : b.i < n) (eq : fmt.keyWidth = none)
    (pos : keyPositions fmt raw n (b.i + 1) = some x) (fits : Fits x) :
    BoundRun b s true x := by
  have loc := offset_at eq pos
  have stop : Fits (tableAt b.i + 4) := Nat.lt_of_le_of_lt loc.bound table.size
  have start : Fits (tableAt b.i) := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have index : Fits b.i := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_lt bound)
    self.header.fit) (by decide)
  let ⟨v,test,check⟩ := end_check (b := b) self widths bound
  rw [eq] at test
  let ⟨z,p,len,t,a,load,keep,view,limit⟩ := load_borrow (b := b)
    (table.keep check.toPreserve) (self.keep check).shared
  let w : Window := ⟨b,p,len,t,a⟩
  have before := check.trans keep
  let ⟨u,tag,c,access,seen,size⟩ := Window.read_offset (w := w) view limit
    (self.keep before).below loc.bound stop
  have value : wordValue (w.chunk raw) = x := loc.word
  rw [← value] at fits
  have finish := w.widen u tag c size fits
  rw [value] at finish
  have steps := Steps.thenDo test (Steps.thenDo (find_position b v index start)
    (Steps.thenDo load (Steps.thenDo access finish)))
  exact ⟨u,_,_,steps,before.trans seen,fun _ => rfl⟩

theorem end_calls (table : Table s ac raw) (widths : Widths s.mem ac fmt)
    (n : Nat) : EndCalls s ac fmt raw n := by
  intro u b x pres arg self bound pos limit
  subst ac
  have fits : Fits x := Nat.lt_of_le_of_lt limit table.size
  cases eq : fmt.keyWidth with
  | some _ => exact fixed_end (b := b) self (widths.keep pres) bound eq pos fits
  | none => exact variable_end (b := b) self (widths.keep pres) (table.keep pres) bound eq pos fits

/-- Check both endpoints of fixed and variable-width keys. -/
theorem endpoints (table : Table s ac raw) (widths : Widths s.mem ac fmt)
    (n : Nat) : EndpointCalls s ac fmt raw n :=
  key_start (end_calls table widths n) widths table.size

end Search
