-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchWidth
public import BranchSlice

@[expose] public section

namespace BranchOffset
open Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured


/-- MIR cursor for the range-get, optional extraction and four-byte decode
tail of BranchAccessor::key_end. The shared proof uses these physical slots
and the blocks of the current capture. -/
abbrev keyEndId := 6
noncomputable abbrev keyEndBody := body_6
abbrev offsetBlock := 17
abbrev offsetWord := 34
abbrev offsetTemp := 54

structure Window where
  k : Branch.Indexed
  start : Nat
  backing : Branch.Window

abbrev Window.p (w : Window) := w.backing.ptr
abbrev Window.len (w : Window) := w.backing.len
abbrev Window.loan (w : Window) := w.backing.loan
abbrev Window.page (w : Window) := w.backing.page
abbrev Window.stop (w : Window) := w.start + 4
abbrev Window.piece (w : Window) := portion w.p w.start w.stop

abbrev Window.scan (w : Window) (xs ys : List LocalSlot) (tmp : LocalSlot := dead) :=
  Branch.Load.endInit w.k w.start ++ xs ++ [live w.page,dead] ++ ys ++
    [tmp,live w.backing.object]

abbrev Window.tags (w : Window) (xs : List TbTagVal) (tmp : TbTagVal := .none) :=
  [.none,w.k.t] ++ List.replicate 31 .none ++ xs ++ [w.backing.returned] ++
    List.replicate 11 .none ++ [tmp,w.backing.original]

abbrev Window.loaded (w : Window) (s : StateTb) :=
  let a := Branch.Load.endpoint w.start
  w.k.k.atPc s keyEndId 16 2
    (w.scan (List.replicate 8 unset ++ [live w.page])
      [dead,dead,dead,dead,dead,unset,unset,dead,unset,dead])
    (a.tagWindow w.k w.backing w.loan)

theorem Window.trim (w : Window) (s : StateTb) :
    Steps w.k.prog ((Branch.Load.endpoint w.start).windowAt w.k s w.backing) (w.loaded s) :=
  Steps.one rfl

end BranchOffset
