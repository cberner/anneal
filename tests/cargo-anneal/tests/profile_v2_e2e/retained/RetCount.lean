-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetStates

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

abbrev Arguments.checkedCount (a : Arguments) (s : StateTb)
    (b i cut n len : Nat) (first pair : LocalSlot) :=
  a.k.atPc s retainId b i (a.slots unset (word cut) first (word n) (word len)
    pair dead dead dead dead unset dead dead) a.tags

abbrev pendingPair (x : Nat) := LocalSlot.partialTuple [some (usize x), none]

theorem count [UnitEntry] (a : Arguments) (s : StateTb) (cut n len kept : Nat)
    (diff : evalBinOp .subWithOverflow (usize n) (usize len) = .ok (okVal kept))
    (small : kept < Retained.limit) :
    Steps selected (a.atAssert s cut n len) (a.afterAssert s cut kept) := by
  refine Steps.move (t := a.checkedCount s 5 2 cut n len unset (live (okVal kept))) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (checked (.inl rfl) rfl rfl diff) (validPair small) rfl rfl rfl rfl
  refine Steps.move (t := a.checkedCount s 6 0 cut n len unset (pendingPair kept)) rfl ?_
  refine Steps.move (t := a.checkedCount s 6 1 cut n len (word kept) unset) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid small) rfl rfl rfl rfl
  refine Steps.move (t := a.k.atPc s retainId 6 2 (a.slots unset (word cut) (word kept) (word n) dead
    unset dead dead dead dead unset dead dead) a.tags) rfl ?_
  exact Steps.one rfl

end Removals
