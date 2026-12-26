-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetBuild

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

variable {a : Arguments} {s : StateTb}

theorem prepare [UnitEntry] (h : Ready a s) :
    ∃ u parent child,
      Steps selected (a.atInput s) (a.sum u parent child) ∧
      Stable s (a.sum u parent child) ∧
      Ref (a.sum u parent child) indicesTy a.slice parent ∧
      Ref (a.sum u parent child) accessorStruct a.handle child := by
  let ⟨z, parent, iter, initial, range⟩ := iterator a h
  let ready := h.keep initial
  let ⟨u, child, built, keep, ref⟩ := mapper a ready parent
  have next := ready.keep keep
  have current : Stable u (a.sum u parent child) := overlay _ _
  exact ⟨u, parent, child, iter.thenDo (built.thenDo (map a next parent child)),
    (initial.trans keep).trans current, range.keep (keep.trans current).toPreserve, ref.keep current.toPreserve⟩

theorem start [UnitEntry] (a : Arguments) (s t : StateTb) (parent child : TbTagVal)
    (id : Nat) (ls : List LocalSlot) (tags : List TbTagVal)
    (stored : promoteLocalToMemoryTb [closureTy] [live a.closure] [.seq [child]]
      (a.sum s parent child) 0 = .ok (closureTy, ⟨id,0⟩, ls, tags, t)) :
    evalStepTbWith selected {} 0 (a.sum s parent child) = continuing
      ((a.site parent child id).advance none t 0 0) := by
  have begin := promote (a.site parent child id) (a.sum s parent child) t ls tags stored
  rw [← begin]
  rfl

end Removals
