-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetPage

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

theorem promote (a : Site) (s t : StateTb)
    (ls : List LocalSlot) (tags : List TbTagVal)
    (stored : promoteLocalToMemoryTb [a.env] [live a.closure] [a.captured] s 0 =
      .ok (a.env, a.slot, ls, tags, t)) :
    startMappedSumTb a.tm a.p a.body (a.frame none) a.rest s
      a.callee a.cb a.dst unsigned a.target a.ty a.cursor a.tags =
      a.advance none t 0 0 := by
  unfold startMappedSumTb Site.ty
  rw [a.recognized]
  dsimp only [Retained.mapperTy, Site.cursor, Site.tags]
  unfold live at stored
  rw [stored]
  rfl

/-- Input values and the two independent tags of the outer call. -/
structure Arguments where
  k : Link
  p : PtrVal
  q : PtrVal
  n : UInt64
  accessor : TbTagVal
  indices : TbTagVal

abbrev Arguments.handle (a : Arguments) := Val.ptr a.p
abbrev Arguments.slice (a : Arguments) := Val.slicePtr a.q a.n
abbrev Arguments.inputs (a : Arguments) := [a.handle, a.slice]

abbrev Arguments.tags (a : Arguments) :=
  [TbTagVal.none, a.accessor, a.indices, .none, .none, .none, .none, .none, .none, .none,
   .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none,
   .none, .none]

abbrev Arguments.slots (a : Arguments) (result cut : LocalSlot)
    (remaining measured length pairCheck kept total newCount duplicate bytesCheck copyN copyM : LocalSlot) :=
  [result, live a.handle, live a.slice, cut, dead, dead, dead, dead, dead,
    remaining, measured, dead, length, dead, pairCheck, kept, total, dead, newCount, dead,
    duplicate, bytesCheck, copyN, copyM]

abbrev Arguments.src (a : Arguments) (r : LocalSlot) :=
  a.slots unset r dead dead dead unset dead dead dead dead unset dead dead

abbrev Arguments.atInput (a : Arguments) (s : StateTb) :=
  a.k.atPc s retainId 0 0 (a.src dead) a.tags

abbrev Arguments.atCount (a : Arguments) (s : StateTb) (cut : Nat) :=
  a.k.atPc s retainId 3 1 (a.src (word cut)) a.tags

abbrev Arguments.atAssert (a : Arguments) (s : StateTb) (cut count len : Nat) :=
  a.k.atPc s retainId 5 1 (a.slots unset (word cut) unset (word count) (word len) unset
    dead dead dead dead unset dead dead) a.tags

abbrev Arguments.afterAssert (a : Arguments) (s : StateTb) (cut kept : Nat) :=
  a.k.atPc s retainId 6 3 (a.slots unset (word cut) (word kept) dead dead
    unset dead dead dead dead unset dead dead) a.tags

abbrev Arguments.atBytes (a : Arguments) (s : StateTb) (cut kept payload : Nat) :=
  a.k.atPc s retainId 8 2 (a.slots unset (word cut) (word kept) dead dead
    unset unset (word payload) dead dead unset dead dead) a.tags

abbrev Arguments.atResult (a : Arguments) (s : StateTb) (kept bytes : Nat) :=
  a.k.atPc s retainId 9 13 (a.slots (live (.tuple [usize kept, usize bytes])) dead dead dead dead
    unset dead dead dead dead
    unset dead dead)
    [.seq [.none, .none], a.accessor, a.indices, .none, .none, .none, .none, .none, .none, .none,
      .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none]

theorem initial (a : Arguments) :
    initLocalsLoop retainBody a.inputs 0 retainBody.locals = a.src dead ∧
    tbInitCallLocalTags 2 [a.accessor, a.indices] 0 retainBody.locals = a.tags := ⟨rfl, rfl⟩

end Removals
