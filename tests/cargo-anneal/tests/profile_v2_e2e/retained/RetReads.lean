-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetTotal

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Frame and references supplied by a single closure invocation. -/
structure Callback where
  k : Link
  env : PtrVal
  item : PtrVal
  et : TbTagVal
  it : TbTagVal

abbrev Callback.slots (c : Callback) (out idx loan first exclusive copy pair saved : LocalSlot) :=
  [out, live (.ptr c.env), live (.ptr c.item), idx, loan, first, exclusive, copy, pair, saved]

abbrev Callback.tags (c : Callback) (x y : TbTagVal) :=
  [TbTagVal.none, c.et, c.it, .none, x, .none, .none, .none, .none, y]

abbrev Callback.pre (c : Callback) (s : StateTb) (i : Nat) (idx loan saved : LocalSlot)
    (tag : TbTagVal) :=
  c.k.atPc s callbackId 0 i (c.slots unset idx loan dead dead dead unset saved) (c.tags .none tag)

abbrev Callback.input (c : Callback) (s : StateTb) :=
  c.pre s 0 dead dead unset .none

abbrev Callback.operand (c : Callback) (s : StateTb) (idx : Nat) (v : Val) (t : TbTagVal) :=
  c.pre s 4 (word idx) unset (live v) t

/-- Operand-level memory obligations, with the state after each memory read
made explicit. No postcondition on computations or on the mapper return. -/
structure Reads (c : Callback) (s u z : StateTb) (idx : Nat) (v : Val) (t : TbTagVal) : Prop where
  index : let ls := c.slots unset unset dead dead dead dead unset unset
    let ts := c.tags .none .none
    evalOperandToSlotTb callbackBody.locals ls ts (c.pre s 1 unset dead unset .none)
      (.copy ⟨2,[.deref]⟩) = .ok (unsigned, some (usize idx), .none, ls, ts, u)
  handle : let ls := c.slots unset (word idx) unset dead dead dead unset unset
    let ts := c.tags .none .none
    evalOperandToSlotTb callbackBody.locals ls ts (c.pre u 3 (word idx) unset unset .none)
      (.copy ⟨1,[.deref,.field 0 accessor]⟩) = .ok (accessor, some v, t, ls, ts, z)

theorem readBoth [UnitEntry] {c : Callback} {s u z : StateTb} {idx : Nat} {v : Val} {t : TbTagVal}
    (reads : Reads c s u z idx v t) (small : idx < Retained.limit)
    (refOk : Ref z accessorStruct v t) :
    Steps selected (c.input s) (c.operand z idx v t) := by
  refine Steps.move (t := c.pre s 1 unset dead unset .none) rfl ?_
  refine Steps.move (t := c.pre u 2 (word idx) dead unset .none) ?_ ?_
  · let ls := c.slots unset unset dead dead dead dead unset unset
    let ts := c.tags .none .none
    have h : evalRvalueTb {} (some 3) callbackBody.locals ls ts (c.pre s 1 unset dead unset .none)
        unsigned (.use (.copy ⟨2,[.deref]⟩)) callbackBody.vtables =
        .ok (usize idx, .none, ls, ts, u) := by
      unfold evalRvalueTb
      dsimp only [ls, ts]
      rw [reads.index]
      rfl
    exact statement (body := callbackBody) rfl rfl rfl rfl (assign (s' := u) rfl rfl h
      (write_local (valid small) rfl rfl rfl) rfl)
  refine Steps.move (t := c.pre u 3 (word idx) unset unset .none) rfl ?_
  let ls := c.slots unset (word idx) unset dead dead dead unset unset
  let ts := c.tags .none .none
  have h : evalRvalueTb {} (some 9) callbackBody.locals ls ts (c.pre u 3 (word idx) unset unset .none)
      accessor (.use (.copy ⟨1,[.deref,.field 0 accessor]⟩)) callbackBody.vtables =
      .ok (v, t, ls, ts, z) := by
    unfold evalRvalueTb
    dsimp only [ls, ts]
    rw [reads.handle]
    dsimp only
    have ok : refsValidInMemTb z.mem accessor v (lookupLocalFacts 9 []) (lookupPointeeSize 9 [])
        callbackBody.vtables = .ok () := refOk.valid
    rw [ok]
    rfl
  exact Steps.one (statement (body := callbackBody) rfl rfl rfl rfl (assign (s' := z) rfl rfl h
    (write_local refOk.check rfl rfl rfl) rfl))

end Removals
