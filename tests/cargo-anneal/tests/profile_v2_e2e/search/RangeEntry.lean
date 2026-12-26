-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadStart
public import RangeOpen

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

open Search.Caller (Image atInput)
open Anneal.Redb.BinarySearch

noncomputable abbrev prog := entryProgForBody program rangeId

private theorem initial_step (cm : CallerMemory) (aid : Nat) (off : UInt64)
    (p : PtrVal) (len : UInt64) (i : Nat) :
    initStateTbWith prog tbProgramMeta ⟨inputs aid off i,cm⟩ =
      Search.Caller.launch rangeId body_17 cm types (inputs aid off i)
        (Search.Caller.seeded cm .query aid off p len) := rfl

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {fmt : Layout} {raw : Bytes}
  {n i : Nat} {p : PtrVal} {len : UInt64}

abbrev root (aid : Nat) (off : UInt64) (i : Nat) (t : TbTagVal) : ValueArgs :=
  ⟨Search.Caller.root,argument aid off,t,i⟩

theorem enter (img : Image (entryMemoryWithCaller cm) aid off fmt raw n p len)
    (pos : 0 < raw.length) (index : i < n) (valid : validCallerMemory cm = true) :
    ∃ s t, initStateTbWith prog tbProgramMeta ⟨inputs aid off i,cm⟩ =
      .ok (input (root aid off i t) s) ∧ Ready s cm aid off fmt raw n t := by
  let ⟨s,t,retag,ready⟩ := prepare img pos i
  refine ⟨s,t,?_,ready⟩
  have header := ready.page.header
  rw [ready.mem] at header
  have args := indexArgs header
    (Nat.lt_trans index (Nat.lt_of_le_of_lt img.countFit (by decide)))
  rw [initial_step cm aid off p len i,
      Search.Caller.launch_ok valid args.matching args.refs args.owned args.disjoint retag]
  rfl

end Removals.ValueRange
