-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetEntry

@[expose] public section

namespace Removals

local instance : UnitEntry := ⟨retainId⟩

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {cm : CallerMemory} {aid : Nat} {off : UInt64} {p q : PtrVal} {len l : UInt64}
  {fmt : Layout} {raw : Bytes} {xs : List Entry} {ids : List Nat}
  {s u : StateTb} {t w : TbTagVal}

abbrev retainedPair (kept : List Entry) :=
  Val.tuple [usize kept.length,usize (payloadBytes kept)]

def Returns (input : Query) (kept : List Entry) : Prop :=
  WellFormedTbWith retainProgram tbProgramMeta input ∧
    ¬ DivergesTbWith retainProgram tbProgramMeta input ∧
    ∀ out, BehaviorTbWith retainProgram tbProgramMeta input out ↔
      out = .returned ⟨retainedPair kept,input.callerMem⟩

private theorem finish_root {kept : List Entry}
    (start : initStateTbWith retainProgram tbProgramMeta (request cm aid off q l) =
      .ok ((root aid off q l t w).atInput s))
    (steps : Steps selected ((root aid off q l t w).atInput s)
      ((root aid off q l t w).atResult u kept.length (payloadBytes kept)))
    (top : Top s 1 []) (caller : s.callerMem = cm)
    (ok : Restorable (root aid off q l t w) s u) :
    Returns (request cm aid off q l) kept := by
  let a := root aid off q l t w
  let last := a.atResult u kept.length (payloadBytes kept)
  let slots := a.slots (live (retainedPair kept)) dead dead dead dead unset dead dead dead dead
    unset dead dead
  have exit : evalStepTbWithState selected tbProgramMeta 0 last =
      leave last (retainedPair kept) slots := by rfl
  have ready : Restorable a s last := ok.keep (overlay _ _)
  exact terminal start steps (ready.toProgress.top top) (ready.caller.trans caller)
    ready.safe.restored (fun _ => rfl) exit

/-- Exact behavior of the pinned `retained_after_removals` unit.
The byte view identifies a decoded page and the index slice is
strictly increasing and in bounds. On every such valid Tree Borrows
input the program returns the count and combined key/value bytes of the
remaining entries, with the original caller memory. -/
theorem retained_after_removals_exact
    (valid : ValidEntryArgsTb retainBody (request cm aid off q l))
    (image : Search.Caller.Image (entryMemoryWithCaller cm) aid off fmt raw xs.length p len)
    (decoded : decodePage fmt raw = some (.leaf xs))
    (fits : LeafFits fmt raw xs) (small : raw.length < Retained.limit)
    (buffer : Buffer (entryMemoryWithCaller cm) q 0 ids) (size : ids.length = l.toNat)
    (ordered : Retained.ValidIndices xs.length 0 ids) :
    ∃ kept cut, Retained.Erases 0 xs ids kept cut ∧
      Retained.retainedAfterRemovals fmt raw ids = some (kept.length,payloadBytes kept) ∧
      Returns (request cm aid off q l) kept := by
  let ⟨s,t,w,start,safe,top,caller,src,loaded⟩ := begin valid image decoded buffer size
  let ⟨kept,cut,z,edit,steps,result⟩ :=
    retained_steps safe src decoded fits small loaded size ordered
  exact ⟨kept,cut,edit,edit.retained decoded fits small,finish_root start steps top caller result⟩

end Removals
