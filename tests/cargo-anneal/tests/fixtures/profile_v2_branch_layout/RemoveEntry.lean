-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemoveFrame
import CompactStart
import EditStart
import EditReturn

namespace RemoveTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EraseMir EditContext EditState WriterHeap
open PageInput SharedArith

variable {s : StateTb} {x : Heap} {post : TerminalOut → Prop} {d : Data}
  {a : Plan} {page : Bytes}

-- The remove body has 376 locals. Keep the capture's chunks separate
-- when reducing each check to stay within Lean's recursion limit.
private theorem removeLocals :
    body_0.locals.length = 376 ∧
    body_0.locals.all isSupportedTbLocalTy = true ∧
    body_0.locals.any containsIteratorV2 = false ∧
    body_0.locals.any tyHasHeapHandleTb = false ∧
    tyListHasHandleSlicePtrV2 body_0.locals = false ∧
    body_0.locals.any isTxnLocal = false ∧
    tyListDynTraitIdsAdmittedV2 program.vtables body_0.locals = true := by
  simp only [body_0, EditTypes.dynTypes, EditTypes.handlePointers,
    List.append_eq, List.length_append, List.all_append, List.any_append]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem admitted : BodyStaticAdmittedTb program body_0 = true := by
  let ⟨len, supported, noIter, noHeap, noPtrs, noTxn, dyn⟩ := removeLocals
  have it : bodyIteratorUsesValidV2 body_0 = true := ReadTypes.iterators noIter
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  unfold storageAnnotationsInBounds bodyMixesHeapHandleAndRawPtrTb
  unfold programVTablesAdmittedV2 bodyDynTraitIdsAdmittedV2
  rw [CompactStart.types, len, supported, it, noHeap, noPtrs, noTxn, dyn,
    show vtablesHaveHeapHandleTb program.vtables = false from rfl,
    Bool.and_false]
  decide

theorem enter (stored : EditShape.Stored d.kw d.vw d.page d.bs)
    (fit : a.i < 2 ^ 64) {out : Bytes}
    (exec : ∀ s x, Running d .none d.page s x → (x.path 1).tip = 2 →
      run (EditReturn.post (EditInput.caller out d.bs .none)) s x
        52 7 (slots a) tags) :
    Removed a d.bs d.page out := by
  let next := fun s => Runs (entryProgForBody program 0) tbProgramMeta
    (EditReturn.post (EditInput.caller out d.bs .none)) (resume a s)
  let ⟨valid, initial, init, run⟩ :=
    EditStart.remove (fn := 0) (mi := tbProgramMeta) stored fit admitted
      rfl rfl rfl rfl rfl rfl rfl rfl next exec
  let ⟨last, o, reached, step, ok⟩ := Runs.result run
  exact ⟨⟨body_0, rfl, rfl, admitted, valid⟩, initial, last,
    init, reached, ok ▸ step⟩

end RemoveTail
