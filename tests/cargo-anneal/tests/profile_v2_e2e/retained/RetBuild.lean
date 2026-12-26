-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetMapper

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

abbrev mappedTags (parent child : TbTagVal) := TbTagVal.seq [parent, .seq [child]]

noncomputable abbrev Arguments.summing (a : Arguments) (s : StateTb) (parent child : TbTagVal)
    (i : Nat) (it env : LocalSlot) :=
  a.k.atPc s retainId 2 i (a.loopLocals unset (live a.mapped) it dead env dead)
    (a.bufTags 4 (mappedTags parent child))

noncomputable abbrev Arguments.sum (a : Arguments) (s : StateTb) (parent child : TbTagVal) :=
  a.summing s parent child 2 dead dead

private theorem mapCheck (a : Arguments) {s : StateTb} (h : Ready a s) :
    checkValV2 a.mapped mapTy = true := by
  change (checkValV2 a.slice Retained.indexSlice && (checkValV2 a.closure closureTy &&
    true)) = true
  rw [h.ids.check, envCheck a h.leaf.check]
  rfl

theorem map [UnitEntry] (a : Arguments) {s : StateTb} (h : Ready a s) (parent child : TbTagVal) :
    Steps selected (a.built s parent child) (a.sum s parent child) := by
  let q := a.built s parent child
  have call : execCoreCallTb {} 4 {} q .sliceMap
      [(iterTy, a.iterator), (closureTy, a.closure)] [.seq [parent], .seq [child]] mapTy [] =
      (.ok a.mapped q.mem, mappedTags parent child, q) :=
    Retained.map {} 4 {} q [] 6353234453 5813834126 closureTy a.slice a.closure
      parent (.seq [child]) rfl rfl (envCheck a h.leaf.check)
  refine Steps.move (t := a.summing s parent child 0 unset unset) ?_ ?_
  · exact eval_core (s' := q) (s'' := q) (d := 4)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl call
      (write_at (mapCheck a h) rfl rfl rfl rfl)
  refine Steps.move (t := a.summing s parent child 1 unset dead) rfl ?_
  exact Steps.one rfl

abbrev Arguments.waitForSum (a : Arguments) :=
  a.k.frame retainId 2 2 (a.loopLocals unset unset dead dead dead dead) a.tags

abbrev Arguments.site [UnitEntry] (a : Arguments) (parent child : TbTagVal) (id : Nat) : Site where
  tm := {}
  p := selected
  body := retainBody
  caller := a.waitForSum
  rest := a.k.rest
  callee := callbackId
  cb := callbackBody
  dst := localPlace 3
  target := 3
  uw := .unreachable
  slot := ⟨id, 0⟩
  mapper := 5813834126
  env := closureTy
  q := a.q
  len := a.n
  closure := a.closure
  parent := parent
  captured := .seq [child]
  recognized := rfl
  params := rfl
  locals := ⟨_, rfl⟩
  base := rfl

theorem finish [UnitEntry] (a : Arguments) (parent child : TbTagVal) (id cut : Nat)
    (s : StateTb) (small : cut < Retained.limit) :
    ∃ last, (a.site parent child id).finish s cut = .step last ∧
      Steps selected last (a.atCount s cut) := by
  let last := a.k.atPc s retainId 3 0 (a.loopLocals (word cut) unset dead dead dead dead) a.tags
  refine ⟨last, ?_, Steps.one rfl⟩
  have assign : writePlaceTb retainBody.locals a.waitForSum.frame.locals a.tags s
      (localPlace 3) unsigned (usize cut) .none =
      .ok (a.loopLocals (word cut) unset dead dead dead dead, a.tags, s) :=
    write_at (valid small) rfl rfl rfl rfl
  unfold Site.finish finishCallbackTb
  rw [emitted small]
  change (match writePlaceTb retainBody.locals a.waitForSum.frame.locals a.tags s
      (localPlace 3) unsigned (usize cut) .none with
    | .error k => StepResult.fault k
    | .ok (ls, tags, t) => jumpToBlockTb (a.k.frame retainId 2 2 ls tags) a.k.rest t 3) = _
  rw [assign]
  rfl

end Removals
