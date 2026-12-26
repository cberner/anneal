-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanSite
public import PlanClose

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

namespace Site

abbrev siteMeta : TbTypeMeta := { localFacts := [] }

noncomputable def start (a : Site) (cm : CallerMemory) : Except FaultKind StateTb :=
  let m := entryMemoryWithCaller cm
  if !validCallerMemory cm then .error .unsupported
  else if !checkArgsMatchV2 a.values a.types then .error .unsupported
  else if !entryRefsValidTb siteMeta m 1 a.types a.values [] ||
      !ownedTreeOkWithVTablesV2 [] m a.types a.values then .error .undefined
  else if !spansPairwiseDisjoint (tbEntryValueSpans siteMeta m 1 a.types a.values []) then
    .error .undefined
  else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
    | .err _ _ => .error .undefined
    | .ok tb =>
      let st := { a.opened cm with tbState := tb }
      match tbRetagParamsLoop siteMeta st (some 1) 1 a.types a.values (a.stamped cm) [] with
      | .error f => .error f
      | .ok (s,ts) => .ok (Search.Caller.atInput a.id a.method a.values s ts)

theorem entry (a : Site) (cm : CallerMemory) :
    initStateTbWith a.prog tbProgramMeta (a.request cm) = a.start cm := by
  cases a with | mk kind _ _ _ _ _ _ => cases kind <;> rfl

/-- Entry validity includes all owned, borrowed, and pointer-shape
checks made by the ordinary interpreter before the first statement. -/
structure Checked (a : Site) (cm : CallerMemory) : Prop where
  caller : validCallerMemory cm = true
  matched : checkArgsMatchV2 a.values a.types = true
  refs : entryRefsValidTb siteMeta (entryMemoryWithCaller cm) 1 a.types a.values [] = true
  owned : ownedTreeOkWithVTablesV2 [] (entryMemoryWithCaller cm) a.types a.values = true
  spans : spansPairwiseDisjoint
    (tbEntryValueSpans siteMeta (entryMemoryWithCaller cm) 1 a.types a.values []) = true

variable {a : Site} {cm : CallerMemory} {s : StateTb} {x y z : TbTagVal}

theorem checked (valid : ValidEntryArgsTb a.method (a.request cm)) : Checked a cm := by
  cases a with
  | mk kind _ _ _ _ _ _ =>
    cases kind <;> exact ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.2,valid.2.2.2.1 rfl⟩

theorem Checked.indices (h : Checked a cm) :
    checkValV2 (.slicePtr a.q a.l) Retained.indexSlice = true :=
  bool_and_left (bool_and_right (bool_and_right h.matched))

theorem Checked.tail (h : Checked a cm) :
    tbRefsValidList siteMeta (entryMemoryWithCaller cm) 2 Search.Caller.Kind.indices.types
      (Search.Caller.args a.aid a.off a.q a.l) [] = true :=
  bool_and_right (bool_and_left h.refs)

theorem Checked.init (h : Checked a cm)
    (retag : tbRetagParamsLoop siteMeta (a.opened cm) (some 1) 1 a.types a.values
      (a.stamped cm) [] = .ok (s,[x,y,z])) :
    initStateTbWith a.prog tbProgramMeta (a.request cm) =
      .ok ((a.frame x y z).initial s) := by
  have begin := SharedBorrow.beginFrame (st := (SharedBorrow.rooted cm).tbState)
    (SharedBorrow.rooted_preserves cm).2.2
  rw [entry]
  unfold start
  dsimp only
  rw [h.caller,h.matched,h.refs,h.owned,h.spans,begin]
  change (match tbRetagParamsLoop siteMeta (a.opened cm) (some 1) 1 a.types a.values
      (a.stamped cm) [] with
    | .error f => Except.error f
    | .ok (u,ts) => .ok (Search.Caller.atInput a.id a.method a.values u ts)) = _
  rw [retag]
  cases a with | mk kind _ _ _ _ _ _ => cases kind <;> rfl

end Site
end Removals.Plan
