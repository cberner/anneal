-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanPreserve
public import PlanPrefix
public import PlanSuffix
public import PlanClose

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

open Search.U64 (Safe Progress)

/-- Empty leaves are deleted, regardless of the merge threshold.
Nonempty leaves use the strictly-less-than integer one-third rule. -/
def decision (fmt : Layout) (kept : List Entry) : Nat :=
  if kept.length = 0 then 0
  else if leafBytes fmt kept.length (payloadBytes kept) < Nat.div fmt.pageSize 3 then 1 else 2

abbrev terminal (fmt : Layout) (kept : List Entry) (cm : CallerMemory) :=
  TerminalOut.returned ⟨result kept.length (decision fmt kept),cm⟩

namespace Frame

variable {s : StateTb} {ptr : PtrVal} {tag : TbTagVal} {fmt : Layout}
    {raw : Bytes} {xs : List Entry} {ids : List Nat}

/-- Execute the original three-way Rust planner, including both the
early empty case and the page-size query used for each nonempty page. -/
theorem runDelete (f : Frame)
    (root : f.k = ⟨1,none,none,[]⟩)
    (key : fmt.keyWidth = f.width) (val : fmt.valueWidth = f.width)
    (hp : fmt.pageSize < Retained.limit)
    (top : Top s 1 []) (safe : Safe s)
    (mem : validCallerMemory (frameMemory s) = true) (pos : 0 < s.mem.nextAllocId)
    (resident : Located s.mem ptr) (token : Source f s ptr tag)
    (leaf : Ref s accessorStruct f.leaf f.leafTag)
    (slice : Ref s indicesTy f.indices f.indicesTag)
    (src : Removals.Source s f.leaf fmt raw xs.length)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit)
    (buffer : Buffer s.mem f.q 0 ids) (size : ids.length = f.len.toNat)
    (ordered : Retained.ValidIndices xs.length 0 ids) :
    ∃ kept cut, Retained.Erases 0 xs ids kept cut ∧
      Run (contracts fmt.pageSize) f.prog (terminal fmt kept s.callerMem) (f.initial s) := by
  let ⟨kept,cut,u,edit,progress,slot,first⟩ :=
    f.«prefix» safe top.below leaf slice src decoded fits small buffer size ordered
  refine ⟨kept,cut,edit,?_⟩
  unfold terminal decision
  cases Decidable.em (kept.length = 0) with
  | inl gone =>
    rw [ite_eq_left gone] at first
    rw [ite_eq_left gone,gone,← progress.caller]
    have last := f.rootReturn 0 0 .none (slot := unset) root (progress.top top)
      (progress.safe safe).restored (fun _ => rfl)
    exact (Path.lift first).run (.done (.done last))
  | inr keptSome =>
    rw [ite_eq_right keptSome] at first
    rw [ite_eq_right keptSome]
    have outer : f.k.rest = [] := by rw [root]
    let ⟨v,after,answer⟩ := f.afterCount kept.length (payloadBytes kept)
      outer hp mem pos safe top.below resident token progress slot
    have count : kept.length ≤ xs.length := by rw [edit.count]; exact Nat.le_add_right _ _
    have n : kept.length < Retained.limit :=
      Nat.lt_of_le_of_lt (Nat.le_trans count fits.2.1) (by decide)
    have amount := Nat.lt_of_le_of_lt (edit.fits fits) small
    let ⟨z,later,tail⟩ := f.suffix ptr tag (after.safe safe) (after.below top.below) key val
      n hp amount
    have final := after.trans later
    have last := f.rootReturn kept.length
      (if leafBytes fmt kept.length (payloadBytes kept) < Nat.div fmt.pageSize 3 then 1 else 2)
      tag (slot := live (.ptr ptr)) root (final.top top) (final.safe safe).restored
      (fun _ => rfl)
    rw [← final.caller]
    exact ((Path.lift first).thenDo (answer.thenDo (.lift tail))).run (.done (.done last))

end Frame
end Removals.Plan
