-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanAccess
public import Anneal.MirWp.TbQueries

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.Borrowed
open Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.MirWp.Queries

namespace Frame

abbrev queryParent (f : Frame) (n b : Nat) (ptr : PtrVal) (tag : TbTagVal) :=
  f.k.frame f.id 5 4 (f.accessSlots n b (live (.ptr ptr))) (f.serviceTags .none tag)

noncomputable abbrev entered (fid : Nat) (ptr : PtrVal) (ts : List TbTagVal) :=
  called 7 fid body_7 (localPlace 17) (some 6) [.ptr ptr] ts

noncomputable abbrev topCall (f : Frame) (s : StateTb) (n b : Nat)
    (ptr : PtrVal) (tag : TbTagVal) (fid : Nat) (ts : List TbTagVal) :=
  {s with frames := entered fid ptr ts :: f.queryParent n b ptr tag :: f.k.rest}

variable {s : StateTb} {ptr : PtrVal} {tag loan : TbTagVal}

theorem deferred (f : Frame) (n b : Nat) :
    ordinary f.prog (f.calling s n b ptr tag loan) = .fault .unsupported := by
  cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl

theorem admitted (f : Frame) : readOnlyQueryTb f.prog body_7 = true := by
  change readOnlyQueryTb program body_7 = true
  decide +kernel

theorem dispatch (f : Frame) (n b : Nat) (outer : f.k.rest = []) :
    let current := f.calling s n b ptr tag loan
    startQueryTb f.prog current = some (body_7,tbContinueStep (enterCalleeTb { bodyMeta := [] }
      f.prog (f.queryParent n b ptr tag) f.k.rest current 7 body_7
      [(tokenRef,.ptr ptr)] [loan] (localPlace 17) (some 6))) := by
  let cur := f.calling s n b ptr tag loan
  let call := f.k.frame f.id 5 4
    (f.serviceSlots n b unset (live (.ptr ptr)) (live (.ptr ptr))) (f.serviceTags loan tag)
  have setup : startQueryTb f.prog cur = some (body_7, evalCallWithTb (readOnlyQueryTb f.prog) { bodyMeta := [] }
    f.prog f.method call f.k.rest cur 7 [.move (localPlace 18)]
    (localPlace 17) (some 6) .unreachable) := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  dsimp only
  rw [setup]
  have ty : Trusted.MirSemantics.getElem? f.method.locals 17 = some unsigned := by
    cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl
  have callee : Trusted.MirSemantics.getElem? f.prog.bodies 7 = some body_7 := rfl
  unfold evalCallWithTb
  rw [ty,callee]
  dsimp only
  rw [f.admitted]
  cases f with
  | mk kind k _ _ _ _ _ _ _ =>
    cases k with
    | mk fid dest target rest =>
      change rest = [] at outer
      subst rest
      cases kind <;> rfl

abbrev results (ptr : PtrVal) (size : Nat) := [word size,live (.ptr ptr)]

noncomputable abbrev doneFrame (fid : Nat) (ptr : PtrVal) (ts : List TbTagVal) (size : Nat) :=
  let callee := entered fid ptr ts
  {callee with frame := {callee.frame with locals := results ptr size}}

noncomputable abbrev resuming (f : Frame) (s : StateTb) (n b : Nat)
    (ptr : PtrVal) (tag : TbTagVal) (fid : Nat) (ts : List TbTagVal) (size : Nat) :=
  {s with frames := doneFrame fid ptr ts size :: f.queryParent n b ptr tag :: f.k.rest}

noncomputable def stepResult (res : StepResult StateTb (TerminalOut × StateTb)) :
    StepResult StateTb TerminalOut :=
  match res with
  | .step t => .step t
  | .fault k => .fault k
  | .done _ => .fault .unsupported

theorem resume (f : Frame) (n b fid size : Nat) (t : TbTagVal) :
    returnQueryTb f.prog body_7 (f.topCall s n b ptr tag fid [t])
        (entered fid ptr [t]) (f.queryParent n b ptr tag) f.k.rest (usize size) =
      stepResult (retDirect (f.resuming s n b ptr tag fid [t] size) fid (results ptr size)
        f.k f.id 6 17 f.method.locals (f.accessSlots n b (live (.ptr ptr)))
        (f.serviceTags .none tag) unsigned (usize size) .none) := by
  cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl

end Frame
end Removals.Plan
