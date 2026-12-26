-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadBase

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

/-- Return path for a constructed LeafAccessor containing one shared slice. -/
noncomputable def retLeaf (s : StateTb) (fid : Nat) (slots : List LocalSlot)
    (k : Link) (id target dst : Nat) (tys : List MirTy) (ls : List LocalSlot) (ts : List TbTagVal)
    (x : Val) (tag : TbTagVal) : StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s fid slots with
  | .error e => .fault e
  | .ok u =>
    if !entryRefsValidTb {} u.mem 0 [leaf] [x] [] ||
        !spansPairwiseDisjoint (tbEntryValueSpans {} u.mem 0 [leaf] [x] []) ||
        !tbReturnOwnedTreeOk [] u.mem leaf x then .fault .undefined
    else match tbReborrowVal u none .default_ false leaf x tag {} none [] [] with
      | .error e => .fault e
      | .ok (u',t') => match writePlaceTb tys ls ts u' (localPlace dst) leaf x t' with
        | .error e => .fault e
        | .ok (ls', ts', after) => .step (k.atPc after id target 0 ls' ts')

/-- Reborrow one argument while retaining the tags on copied scalar
and optional scalar fields. -/
theorem takeParam {s u : StateTb} {id : Nat} {tys : List MirTy}
    {vs : List Val} {ts : List TbTagVal} {v : StateTb} {ty : MirTy} {x : Val} {t t' : TbTagVal}
    {i : Nat} {ts' : List TbTagVal}
    (head : tbReborrowVal s (some id) .fnEntry true ty x t {} none [] [] = .ok (u,t'))
    (rest : tbRetagParamsLoop {} u (some id) (i + 1) tys vs ts [] = .ok (v,ts')) :
    tbRetagParamsLoop {} s (some id) i (ty :: tys) (x :: vs) (t :: ts) [] =
      .ok (v, t' :: ts') := by
  rw [tbRetagParamsLoop]
  change (match tbReborrowVal s (some id) .fnEntry true ty x t {} none [] [] with
    | .error k => Except.error k
    | .ok (st, tag) =>
      match tbRetagParamsLoop {} st (some id) (i + 1) tys vs ts [] with
      | .error k => .error k
      | .ok (st', tags) => .ok (st', tag :: tags)) = _
  rw [head]
  dsimp only
  rw [rest]

end Insert
