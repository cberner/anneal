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

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {s u z : StateTb} {v : Val} {t : TbTagVal} {xs : Bytes}

noncomputable def retView (s : StateTb) (fid : Nat) (slots : List LocalSlot)
    (k : Link) (id target dst : Nat) (tys : List MirTy) (ls : List LocalSlot) (ts : List TbTagVal)
    (x : Val) (tag : TbTagVal) : StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s fid slots with
  | .error e => .fault e
  | .ok u =>
    if !entryRefsValidTb {} u.mem 0 [slice] [x] [] ||
        !spansPairwiseDisjoint (tbEntryValueSpans {} u.mem 0 [slice] [x] []) ||
        !tbReturnOwnedTreeOk [] u.mem slice x then .fault .undefined
    else match tbReborrowVal u none .default_ false slice x tag {} none [] [] with
      | .error e => .fault e
      | .ok (u',t') => match writePlaceTb tys ls ts u' (localPlace dst) slice x t' with
        | .error e => .fault e
        | .ok (ls', ts', after) => .step (k.atPc after id target 0 ls' ts')

theorem View.returnValid (h : View s v t xs) :
    entryRefsValidTb {} s.mem 0 [slice] [v] [] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [slice] [v] []) = true ∧
    tbReturnOwnedTreeOk [] s.mem slice v = true := by
  let ⟨p, n, hx, first⟩ := h.data
  subst v
  refine ⟨?_, ?_, ?_⟩
  · have ok : refsValidInMemTb s.mem slice (.slicePtr p n) (lookupLocalFacts 0 [])
        (lookupPointeeSize 0 []) [] [] = .ok () := first.valid
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [ok]
    rfl
  all_goals cases p with
    | mk aid _ _ => cases aid <;> rfl

end Search
