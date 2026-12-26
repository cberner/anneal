-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsData

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s u : StateTb} {a : Make} {n : Nat} {raw : Bytes} {t y : TbTagVal}

theorem validRefs (page : View s a.page t raw) (n : Nat) :
    refsValidInMemTb s.mem leaf (a.value n) {} none [] [] = .ok () := by
  change (match refValidInMemTb s.mem .shared bytes a.page {} none [] with
    | .error k => Except.error k
    | .ok () => refsValidInMemTbStructFields [] [] s.mem 381141564 1
      [a.key,a.val,usize n] [widthTy,widthTy,uint]) = _
  rw [page.ref.valid]
  unfold key val
  cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl

theorem validResult (page : View s a.page t raw) (n : Nat) :
    entryRefsValidTb {} s.mem 0 [leaf] [a.value n] [] = true ∧
    spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [leaf] [a.value n] []) = true ∧
    tbReturnOwnedTreeOk [] s.mem leaf (a.value n) = true := by
  refine ⟨?_,?_,?_⟩
  · have ok : refsValidInMemTb s.mem leaf (a.value n) (lookupLocalFacts 0 [])
        (lookupPointeeSize 0 []) [] [] = .ok () := validRefs page n
    dsimp only [entryRefsValidTb,tbRefsValidList]
    rw [ok]
    unfold value key val Make.page
    cases a.p with
    | mk id off w => cases id <;> cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl
  all_goals
    unfold value key val Make.page
    cases a.p with
    | mk id off w => cases id <;> cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl

theorem resultShare (a : Make) (n : Nat)
    (loan : tbReborrowVal s none .default_ false slice a.page t {} none [] [] = .ok (u,y)) :
    tbReborrowVal s none .default_ false leaf (a.value n) (a.resultTag t) {} none [] [] =
      .ok (u,a.resultTag y) := by
  have fields : tbReborrowStructFields [] [] none .default_ false 381141564 0
      [a.page,a.key,a.val,usize n] s [slice,widthTy,widthTy,uint] [t,a.kt,a.vt,.none] =
      .ok (u,[y,a.kt,a.vt,.none]) := by
    change (match tbReborrowVal s none .default_ false slice a.page t {} none [] [] with
      | .error k => Except.error k
      | .ok (st, tag) => match tbReborrowStructFields [] [] none .default_ false 381141564 1
          [a.key,a.val,usize n] st [widthTy,widthTy,uint] [a.kt,a.vt,.none] with
        | .error k => Except.error k
        | .ok (z,r) => Except.ok (z,tag :: r)) = _
    rw [loan]
    unfold key val
    cases a.fmt.keyWidth <;> cases a.fmt.valueWidth <;> rfl
  change (match tbReborrowStructFields [] [] none .default_ false 381141564 0
      [a.page,a.key,a.val,usize n] s [slice,widthTy,widthTy,uint] [t,a.kt,a.vt,.none] with
    | .error k => Except.error k
    | .ok (st, tags) => Except.ok (st,TbTagVal.seq tags)) = _
  rw [fields]

end Insert.Make
