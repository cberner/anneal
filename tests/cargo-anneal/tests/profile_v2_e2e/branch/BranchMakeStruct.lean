-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakeCount

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Build

variable {a : Build} {s z : StateTb} {p : PtrVal} {len : UInt64} {raw xs : Bytes}
  {n : Nat} {v : Val} {t r : TbTagVal}

/-- A by-value result remains a live shared reference to the same
PageImpl, with the original width and decoded key count. -/
theorem validRefs (a : Build) (n : Nat)
    (page : refValidInMemTb s.mem .shared ty_2 a.page {} none [] = .ok ()) :
    refsValidInMemTb s.mem ty_4 (a.value n) {} none [] [] = .ok () := by
  change (match refValidInMemTb s.mem .shared ty_2 a.page {} none [] with
    | .error k => Except.error k
    | .ok () => refsValidInMemTbStructFields [] [] s.mem 1527537814 1
      [usize n,a.key] [uint,widthTy]) = _
  rw [page]
  unfold key
  cases a.width <;> rfl

theorem resultShare (a : Build) (n : Nat)
    (loan : tbReborrowVal s none .default_ false pageRef a.page t {} none [] [] = .ok (z,r)) :
    tbReborrowVal s none .default_ false ty_4 (a.value n) (a.resultTag t) {} none [] [] =
      .ok (z,a.resultTag r) := by
  have fields : tbReborrowStructFields [] [] none .default_ false 1527537814 0
      [a.page,usize n,a.key] s [pageRef,uint,widthTy] [t,.none,a.tag] =
      .ok (z,[r,.none,a.tag]) := by
    change (match tbReborrowVal s none .default_ false pageRef a.page t {} none [] [] with
      | .error k => Except.error k
      | .ok (st, tag) => match tbReborrowStructFields [] [] none .default_ false 1527537814 1
          [usize n,a.key] st [uint,widthTy] [.none,a.tag] with
        | .error k => Except.error k
        | .ok (u,b) => Except.ok (u,tag :: b)) = _
    rw [loan]
    unfold key
    cases a.width <;> rfl
  change (match tbReborrowStructFields [] [] none .default_ false 1527537814 0
      [a.page,usize n,a.key] s [pageRef,uint,widthTy] [t,.none,a.tag] with
    | .error k => Except.error k
    | .ok (st, tags) => Except.ok (st,TbTagVal.seq tags)) = _
  rw [fields]

theorem valid (a : Build) (ok : checkValV2 a.key widthTy = true) (fit : Fits n) :
    checkValV2 (a.value n) ty_4 = true := by
  change (true && (checkValV2 (usize n) uint && (checkValV2 a.key widthTy && true))) = true
  rw [fit.valid,ok]
  rfl

abbrev readyPage (a : Build) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s 9 12 7
    (a.slots unset (word n) dead dead dead dead dead dead dead dead dead (live a.page) dead dead)
    (a.tags .none .none .none .none .none .none t)

abbrev before (a : Build) (n : Nat) :=
  a.slots unset (word n) dead dead dead dead dead dead dead dead dead (live a.page)
    (word n) (live a.key)

abbrev beforeTags (a : Build) (t : TbTagVal) :=
  [TbTagVal.none,a.loan,a.tag] ++ List.replicate 36 .none ++ [t,.none,a.tag,.none,.none,.none]

abbrev agg (a : Build) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s 9 12 11 (a.before n) (a.beforeTags t)

theorem fields (a : Build) (s : StateTb) (t : TbTagVal) (ok : checkValV2 a.key widthTy = true)
    (fit : Fits n) : Steps a.prog (a.readyPage s n t) (a.agg s n t) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl ok rfl rfl rfl rfl)

end Build

end Branch
