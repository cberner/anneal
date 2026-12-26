-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakeStruct
public import Anneal.Redb.BranchKeys

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

namespace Build

variable {a : Build} {s z : StateTb} {p : PtrVal} {len : UInt64} {raw xs : Bytes}
  {n : Nat} {v : Val} {t r : TbTagVal}

abbrev after (a : Build) (n : Nat) (o : LocalSlot) :=
  a.slots o (word n) dead dead dead dead dead dead dead dead dead unset unset unset

abbrev made (a : Build) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s 9 12 12 (a.after n (live (a.value n)))
    (a.tags (a.resultTag t) .none .none .none .none .none .none)

abbrev operands := [Operand.move (localPlace 39),.move (localPlace 40),.move (localPlace 41)]
abbrev values (a : Build) (n : Nat) :=
  [(pageRef,a.page),(uint,usize n),(widthTy,a.key)]

theorem aggregate (page : Ref s pageImplTy a.page t)
    (ok : checkValV2 a.key widthTy = true) (fit : Fits n) :
    ∃ u y, Steps a.prog (a.agg s n t) (a.made u n y) ∧ Stable s u ∧
      Shared u pageImplTy a.page y := by
  let q := a.agg s n t
  have base : Stable s q := overlay _ _
  have kept := page.keep base.toPreserve
  let ⟨u,y,share,keep,fresh⟩ := kept.live.share
  have make : tbValidateAndRetagAggregate q ty_4 (a.value n) (a.resultTag t)
      (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = .ok (a.resultTag y,u) := by
    have refs := a.validRefs (s := q) n kept.valid
    have next := a.resultShare n share
    change (match refsValidInMemTb q.mem ty_4 (a.value n) {} none [] [] with
      | .error k => Except.error k
      | .ok () => match tbReborrowVal q none .default_ false ty_4 (a.value n) (a.resultTag t)
          {} none [] [] with
        | .error k => Except.error k
        | .ok (z,r) => Except.ok (r,z)) = _
    rw [refs]
    dsimp only
    rw [next]
  have check := a.valid ok fit
  have readArgs : evalArgOperandsTb body_9.locals (a.before n) (a.beforeTags t) q operands =
      .ok (a.values n,[t,.none,a.tag],a.after n unset,a.clean,q) := rfl
  have rhs : evalRvalueTb {} (some 0) body_9.locals (a.before n) (a.beforeTags t) q ty_4
      (.aggregateStruct ty_4 operands) [] =
      .ok (a.value n,a.resultTag y,a.after n unset,a.clean,u) := by
    unfold evalRvalueTb
    dsimp only [ty_4]
    rw [readArgs]
    dsimp only
    change checkValV2List (argValues (a.values n)) [pageRef,uint,widthTy] = true at check
    change tbValidateAndRetagAggregate q ty_4 (.tuple (argValues (a.values n)))
      (.seq [t,.none,a.tag]) (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = _ at make
    unfold ty_4 at make
    rw [check,make]
    rfl
  refine ⟨u,y,Steps.one ?_,base.trans keep,fresh⟩
  exact statement rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local check rfl rfl rfl) rfl)

abbrev finalSlots (a : Build) (n : Nat) :=
  a.slots (live (a.value n)) dead dead dead dead dead dead dead dead dead dead dead dead dead

abbrev finished (a : Build) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s 9 12 16 (a.finalSlots n)
    (a.tags (a.resultTag t) .none .none .none .none .none .none)

theorem cleanUp (a : Build) (s : StateTb) (n : Nat) (t : TbTagVal) :
    Steps a.prog (a.made s n t) (a.finished s n t) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

/-- The actual constructor runs on an admitted PageImpl, reads the
branch count via memory(), and constructs the accessor with a fresh
valid borrow of the same page. -/
theorem construct (page : PageData s a.id a.off p len raw)
    (shared : Shared s pageImplTy a.page a.loan)
    (clear : Clear a.k) (below : Below s.nextFrameId s.tbState.frames)
    (ok : checkValV2 a.key widthTy = true) (count : readWord raw 2 2 = some n) :
    ∃ u t, Steps a.prog (a.initial s) (a.finished u n t) ∧ Stable s u ∧
      Shared u pageImplTy a.page t := by
  let ⟨w,first,kw,fit⟩ := readCount (a := a) page shared clear below count
  have ref : Ref w pageImplTy a.page a.loan :=
    ⟨shared.keep kw.toPreserve,(page.keep kw.toPreserve).valid,rfl⟩
  have loan : ∃ z t, Steps a.prog (a.lastBorrow w n) (a.readyPage z n t) ∧
      Stable w z ∧ Ref z pageImplTy a.page t := by
    exact borrow (src := 1) (dst := 39)
      (ts' := fun y => a.tags .none .none .none .none .none .none y)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,t,lent,kz,child⟩ := loan
  let ⟨u,y,step,ku,result⟩ := aggregate (a := a) child ok fit
  exact ⟨u,y,first.thenDo (lent.thenDo ((a.fields z t ok fit).thenDo
    (step.thenDo (a.cleanUp u n y)))),kw.trans (kz.trans ku),result⟩

end Build

end Branch
