-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsRetag

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {s : StateTb} {a : Make} {n : Nat} {raw : Bytes} {t : TbTagVal}

abbrev before (a : Make) (n : Nat) :=
  a.slots unset (word n) dead dead dead dead dead dead dead (live a.page)
    (live a.key) (live a.val) (word n)

abbrev beforeTags (a : Make) (t : TbTagVal) :=
  a.tags .none .none .none .none t a.kt a.vt

abbrev agg (a : Make) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s leafConstructorId 10 12 (a.before n) (a.beforeTags t)

abbrev after (a : Make) (n : Nat) (o : LocalSlot) :=
  a.slots o (word n) dead dead dead dead dead dead dead unset unset unset unset

abbrev made (a : Make) (s : StateTb) (n : Nat) (t : TbTagVal) :=
  a.k.atPc s leafConstructorId 10 13 (a.after n (live (a.value n)))
    (a.tags (a.resultTag t) .none .none .none .none .none .none)

theorem fields (a : Make) (s : StateTb) (t : TbTagVal)
    (ok : WidthsOk a.fmt) (fit : Fits n) :
    Steps prog (a.readyPage s n t) (a.agg s n t) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl ok.key rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl ok.val rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl fit.valid rfl rfl rfl rfl)

abbrev operands := [Operand.move (localPlace 36),.move (localPlace 37),
  .move (localPlace 38),.move (localPlace 39)]

abbrev values (a : Make) (n : Nat) :=
  [(slice,a.page),(widthTy,a.key),(widthTy,a.val),(uint,usize n)]

theorem build (page : View s a.page t raw) (ok : WidthsOk a.fmt) (fit : Fits n) :
    ∃ u y, Steps prog (a.agg s n t) (a.made u n y) ∧ Stable s u ∧ View u a.page y raw := by
  let q := a.agg s n t
  have base : Stable s q := overlay _ _
  have view := page.keep base.toPreserve
  let ⟨u,y,share,keep,fresh⟩ := view.live.share
  have make : tbValidateAndRetagAggregate q leaf (a.value n) (a.resultTag t)
      (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = .ok (a.resultTag y,u) := by
    have refs := validRefs (a := a) view n
    have next := resultShare a n share
    change (match refsValidInMemTb q.mem leaf (a.value n) {} none [] [] with
      | .error k => Except.error k
      | .ok () => match tbReborrowVal q none .default_ false leaf (a.value n) (a.resultTag t)
          {} none [] [] with
        | .error k => Except.error k
        | .ok (z,r) => Except.ok (r,z)) = _
    rw [refs]
    dsimp only
    rw [next]
  have check := a.valid page.check ok fit
  have readArgs : evalArgOperandsTb leafConstructorBody.locals (a.before n) (a.beforeTags t) q operands =
      .ok (a.values n,[t,a.kt,a.vt,.none],a.after n unset,a.clean,q) := by rfl
  have rhs : evalRvalueTb {} (some 0) leafConstructorBody.locals (a.before n) (a.beforeTags t) q leaf
      (.aggregateStruct leaf operands) [] =
      .ok (a.value n,a.resultTag y,a.after n unset,a.clean,u) := by
    unfold evalRvalueTb
    dsimp only [leaf]
    rw [readArgs]
    dsimp only
    change checkValV2List (argValues (a.values n)) [slice,widthTy,widthTy,uint] = true at check
    change tbValidateAndRetagAggregate q leaf (.tuple (argValues (a.values n)))
      (.seq [t,a.kt,a.vt,.none]) (lookupLocalFacts 0 []) (lookupPointeeSize 0 []) [] [] = _ at make
    unfold leaf at make
    rw [check,make]
    rfl
  refine ⟨u,y,Steps.one ?_,base.trans keep,view.retag keep.mem fresh⟩
  exact statement rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local check rfl rfl rfl) rfl)

theorem cleanUp (a : Make) (s : StateTb) (n : Nat) (t : TbTagVal) :
    Steps prog (a.made s n t) (a.finished s n t) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

end Insert.Make
