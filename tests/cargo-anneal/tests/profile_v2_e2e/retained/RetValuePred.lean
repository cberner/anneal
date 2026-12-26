-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueWidth

@[expose] public section

namespace Removals.ValueEnd

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Width Fits widthTy widthPlace optWidth unit sizeOp payloadWidth asWidth)

/-- Both uses of `?` in the fixed-width path succeed. The first carries
the last index and the second carries the end of the key section. -/
noncomputable abbrev flowTy := (get valueEndBody.locals 13).getD .unsupported
abbrev flow (n : Nat) := Val.adtVal 0 (.tuple [usize n])

theorem flowValid {n : Nat} (fit : Fits n) : checkValV2 (flow n) flowTy = true := by
  change (checkValV2 (usize n) unsigned && true) = true
  rw [fit.valid]
  rfl

theorem tryWord (s : StateTb) (d : Nat) (tag : TbTagVal) (n : Nat) :
    execCoreCallTb {} d {} s (.tryBranchOption unsigned)
      [(.option unsigned,optionWord n)] [tag] flowTy [] = (.ok (flow n) s.mem,.none,s) := by
  rfl

theorem checkedPred (s : StateTb) {j : Nat} (fit : Fits (j+1)) :
    execCoreCallTb {} 18 {} s (.numCheckedSub .isize false)
      [(unsigned,usize (j+1)),(unsigned,usize 1)] [.none,.none] (.option unsigned) [] =
      (.ok (optionWord j) s.mem,.none,s) := by
  let m := decodeScalar (Retained.scalar (j+1)) - decodeScalar (Retained.scalar 1)
  have ok := difference (b := 1) (result := j) fit rfl
  change (match truncateScalar .isize false m with
    | .error k => Except.error k
    | .ok (v,t) => if (intHostOverflow false m || t) && false then .error .undefined
        else .ok (Val.tuple [.scalar v,.bool (intHostOverflow false m || t)])) = .ok (okVal j) at ok
  have val : truncateScalarWithHostOverflow .isize false m = .ok (Retained.scalar j,false) := by
    unfold truncateScalarWithHostOverflow
    cases h : truncateScalar .isize false m with
    | error k => rw [h] at ok; cases ok
    | ok pair =>
      cases pair with
      | mk v t =>
        rw [h] at ok
        dsimp only at ok ⊢
        cases flag : intHostOverflow false m || t <;> rw [flag] at ok <;> cases ok
        rfl
  have pure : execCheckedArith .sub .isize false
      (Retained.scalar (j+1)) (Retained.scalar 1) s.mem = .ok (optionWord j,s.mem) := by
    dsimp only [execCheckedArith]
    unfold m at val
    rw [val]
    rfl
  change (match CoreCallOutcome.ofExcept (execCheckedArith .sub .isize false
      (Retained.scalar (j+1)) (Retained.scalar 1) s.mem) with
    | .fault k => (CoreCallOutcome.fault k,TbTagVal.none,s)
    | .panicked => (.panicked,.none,s)
    | .ok v mem => (.ok v mem,.none,{s with mem := mem})) = _
  rw [pure]
  rfl

end Removals.ValueEnd
