-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetIter

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

abbrev Arguments.closure (a : Arguments) := Val.tuple [a.handle]
abbrev Arguments.mapped (a : Arguments) := Val.tuple [a.slice, a.closure]
abbrev accessorTy := MirTy.ref .shared accessorStruct

theorem envCheck (a : Arguments) (ok : checkValV2 a.handle accessorTy = true) :
    checkValV2 a.closure closureTy = true := by
  change (checkValV2 a.handle accessorTy && true) = true
  rw [ok]
  rfl

theorem capture (a : Arguments) {s : StateTb} {tag : TbTagVal}
    (ref : Ref s accessorStruct a.handle tag) :
    ∃ u child,
      tbValidateAndRetagAggregate s closureTy a.closure (.seq [tag]) {} none [] [] =
        .ok (.seq [child], u) ∧ Stable s u ∧ Ref u accessorStruct a.handle child := by
  let ⟨u, child, lend, stable, shared⟩ := ref.live.share
  have check : refsValidInMemTb s.mem closureTy a.closure {} none [] [] = .ok () := by
    change (match refValidInMemTb s.mem .shared accessorStruct a.handle {} none [] with
      | .error k => Except.error k | .ok () => .ok ()) = _
    rw [ref.valid]
  have tags :
      tbReborrowStructFields [] [] none .default_ false 2160669826 0 [a.handle] s
        [accessorTy] [tag] = .ok (u, [child]) := by
    change (match tbReborrowVal s none .default_ false accessorTy a.handle tag {} none [] [] with
      | .error k => Except.error k | .ok (t, v) => .ok (t, [v])) = _
    rw [lend]
  have fresh : tbReborrowVal s none .default_ false closureTy a.closure (.seq [tag]) {} none [] [] =
      .ok (u, .seq [child]) := by
    change (match tbReborrowStructFields [] [] none .default_ false 2160669826 0
        [a.handle] s [accessorTy] [tag] with
      | .error k => Except.error k | .ok (t, vs) => .ok (t, TbTagVal.seq vs)) = _
    rw [tags]
  refine ⟨u, child, ?_, stable, shared, (ref.keep stable.toPreserve).valid, ref.check⟩
  unfold tbValidateAndRetagAggregate
  rw [check, fresh]
  rfl

end Removals
