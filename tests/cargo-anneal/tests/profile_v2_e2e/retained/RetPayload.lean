-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetCount

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

abbrev Arguments.suffix (a : Arguments) (s : StateTb) (b i : Nat)
    (cut kept bytes total duplicate pair n m : LocalSlot) :=
  a.k.atPc s retainId b i (a.slots unset cut kept dead dead unset bytes total dead
    duplicate pair n m) a.tags

private theorem validOutput {n m : Nat} (first : n < Retained.limit) (second : m < Retained.limit) :
    checkValV2 (.tuple [usize n, usize m]) retTy = true := by
  change (checkValV2 (usize n) unsigned && (checkValV2 (usize m) unsigned && true)) = true
  rw [valid first, valid second]
  rfl

theorem payload [UnitEntry] (a : Arguments) (s : StateTb) (cut kept total bytes : Nat)
    (diff : evalBinOp .subWithOverflow (usize total) (usize cut) = .ok (okVal bytes))
    (cutOk : cut < Retained.limit) (countOk : kept < Retained.limit)
    (bytesOk : bytes < Retained.limit) :
    Steps selected (a.atBytes s cut kept total) (a.atResult s kept bytes) := by
  let pc := a.suffix s
  let a8 := pc 8
  let a9 := pc 9
  let c := word cut
  let k := word kept
  let m := word bytes
  let t := word total
  refine Steps.move (t := a8 3 c k unset t unset unset dead dead) rfl ?_
  refine Steps.move (t := a8 4 c k unset t c unset dead dead) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid cutOk) rfl rfl rfl rfl
  refine Steps.move (t := a8 5 c k unset t c (live (okVal bytes)) dead dead) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (checked (.inl rfl) rfl rfl diff) (validPair bytesOk) rfl rfl rfl rfl
  refine Steps.move (t := a9 0 c k unset t c (pendingPair bytes) dead dead) rfl ?_
  refine Steps.move (t := a9 1 c k m t c unset dead dead) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid bytesOk) rfl rfl rfl rfl
  refine Steps.move (t := a9 2 c k m t dead unset dead dead) rfl ?_
  refine Steps.move (t := a9 3 c k m dead dead unset dead dead) rfl ?_
  refine Steps.move (t := a9 4 c k m dead dead unset unset dead) rfl ?_
  refine Steps.move (t := a9 5 c k m dead dead unset k dead) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid countOk) rfl rfl rfl rfl
  refine Steps.move (t := a9 6 c k m dead dead unset k unset) rfl ?_
  refine Steps.move (t := a9 7 c k m dead dead unset k m) ?_ ?_
  · exact assignAt rfl rfl rfl rfl rfl rfl rfl (valid bytesOk) rfl rfl rfl rfl
  let finish := fun (i : Nat) cut remaining out copyN copyM =>
    a.k.atPc s retainId 9 i (a.slots (live (.tuple [usize kept, usize bytes])) cut remaining dead dead
      unset out dead dead dead unset copyN copyM)
      [.seq [.none, .none], a.accessor, a.indices, .none, .none, .none, .none, .none, .none,
        .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none, .none,
        .none, .none, .none]
  refine Steps.move (t := finish 8 c k m unset unset) ?_ ?_
  · refine assignAt (ls₁ := a.slots unset c k dead dead unset m dead dead dead unset unset unset)
      (ts₁ := a.tags) (tag := .seq [.none, .none]) rfl rfl rfl rfl rfl rfl ?_
      (validOutput countOk bytesOk) rfl rfl rfl rfl
    have pass : checkValV2List [usize kept, usize bytes] [unsigned, unsigned] = true :=
      validOutput countOk bytesOk
    change (if !true || !checkValV2List [usize kept, usize bytes] [unsigned, unsigned]
      then Except.error FaultKind.unsupported
      else .ok (Val.tuple [usize kept, usize bytes], TbTagVal.seq [.none, .none],
        a.slots unset c k dead dead unset m dead dead dead unset unset unset,
        a.tags, a9 7 c k m dead dead unset k m)) = _
    rw [pass]
    rfl
  refine Steps.move (t := finish 9 c k m unset dead) rfl ?_
  refine Steps.move (t := finish 10 c k m dead dead) rfl ?_
  refine Steps.move (t := finish 11 c k dead dead dead) rfl ?_
  refine Steps.move (t := finish 12 c dead dead dead dead) rfl ?_
  exact Steps.one rfl

end Removals
