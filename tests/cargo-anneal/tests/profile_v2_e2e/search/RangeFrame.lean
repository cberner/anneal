-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetValueEnd

@[expose] public section

namespace Removals.ValueRange
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold
open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader
open Search (Fits)
open Removals.ValueEnd (flow flowTy flowValid tryWord)

/-!
`LeafAccessor::value_range(i)` calls value_start and value_end in
succession. Both positions use the same nested option projection,
with a different base slot and block number at the second call.
-/

abbrev rangeId := 17
abbrev result (x y : Nat) := Val.adtVal 1 (.tuple [.tuple [usize x,usize y]])
abbrev tag := TbTagVal.some (.seq [.seq [.none,.none]])

abbrev row (value branch opt self index item : LocalSlot) :=
  [value,branch,opt,self,index,unset,dead,unset,dead,item]

abbrev vacant := row dead dead dead dead dead dead
abbrev done (x : Nat) := row (word x) (live (flow x)) dead dead dead dead

abbrev slots (p : ValueArgs) (last : Bool) (x : Nat) (part : List LocalSlot) :=
  [unset,live p.v,word p.i,unset] ++
    (if last then done x else part) ++ (if last then part else vacant)

abbrev flags (p : ValueArgs) (last : Bool) (a := TbTagVal.none) (b := TbTagVal.none) :=
  let tags := [TbTagVal.none,.none,a,b,.none,.none,.none,.none,.none,.none]
  let empty := List.replicate 10 TbTagVal.none
  [TbTagVal.none,p.t,.none,.none] ++
    (if last then empty else tags) ++ (if last then tags else empty)

abbrev input (p : ValueArgs) (s : StateTb) :=
  p.k.atPc s rangeId 0 0 ([unset,live p.v,word p.i,dead] ++ vacant ++ vacant) (flags p false)

abbrev pc (p : ValueArgs) (s : StateTb) (last : Bool) (x block ix : Nat)
    (part : List LocalSlot) (a := TbTagVal.none) (b := TbTagVal.none) :=
  p.k.atPc s rangeId block ix (slots p last x part) (flags p last a b)

abbrev src (last : Bool) := if last then 4 else 0
abbrev start (last : Bool) := if last then 8 else 5
abbrev dst (last : Bool) := if last then 16 else 6
abbrev target (last : Bool) := if last then 7 else 1

abbrev lending (p : ValueArgs) (s : StateTb) (last : Bool) (x : Nat) :=
  pc p s last x (src last) (start last) (row unset unset unset unset dead dead)

abbrev borrowed (p : ValueArgs) (s : StateTb) (last : Bool) (x : Nat) (t : TbTagVal) :=
  pc p s last x (src last) (start last+1) (row unset unset unset (live p.v) dead dead) .none t

abbrev invoke (p : ValueArgs) (s : StateTb) (last : Bool) (x : Nat) (t : TbTagVal) :=
  pc p s last x (src last) (start last+3)
    (row unset unset unset (live p.v) (word p.i) dead) .none t

abbrev response (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) :=
  pc p s last x (target last) 0 (row unset unset (live (optionWord y)) unset unset dead) someTag

abbrev finish (p : ValueArgs) (s : StateTb) (last : Bool) (x y : Nat) :=
  pc p s last x (if last then 9 else 4) 4 (done y)

variable [UnitEntry] (p : ValueArgs) (s : StateTb)

theorem first : Steps selected (input p s) (lending p s false 0) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem second (x : Nat) : Steps selected (finish p s false 0 x) (lending p s true x) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

end Removals.ValueRange
