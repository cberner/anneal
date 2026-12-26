-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootCommon

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

namespace Header

abbrev ls (r i o c n : Nat) (out : LocalSlot) :=
  [out,live (page r i o),live (field .i128 c),live (field .i64 n)] ++ List.replicate 3 dead

abbrev ts (out : TbTagVal) :=
  [out,pTag,.none,.none] ++ List.replicate 3 TbTagVal.none

abbrev start (k : Link) (s : StateTb) (r i o c n : Nat) :=
  k.atPc s 0 0 0 (ls r i o c n unset) (ts .none)

abbrev stop (k : Link) (s : StateTb) (r i o c n : Nat) :=
  k.atPc s 0 0 10 (ls r i o c n (live (.tuple (fields r i o c n)))) (ts (.seq [pTag,.none,.none]))

theorem enter {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {r i o c n : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) (hc : Fits .i128 c) (hn : Long n) :
    initStateTbWith (prog 0) tbProgramMeta ⟨fields r i o c n,cm⟩ =
      .ok (start root (framed cm) r i o c n) := by
  change (if !validCallerMemory cm then Except.error FaultKind.unsupported
    else if !checkArgsMatchV2 (fields r i o c n) [ty_0,.int .i128 false,.int .i64 false] then .error .unsupported
    else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
      | .err _ _ => .error .undefined
      | .ok tb => .ok (start root (opened cm tb) r i o c n)) = _
  have ok : checkArgsMatchV2 (fields r i o c n) [ty_0,.int .i128 false,.int .i64 false] = true :=
    header_ok hr hi ho hc hn
  rw [valid,ok,SharedBorrow.beginFrame (SharedBorrow.rooted_preserves cm).2.2]
  rfl

private theorem aggregate {s : StateTb} {l l' : List LocalSlot} {t t' : List TbTagVal}
    {args : List Operand} {r i o c n : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) (hc : Fits .i128 c) (hn : Long n)
    (input : evalArgOperandsTb body_0.locals l t s args =
      .ok ([(ty_0,page r i o),(.int .i128 false,field .i128 c),(.int .i64 false,field .i64 n)],[pTag,.none,.none],l',t',s)) :
    evalRvalueTb {} (some 0) body_0.locals l t s ty_1 (.aggregateStruct ty_1 args) [] =
      .ok (.tuple (fields r i o c n),TbTagVal.seq [pTag,.none,.none],l',t',s) := by
  have values : checkValV2List (fields r i o c n) [ty_0,.int .i128 false,.int .i64 false] = true :=
    header_ok hr hi ho hc hn
  dsimp only [evalRvalueTb]
  rw [input]
  change (if !checkValV2List (fields r i o c n) [ty_0,.int .i128 false,.int .i64 false] then
    Except.error FaultKind.unsupported else
      Except.ok (Val.tuple (fields r i o c n),TbTagVal.seq [pTag,.none,.none],l',t',s)) = _
  rw [values]
  rfl

theorem build (k : Link) (s : StateTb) {r i o c n : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) (hc : Fits .i128 c) (hn : Long n) :
    Steps (prog 0) (start k s r i o c n) (stop k s r i o c n) := by
  refine Steps.move rfl ?_
  refine Steps.move (assignAt (body := body_0) rfl rfl rfl rfl rfl rfl rfl (shape hr hi ho) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt (body := body_0) rfl rfl rfl rfl rfl rfl rfl (field_valid hc) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt (body := body_0) rfl rfl rfl rfl rfl rfl rfl (field_valid hn) rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt (body := body_0) rfl rfl rfl rfl rfl rfl
    (aggregate hr hi ho hc hn rfl) (header_ok hr hi ho hc hn) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem returns {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {r i o c n : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) (hc : Fits .i128 c) (hn : Long n) :
    Exact 0 ⟨fields r i o c n,cm⟩ (.tuple (fields r i o c n)) :=
  finish valid (enter valid hr hi ho hc hn) (build root (framed cm) hr hi ho hc hn) rfl (fun _ => rfl)

end Header

end Branch
