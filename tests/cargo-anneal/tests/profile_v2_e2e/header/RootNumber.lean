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

namespace Number

abbrev ls (r i o : Nat) (out : LocalSlot) :=
  [out,live (field .i32 r),live (field .i32 i),live (field .i8 o)] ++ List.replicate 21 dead

abbrev ts (out : TbTagVal) :=
  [out,.none,.none,.none] ++ List.replicate 21 TbTagVal.none

abbrev start (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 1 0 0 (ls r i o unset) (ts .none)

abbrev stop (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 1 15 12 (ls r i o (live (.tuple (parts r i o)))) (ts (.seq [.none,.none,.none]))

theorem enter {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) :
    initStateTbWith (prog 1) tbProgramMeta ⟨parts r i o,cm⟩ =
      .ok (start root (framed cm) r i o) := by
  change (if !validCallerMemory cm then Except.error FaultKind.unsupported
    else if !checkArgsMatchV2 (parts r i o) [.int .i32 false,.int .i32 false,.int .i8 false] then .error .unsupported
    else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
      | .err _ _ => .error .undefined
      | .ok tb => .ok (start root (opened cm tb) r i o)) = _
  have ok : checkArgsMatchV2 (parts r i o) [.int .i32 false,.int .i32 false,.int .i8 false] = true :=
    shape hr hi ho
  rw [valid,ok,SharedBorrow.beginFrame (SharedBorrow.rooted_preserves cm).2.2]
  rfl

private theorem aggregate {s : StateTb} {l l' : List LocalSlot} {t t' : List TbTagVal}
    {args : List Operand} {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o)
    (input : evalArgOperandsTb body_1.locals l t s args =
      .ok ([(.int .i32 false,field .i32 r),(.int .i32 false,field .i32 i),(.int .i8 false,field .i8 o)],[.none,.none,.none],l',t',s)) :
    evalRvalueTb {} (some 0) body_1.locals l t s ty_0 (.aggregateStruct ty_0 args) [] =
      .ok (.tuple (parts r i o),TbTagVal.seq [.none,.none,.none],l',t',s) := by
  have values : checkValV2List (parts r i o) [.int .i32 false,.int .i32 false,.int .i8 false] = true :=
    shape hr hi ho
  dsimp only [evalRvalueTb]
  rw [input]
  change (if !checkValV2List (parts r i o) [.int .i32 false,.int .i32 false,.int .i8 false] then
    Except.error FaultKind.unsupported else
      Except.ok (Val.tuple (parts r i o),TbTagVal.seq [.none,.none,.none],l',t',s)) = _
  rw [values]
  rfl

-- All three debug tests take their disabled edge in this capture.
-- Keep the slots explicit at each branch and join.
abbrev mid (r i o count : Nat) (a b : LocalSlot) :=
  [unset,live (field .i32 r),live (field .i32 i),live (field .i8 o)] ++
    List.replicate count dead ++ [a,b] ++ List.replicate (19 - count) dead

abbrev guard0 (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 1 0 0 (ls r i o unset) (ts .none)

theorem skip0 (k : Link) (s : StateTb) (r i o : Nat) :
    Steps (prog 1) (guard0 k s r i o)
      (k.atPc s 1 5 2 (ls r i o unset) (ts .none)) := by
  refine Steps.move (t := k.atPc s 1 0 1 (mid r i o 0 (live .unit) dead) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 0 2 (mid r i o 0 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 0 3 (mid r i o 0 (live .unit) (live (.bool false))) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 4 0 (mid r i o 0 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 4 1 (mid r i o 0 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 5 0 (mid r i o 0 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 5 1 (mid r i o 0 (live .unit) dead) (ts .none)) rfl ?_
  exact Steps.one rfl

abbrev guard1 (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 1 5 2 (ls r i o unset) (ts .none)

theorem skip1 (k : Link) (s : StateTb) (r i o : Nat) :
    Steps (prog 1) (guard1 k s r i o)
      (k.atPc s 1 10 2 (ls r i o unset) (ts .none)) := by
  refine Steps.move (t := k.atPc s 1 5 3 (mid r i o 6 (live .unit) dead) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 5 4 (mid r i o 6 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 5 5 (mid r i o 6 (live .unit) (live (.bool false))) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 9 0 (mid r i o 6 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 9 1 (mid r i o 6 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 10 0 (mid r i o 6 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 10 1 (mid r i o 6 (live .unit) dead) (ts .none)) rfl ?_
  exact Steps.one rfl

abbrev guard2 (k : Link) (s : StateTb) (r i o : Nat) :=
  k.atPc s 1 10 2 (ls r i o unset) (ts .none)

theorem skip2 (k : Link) (s : StateTb) (r i o : Nat) :
    Steps (prog 1) (guard2 k s r i o)
      (k.atPc s 1 15 2 (ls r i o unset) (ts .none)) := by
  refine Steps.move (t := k.atPc s 1 10 3 (mid r i o 12 (live .unit) dead) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 10 4 (mid r i o 12 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 10 5 (mid r i o 12 (live .unit) (live (.bool false))) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 14 0 (mid r i o 12 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 14 1 (mid r i o 12 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 15 0 (mid r i o 12 (live .unit) unset) (ts .none)) rfl ?_
  refine Steps.move (t := k.atPc s 1 15 1 (mid r i o 12 (live .unit) dead) (ts .none)) rfl ?_
  exact Steps.one rfl

theorem build (k : Link) (s : StateTb) {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) :
    Steps (prog 1) (start k s r i o) (stop k s r i o) := by
  refine (skip0 k s r i o).thenDo ?_
  refine (skip1 k s r i o).thenDo ?_
  refine (skip2 k s r i o).thenDo ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt (body := body_1) rfl rfl rfl rfl rfl rfl rfl (field_valid hr) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt (body := body_1) rfl rfl rfl rfl rfl rfl rfl (field_valid hi) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move (assignAt (body := body_1) rfl rfl rfl rfl rfl rfl rfl (field_valid ho) rfl rfl rfl rfl) ?_
  refine Steps.move (assignAt (body := body_1) rfl rfl rfl rfl rfl rfl
    (aggregate hr hi ho rfl) (shape hr hi ho) rfl rfl rfl rfl) ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem returns {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {r i o : Nat} (hr : Short r) (hi : Short i) (ho : Octet o) :
    Exact 1 ⟨parts r i o,cm⟩ (.tuple (parts r i o)) :=
  finish valid (enter valid hr hi ho) (build root (framed cm) hr hi ho) rfl (fun _ => rfl)

end Number

end Branch
