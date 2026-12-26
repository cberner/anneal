-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.List.Range
import RedbTb
import QueryRun

/-!
Exercise both pinned builders including the read-only allocator call.
The keys are consecutive single bytes. Each leaf value uses its key's
byte and every branch child has a distinct page number.
-/

namespace SplitTest

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Captured RedbTb

private noncomputable def slot (branch : Bool) (i : Nat) : List AllocByte :=
  let view := Val.slicePtr ⟨some 5,UInt64.ofNat i,.isize⟩ 1
  if branch then encode ty_5 (.adtVal 0 (.tuple [view]))
  else encode ty_0 (.tuple [view,view])

private noncomputable def child (i : Nat) : List AllocByte :=
  let page := Val.tuple [.scalar ⟨.i32,false,0⟩, .scalar ⟨.i32,false,BitVec.ofNat 128 (i+1)⟩,
    .scalar ⟨.i8,false,0⟩]
  encode ty_7 (.tuple [page,.scalar ⟨.i128,false,2⟩])

noncomputable def input (branch : Bool) (n : Nat) : Query :=
  let vec := Val.vec (ptr 4) (UInt64.ofNat n) (UInt64.ofNat n)
  let alloc := Val.ptr (ptr 2)
  let tracker := Val.ptr (ptr 3)
  let len := usizeScalarVal n
  let unknown := Val.optionVal none
  let count := UInt64.ofNat (n+1)
  let owner := if branch then
      encode ty_8 (.tuple [.vec (ptr 6) count count,vec,len,unknown,alloc,tracker])
    else encode ty_2 (.tuple [vec,unknown,unknown,len,len,alloc,tracker])
  let children := if branch then
      [Allocation.mk 6 4 .mut ((List.range (n+1)).map child).flatten true]
    else []
  let keys := (List.range n).map fun i => AllocByte.init (UInt8.ofNat i) none
  { args := [.ptr (ptr 1)]
    callerMem := ⟨[⟨1,3,.mut,owner,true⟩,
      ⟨2,3,.mut,List.replicate 24 (.init 0 none),true⟩,
      ⟨3,3,.mut,List.replicate 48 .uninit,true⟩,
      ⟨4,3,.mut,((List.range n).map (slot branch)).flatten,true⟩,
      ⟨5,0,.shared,keys,true⟩] ++ children⟩ }

noncomputable def service (size : Nat) : QueryRun.Service :=
  ⟨body_2.identity,⟨705760176,24,3,[]⟩,fun _ => usizeScalarVal size⟩

def answer (split : Bool) : TerminalOut → Bool
  | .returned ⟨.bool b,_⟩ => b == split
  | _ => false

noncomputable def unit (branch : Bool) : Program :=
  { program with entryDefId := if branch then 1 else 0 }

/-- The input is valid and all runs under the indicated page-size
contract terminate normally with exactly the specified decision. -/
def Decision (branch : Bool) (n size : Nat) (split : Bool) : Prop :=
  let q := input branch n
  let a := [(service size).stub]
  let p := unit branch
  ValidEntryArgsTb (if branch then body_1 else body_0) q ∧
    WellFormedWithQueriesTb a p q ∧ ¬ DivergesWithQueriesTb a p q ∧
    ∃ m, ∀ o, ReachesQueryResultTb a p q (.done o) ↔ o = .returned ⟨.bool split,m⟩

theorem result {branch : Bool} {n size : Nat} {split : Bool}
    (valid : ValidEntryArgsTb (if branch then body_1 else body_0) (input branch n))
    (h : QueryRun.check (service size) (unit branch) (input branch n) 400
      (answer split) = true) : Decision branch n size split := by
  let ⟨safe,term,o,eq,unique⟩ := QueryRun.sound h
  refine ⟨valid,safe,term,?_⟩
  cases o with
  | returned out =>
    obtain ⟨v,m⟩ := out
    have value : v = .bool split := by
      cases v <;> try cases eq
      case bool b => cases b <;> cases split <;> first | rfl | cases eq
    subst v
    exact ⟨m,unique⟩
  | aborted _ => cases eq
  | unwound _ => cases eq

end SplitTest
