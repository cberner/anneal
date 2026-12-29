-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditFeed

namespace MergeEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open SplitEdit (target after branchBytes leafBytes key value number)
open WriterPage (raw token)
open EmptyEdit (ptr)
open Hit (c)
open Direct.Example (backend)

noncomputable def engine := SlotScan.run 11
def original := Val.adtVal 1 (.tuple [.tuple [number 4, raw .i128 999, raw .i64 4]])
def snapshot := List.replicate 16 (AllocByte.init 7 none)

def live (n : Nat) (bs : Bytes) : Allocation :=
  ⟨13 + n, 3, .mut, bs.map (fun b => .init (UInt8.ofNat b.toNat) none), true⟩

-- Open a fresh call on the three pages left by the split. The
-- service's private byte at 13 tracks releases and the new grant.
noncomputable def input : Query :=
  let q := EmptyEdit.call WriteSeq.body_11 true original 2
  ⟨q.args, ⟨q.callerMem.allocations ++
    [⟨13, 0, .mut, [.init 0 none], true⟩, live 2 (leafBytes 0 8),
     live 3 (leafBytes 2 10), live 4 branchBytes, live 5 blank]⟩⟩

noncomputable def resolve : Memory.Pages :=
  ⟨fun cm h =>
    if token 32 4 h then
      (Memory.buffer cm (ptr 17) 64).map fun bs => (tree.root, bs)
    else none,
    fun _ _ => none, fun cm h =>
      if token 16 7 h then Memory.buffer cm (ptr 16) 64 else none⟩

def result := SplitEdit.original.map (BitVec.ofNat 8)
def cut := SplitEdit.publish after right.root none
def merged := SplitEdit.publish cut grant.p (some result)
def freed := SplitEdit.publish merged left.root none
def final := SplitEdit.publish freed tree.root none
def history : Payment.History Direct.Example.Cache :=
  ⟨fun i => match i with
    | 0 => after
    | 1 => cut
    | 2 => merged
    | 3 => freed
    | _ => final,
    [(right.root, none), (grant.p, some result), (left.root, none), (tree.root, none)]⟩

theorem valid : history.Valid backend := by
  rintro (_ | _ | _ | _ | _) p out h <;> cases h <;> exact ⟨rfl, rfl⟩

noncomputable def plan := Plan.removed true c key 3 job path last 0 value
theorem selected : Plan.delete true c key 4 job path last = some plan := by rfl
theorem issued : history.accepts backend c plan.q = true := by rfl

end MergeEdit
