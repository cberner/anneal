-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertCheck
import SliceInsertCheck
import LastCheck
import ReplaceClient
import HitCheck
import HitDropCheck
import EmptyCase

namespace ReadAfterEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open WriterPage

-- Resolve only the original transaction and allocator. Give the
-- escaping page clone a distinct token. Service 14 may release only
-- the cached owner, so dropping the clone in its place would fail.
def clone := List.replicate 32 (AllocByte.init 5 none)

noncomputable def pages : Memory.Pages :=
  ⟨fun cm h => if token 32 5 h then
    (Memory.buffer cm (EmptyEdit.ptr 14) 64).map fun bs => (page, bs)
  else none, fun _ _ => none, fun _ _ => none⟩

noncomputable def fromRef (m : MemoryState) (xs : List (MirTy × Val)) :=
  match xs with
  | (.ref .shared t, v) :: _ => Memory.load ⟨m.allocations⟩ t v
  | _ => none

def taggedAs : Val → UInt8 → Bool
  | .bytes bs, k => token 8 k bs
  | _, _ => false

-- StorageError::DatabaseClosed in the pinned no_std build.
def closed := Val.adtVal 1 (.tuple [.adtVal 5 (.tuple [])])

noncomputable def answer (fault : Bool) (m : MemoryState)
    (id : Nat) (xs : List (MirTy × Val)) : Option Val :=
  match id, argValues xs with
  | 225, [.ptr ⟨some 9, 112, .isize⟩] => do
    let v ← fromRef m xs
    if taggedAs v 6 then some v else none
  | 21, [v] => do
    let .bytes bytes ← fromRef m xs | none
    if fromTable v && token 24 8 bytes then
      some (.bytes (List.replicate 8 (.init 4 none))) else none
  | 12, [_, p, .enumVal _ 0] => do
    let r ← fromRef m xs
    if !(taggedAs r 4 && readPage p) then none
    else if fault then some closed
    else do
      let _ ← Memory.buffer ⟨m.allocations⟩ (EmptyEdit.ptr 14) 64
      some (.adtVal 0 (.tuple [.bytes (List.replicate 32 (.init 1 none))]))
  | 40, _ => Hit.supplyPage m id xs
  | 90, [_] => do
    let h ← fromRef m xs
    if Hit.handle h then some (.bytes clone) else none
  | 14, [v] => if Hit.handle v then some .unit else none
  | 13, [v] => if taggedAs v 4 then some .unit else none
  | 226, [v] => if taggedAs v 6 then some .unit else none
  | _, _ => none

-- Even when the two handles resolve to the same allocation, only
-- the clone may escape and only the cached handle may be dropped.
example (cm : CallerMemory) :
    pages.pinned cm (List.replicate 32 (.init 1 none)) = none := by
  rfl

example (m : MemoryState) (ty : MirTy) :
    answer false m 14 [(ty, .bytes clone)] = none := by
  rfl

def cleared := [225, 21, 13, 226]
def live := [225, 21, 12, 14, 13, 226]
def refused := [225, 21, 12, 13, 226]
def hit := [225, 21, 12, 40, 40, 90, 14, 13, 226]
def miss := [225, 21, 12, 40, 40, 14, 13, 226]

noncomputable def guardAt (lo n : Nat) :=
  let g := Val.tuple [.adtVal 0 (.tuple [.bytes clone]), usizeScalarVal lo,
    usizeScalarVal n, EmptyEdit.noneVal, .unit]
  Val.adtVal 0 (.tuple [.adtVal 1 (.tuple [g])])

def lenId (fixed : Bool) := if fixed then 9 else 8
def getId (fixed : Bool) := if fixed then 5 else 4
def table (cm : CallerMemory) : Query := ⟨[.ptr (EmptyEdit.ptr 9)], cm⟩
def request (cm : CallerMemory) (id : Nat) : Query :=
  ⟨[.ptr (EmptyEdit.ptr 9), .ptr (EmptyEdit.ptr id)], cm⟩

noncomputable def reply (id : Nat) (fault : Bool) :=
  WriterPage.resume (sequential id) (answer fault)

-- Check the complete surviving memory, all service calls in order
-- and the unique public result, including successes at lower fuel.
def Observed (id : Nat) (fault : Bool) (q : Query) (ids : List Nat)
    (ret : Val) :=
  let e := sequential id
  let f := reply id fault
  let out : Out := ⟨ret, q.callerMem⟩
  EmptyEdit.Invoked e f q out ∧
    ∃ x, e.initial q x ∧ EmptyEdit.Calls e f out ids x

private theorem invoked {e : Engine State} {f : EmptyEdit.Stub State}
    {q ids out} (record : EmptyEdit.record e f q ids = some out) :
    EmptyEdit.Invoked e f q out ∧
    ∃ x, e.initial q x ∧ EmptyEdit.Calls e f out ids x := by
  unfold EmptyEdit.record at record
  cases start : e.boot q with
  | error => rw [start] at record; cases record
  | ok x =>
    rw [start] at record
    obtain ⟨trace, ok, levels⟩ := EmptyEdit.inspect record
    unfold EmptyEdit.Invoked Caller.invoke Caller.heights
    rw [start]
    exact ⟨⟨Caller.finite trace.run,
      fun _ _ run => trace.agrees (Caller.sound run), ok, levels⟩,
      x, start, trace⟩

private theorem returned {e : Engine State} {f : EmptyEdit.Stub State}
    {q ids out} (ok : EmptyEdit.record e f q ids = some out) :
    Caller.invoke e f q 3600 = some out :=
  (invoked ok).1.2.2.1

private theorem observed {id fault q ids ret}
    (result : EmptyEdit.record (sequential id) (reply id fault) q ids =
      some ⟨ret, q.callerMem⟩) : Observed id fault q ids ret :=
  invoked result

-- Check the input key, then resolve the bytes behind a hit using
-- only the clone left alive after cleanup.
def Reads (fixed : Bool) (q : Query) (ids : List Nat) (key : Dispatch.Data)
    (ret : Val) (value : Option Spec.Bytes) :=
  Memory.inputs q fixed = some [key] ∧
    Observed (getId fixed) false q ids ret ∧
    Memory.live pages ⟨ret, q.callerMem⟩ = some value

-- Invoke both public methods on the complete returning memory.
-- The table and the original key are still at their old addresses.
def After (previous : Option Out) (fixed : Bool) (key : Dispatch.Data)
    (n : Nat) (ids : List Nat) (ret : Val) (value : Option Spec.Bytes) :=
  ∃ out, previous = some out ∧
    Observed (lenId fixed) false (table out.callerMem)
      (if n == 0 then cleared else live) (.adtVal 0 (.tuple [raw .i64 n])) ∧
    Reads fixed (request out.callerMem (if fixed then 10 else 11))
      ids key ret value

noncomputable def first (fixed : Bool) :=
  Caller.invoke (FirstInsert.engine fixed) (FirstInsert.resume fixed)
    (FirstInsert.input fixed) 3600

theorem inserted (fixed : Bool) :
    After (first fixed) fixed
      (if fixed then .word FirstInsert.keyWord
       else .bytes (FirstInsert.key false))
      1 hit (guardAt (FirstInsert.valueStart fixed)
        (FirstInsert.value fixed).length)
      (some (FirstInsert.value fixed)) := by
  cases fixed
  · refine ⟨_, returned FirstInsert.returnedSlices, observed ?_,
      ?_, observed ?_, ?_⟩ <;> redb_kernel_refl
  · refine ⟨_, returned FirstInsert.returnedWord, observed ?_,
      ?_, observed ?_, ?_⟩ <;> redb_kernel_refl

theorem replaced :
    After (Caller.invoke Replace.engine Replace.resume Replace.input 6040)
      true (.word 1) 3 hit (guardAt 36 8) (some Replace.value) := by
  refine ⟨_, Replace.exercise.1, observed ?_, ?_, observed ?_, ?_⟩ <;>
    redb_kernel_refl

theorem removed :
    After (Caller.invoke Hit.engine Last.resume Last.input 3600)
      true (.word FirstInsert.keyWord) 0 cleared EmptyEdit.success none := by
  refine ⟨_, returned Last.sequence, observed ?_,
    ?_, observed ?_, ?_⟩ <;> redb_kernel_refl

-- Keep the first table and query. A failed page resolution must
-- propagate the error and drop both owners, with no page to release.
theorem failed :
    ∃ out, first true = some out ∧
      Observed (lenId true) true (table out.callerMem) refused closed ∧
      Observed (getId true) true (request out.callerMem 10) refused closed := by
  refine ⟨_, returned FirstInsert.returnedWord, observed ?_, observed ?_⟩ <;>
    redb_kernel_refl

noncomputable def guardQuery (out : Out) : Option Query := do
  let .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) := out.ret | none
  Hit.receiver out.callerMem g

noncomputable def drop (result : Option Out) : Option Out :=
  (result.bind guardQuery).bind fun q =>
    Caller.invoke Hit.destructor Hit.onDrop q 3600

theorem dropped :
    drop (Caller.invoke Hit.engine Hit.resume Hit.input 3600) =
      some Hit.Drop.released := by
  rw [returned Hit.sequence]
  have state : (some Hit.publicReturn).bind guardQuery = Hit.Drop.query := by
    redb_kernel_refl
  unfold drop
  rw [state]
  have full := Hit.Drop.recorded
  cases got : Hit.Drop.query with
  | none => rw [got] at full; cases full
  | some q =>
    rw [got] at full
    change EmptyEdit.record Hit.destructor Hit.onDrop q [64] = _ at full
    exact returned full

theorem erased :
    After (drop (Caller.invoke Hit.engine Hit.resume Hit.input 3600))
      true (.word 1) 2 miss EmptyEdit.success none := by
  refine ⟨_, dropped, observed ?_, ?_, observed ?_, ?_⟩ <;> redb_kernel_refl

-- Add only a fresh key allocation to the post-destructor memory.
-- The duplicate value has moved from byte 44 to byte 28.
noncomputable def other :=
  let key := EmptyEdit.encode (.int .i64 false) (raw .i64 2)
  let cm := Hit.Drop.released.callerMem
  request ⟨cm.allocations ++ [⟨16, 3, .shared, key, true⟩]⟩ 16

theorem survives :
    Reads true other hit (.word 2) (guardAt 28 8) (some (Spec.little 8 9)) := by
  refine ⟨?_, observed ?_, ?_⟩ <;> redb_kernel_refl

end ReadAfterEdit
