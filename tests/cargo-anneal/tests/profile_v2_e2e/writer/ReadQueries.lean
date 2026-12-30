-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitStorage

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

-- Check the complete surviving memory, all service calls in order
-- and the unique public result, including successes at lower fuel.
def ObservedWith {σ : Type} (e : Engine σ) (f : EmptyEdit.Stub σ)
    (q : Query) (ids : List Nat) (ret : Val) :=
  let out : Out := ⟨ret, q.callerMem⟩
  EmptyEdit.Invoked e f q out ∧
    ∃ x, e.initial q x ∧ EmptyEdit.Calls e f out ids x

variable {σ : Type} (engine : Nat → Engine σ)
  (reply : Nat → Bool → EmptyEdit.Stub σ)

-- Check the input key, then resolve the bytes behind a hit using
-- only the clone left alive after cleanup.
def ReadsWith (fixed : Bool) (q : Query) (ids : List Nat) (key : Dispatch.Data)
    (ret : Val) (value : Option Spec.Bytes) :=
  Memory.inputs q fixed = some [key] ∧
    ObservedWith (engine (getId fixed)) (reply (getId fixed) false) q ids ret ∧
    Memory.live pages ⟨ret, q.callerMem⟩ = some value

-- Invoke both public methods on the complete returning memory.
-- The table and the original key are still at their old addresses.
def AfterWith (previous : Option Out) (fixed : Bool) (key : Dispatch.Data)
    (n : Nat) (ids : List Nat) (ret : Val) (value : Option Spec.Bytes) :=
  ∃ out, previous = some out ∧
    ObservedWith (engine (lenId fixed)) (reply (lenId fixed) false) (table out.callerMem)
      (if n == 0 then cleared else live) (.adtVal 0 (.tuple [raw .i64 n])) ∧
    ReadsWith engine reply fixed (request out.callerMem (if fixed then 10 else 11))
      ids key ret value

end ReadAfterEdit
