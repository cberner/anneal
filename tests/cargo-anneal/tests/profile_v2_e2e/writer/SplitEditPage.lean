-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SplitEditInput

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec TreeFlow TreeEdit PageLog Update Update.Machine
open WriterPage (raw token fromTable readPage)
open EmptyEdit (ptr)

-- The page tracker records the two leaf grants, retirement of the
-- old leaf, and the new branch grant. It is outside the tree image.
noncomputable def phase (cm : CallerMemory) : Nat :=
  match findAllocation 13 cm.allocations with
  | some ⟨_, 0, .mut, [.init n none], true⟩ => n.toNat
  | _ => 5

def leafBytes (k v : Nat) : Bytes :=
  [1, 0, 2, 0] ++ [k, k + 1, v, v + 1].flatMap (little 8) ++ List.replicate 28 0
def branchBytes : Bytes :=
  [2, 0, 1, 0, 0, 0, 0, 0] ++ little 16 999 ++ little 16 999 ++
    little 8 2 ++ little 8 3 ++ little 8 1

noncomputable def ready (cm : CallerMemory) (i : Nat) :=
  let bytes := if i == 2 then leafBytes 0 8
    else if i == 3 then leafBytes 2 10 else branchBytes
  decide (Memory.buffer cm (ptr (13 + i)) 64 = some bytes)

def number (i : Nat) := Val.tuple [raw .i32 0, raw .i32 i, raw .i8 0]
def lease (i : UInt8) := Val.bytes (List.replicate 48 (.init i none))

private def index (h : List AllocByte) : Option Nat :=
  if token 48 2 h then some 2
  else if token 48 3 h then some 3
  else if token 48 4 h then some 4 else none

-- Both grants are writable. The new value lies in the first slot
-- of the right leaf. Its loan must never resolve to the parent.
noncomputable def splitPages : Memory.Pages :=
  { EmptyEdit.closed with
    pinned := Hit.pinned
    writable := fun cm h => do
      if token 48 3 h then some (target 3, ← Memory.buffer cm (ptr 16) 64)
      else if token 48 4 h then some (target 4, ← Memory.buffer cm (ptr 17) 64)
      else none }

private noncomputable def reserve (cm : CallerMemory) (n : Nat) : Option Val := do
  let (i, size) ← match phase cm with
    | 0 => some (2, 36)
    | 1 => if ready cm 2 then some (3, 36) else none
    | 3 => some (4, 64)
    | _ => none
  if Nat.beq n size && decide (Memory.buffer cm (ptr (13 + i)) 64 =
      some FirstInsert.spare) then
    some (.adtVal 0 (.tuple [lease (UInt8.ofNat i)]))
  else none

noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val := do
  let cm : CallerMemory := ⟨m.allocations⟩
  match id, argValues xs with
  | 59, [a, .scalar ⟨.isize, false, n⟩, .ptr ⟨some 8, 16, .isize⟩] =>
    if fromTable a then reserve cm n.toNat else none
  | 56, [v] | 57, [v] | 64, [v] =>
    let (.ref _ ty, _) ← xs.head? | none
    let .bytes h ← Memory.load cm ty v | none
    let i ← index h
    if Nat.beq id 56 then some (number i) else some (.slicePtr (ptr (13 + i)) 64)
  | 17, [.bytes h] =>
    let i ← index h
    if ready cm i then some .unit else none
  | 163, [a, p, .ptr ⟨some 8, 16, .isize⟩] =>
    if fromTable a && readPage p && phase cm == 2 && ready cm 2 && ready cm 3 then
      some (.bool true)
    else none
  | _, _ =>
    if phase cm < 3 && id != 108 then Hit.supplyPage m id xs else none

noncomputable def resume (s : State) : Option (Nat × State) := do
  let (id, next) ← WriterPage.resume engine answer s
  if id == 59 || id == 163 then
    let version := UInt8.ofNat (phase ⟨s.mem.allocations⟩ + 1)
    let .ok mem := writeBytes next.mem ⟨13, 0⟩ 0 [.init version none] | none
    some (id, { next with mem })
  else some (id, next)

end SplitEdit
