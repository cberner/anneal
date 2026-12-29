-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditInput

namespace MergeEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open WriterPage (raw token fromTable)
open SplitEdit (phase ready number lease pageId lent)
open EmptyEdit (ptr)

def handle (n : Nat) := Val.bytes (List.replicate 32 (.init (UInt8.ofNat n) none))

def handleId : Val → Option Nat
  | .bytes h =>
    if token 32 2 h then some 2 else if token 32 3 h then some 3
    else if token 32 4 h then some 4 else none
  | _ => none

def isLive (version i : Nat) :=
  (i == 2 && version < 3) || (i == 3 && version == 0) || (i == 4 && version < 4)

noncomputable def built (cm : CallerMemory) :=
  decide (Memory.buffer cm (ptr 18) 64 = some result)

def ok (x : Val) := Val.adtVal 0 (.tuple [x])

noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val := do
  let cm : CallerMemory := ⟨m.allocations⟩
  let version := phase cm
  match id, argValues xs with
  | 47, [a, p, .enumVal _ 0] =>
    let i ← pageId p
    if fromTable a && isLive version i && ready cm i then some (ok (handle i))
    else none
  | 40, [_] | 104, [_] | 115, [_] =>
    let i ← handleId (← FirstInsert.load cm (← xs.head?))
    if !(isLive version i && ready cm i) then none
    else if id == 40 then some (.slicePtr (ptr (13 + i)) 64)
    else if id == 104 then some (number i)
    else if i == 3 then some (.bytes snapshot)
    else none
  | 14, [h] => if (handleId h).isSome then some .unit else none
  | 100, [a] => if fromTable a then some (usizeScalarVal 64) else none
  | 106, [a, p] =>
    if fromTable a && version == 0 && pageId p == some 3 then some (.bool true)
    else none
  | 116, [a, p, .ptr ⟨some 8, 16, .isize⟩] =>
    if fromTable a && version == 0 && pageId p == some 3 then some .unit else none
  | 223, [_] =>
    let .bytes h ← FirstInsert.load cm (← xs.head?) | none
    if token 16 7 h && ready cm 3 then some (.slicePtr (ptr 16) 64) else none
  | 224, [.bytes h] => if token 16 7 h then some .unit else none
  | 59, [a, .scalar ⟨.isize, false, n⟩, .ptr ⟨some 8, 16, .isize⟩] =>
    if fromTable a && version == 1 && n.toNat == 52 &&
        decide (Memory.buffer cm (ptr 18) 64 = some blank) then some (ok (lease 5))
    else none
  | 56, [_] | 57, [_] | 64, [_] =>
    if version == 2 && lent 5 (← FirstInsert.load cm (← xs.head?)) then
      if id == 56 then some (number 5) else some (.slicePtr (ptr 18) 64)
    else none
  | 17, [v] => if lent 5 v && built cm then some .unit else none
  | 163, [a, p, .ptr ⟨some 8, 16, .isize⟩] =>
    let i ← pageId p
    if fromTable a && built cm &&
        ((version == 2 && i == 2) || (version == 3 && i == 4)) then some (.bool true)
    else none
  | _, _ => none

noncomputable def resume (s : State) : Option (Nat × State) := do
  let (id, next) ← WriterPage.resume engine answer s
  if id == 59 || id == 116 || id == 163 then
    let v := UInt8.ofNat (phase ⟨s.mem.allocations⟩ + 1)
    let .ok mem := writeBytes next.mem ⟨13, 0⟩ 0 [.init v none] | none
    some (id, { next with mem })
  else some (id, next)

end MergeEdit
