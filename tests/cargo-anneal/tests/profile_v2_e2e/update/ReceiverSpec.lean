-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RemovalReadSpec

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ : Type}

-- Preserve the allocation identity and add the field offset to the
-- caller's byte offset as naturals. A wrapped pointer cannot match.
structure Receiver where
  addr : AllocId
  start : Nat
  offsets : List Nat

def receiver (p : Program) (id : Nat) (input : Query) : Option Receiver := do
  let b ← p.bodies[id]?
  let .ref .mut (.struct_ layout _) ← b.locals[1]? | none
  let .ptr ⟨some n, off, .isize⟩ ← input.args.head? | none
  some ⟨n, off.toNat, layout.fieldOffsets⟩

def Receiver.atField (r : Receiver) (i : Nat) : Val → Bool
  | .ptr ⟨some n, off, .isize⟩ =>
    Nat.beq n r.addr && r.offsets[i]?.any (fun j => Nat.beq off.toNat (r.start + j))
  | _ => false

-- The constructor takes four reborrows in order. Check the same
-- fields in the returned helper and whenever it crosses the ABI.
def Receiver.loans (r : Receiver) (h alloc freed tracker : Val) :=
  r.atField 2 h && r.atField 0 alloc && r.atField 4 freed && r.atField 5 tracker

def Receiver.handle (r : Receiver) : Val → Bool
  | .tuple [h, a, f, t, .unit, .unit, .tuple [.unit]] => r.loans h a f t
  | _ => false

noncomputable def Receiver.borrow (r : Receiver) (cm : CallerMemory) :
    MirTy × Val → Bool
  | (.ref .mut ty, v) => (load cm ty v).any r.handle
  | _ => false

noncomputable def byteOperand (cm : CallerMemory) : Val → Option Data
  | .slicePtr p n => (buffer cm p n.toNat).map Data.bytes
  | _ => none

-- Before calling the worker, read the typed references passed to
-- the wrapper and the two byte slices (one on removal) passed on
-- to the worker. Every read uses this call's current allocations.
noncomputable def Receiver.forward (r : Receiver) (cm : CallerMemory)
    (c : Config) (fixed put outer : Bool) (pc : Nat) :
    List (MirTy × Val) → Option (List Data)
  | xs => do
    match outer, pc, put, xs with
    | true, 0, _, [(.ref .mut ty, h), (.ref .shared _, a),
        (.ref .mut _, f), (.ref .shared _, t)] =>
      if r.loans h a f t then
        some (Update.loans c (encode (← decode (← load cm ty h))))
      else none
    | true, 1, false, [p, (_, key)] =>
      if r.borrow cm p then some [operation c slot, ← argument cm fixed key]
      else none
    | true, 1, true, [p, (_, key), (_, val)] =>
      if r.borrow cm p then
        some [operation c slot, ← argument cm fixed key, ← argument cm fixed val]
      else none
    | false, 0, _, [(_, key)]
    | false, 2, true, [(_, key)] => some [← argument cm fixed key]
    | false, 2, false, [p, (_, key), (_, .bool true)] =>
      if r.borrow cm p then some [operation c slot, ← byteOperand cm key, .word 1]
      else none
    | false, 4, true, [p, (_, key), (_, val)] =>
      if r.borrow cm p then some [operation c slot, ← byteOperand cm key, ← byteOperand cm val]
      else none
    | _, _, _, _ => none

-- Fields three and five are the queue and tracker. Resolve each
-- Arc through its captured field type and actual receiver address.
-- Neither a matching layout nor the other Arc suffices.
noncomputable def Receiver.payload (r : Receiver) (p : Program)
    (id : Nat) (cm : CallerMemory) (field : Nat) :
    Option (StructLayout × AllocId) := do
  let b ← p.bodies[id]?
  let .ref .mut (.struct_ _ fields) ← b.locals[1]? | none
  let ty ← fields[field]?
  let payload ← arcServiceLayout ty
  let off ← r.offsets[field]?
  let start := r.start + off
  let addr : PtrVal := ⟨some r.addr, UInt64.ofNat start, .isize⟩
  if !Nat.beq addr.offsetBytes.toNat start then none else
    match readServiceArc (entryMemoryWithCaller cm) ty addr payload with
    | .ok inner => some (payload, ← inner.allocId)
    | .error _ => none

noncomputable def Receiver.queue (r : Receiver) (p : Program)
    (id : Nat) (cm : CallerMemory) (layout : StructLayout) : Option AllocId := do
  let (ty, q) ← r.payload p id cm 3
  if StructLayout.beq ty layout then some q else none

-- Read all remaining calls on the two successful public paths.
-- The witness is a zero-sized marker. The exclusive guard still
-- names the inserted bytes when redb starts dropping that guard.
noncomputable def Receiver.cleanup (r : Receiver) (p : Program)
    (id : Nat) (cm : CallerMemory) (c : Config) (pages : Pages) (fixed put : Bool)
    (input : Query) (writes : List PageLog.Request) (pc : Nat) :
    List (MirTy × Val) → Option (List Data)
  | xs => do
    match put, pc, xs with
    | _, 3, [(.ref .shared (.opaqueHandle l), .ptr ⟨some q, 16, .isize⟩),
        (.ref .mut (.vec _), v)] =>
      if Nat.beq (← r.queue p id cm l) q && r.atField 4 v then
        some [.token 8, .token 5]
      else none
    | false, 4, [(.ref .mut ty, w)]
    | true, 14, [(.ref .mut ty, w)] =>
      let .tuple [.unit] ← load cm ty w | none
      some [witness]
    | true, 7, [(.ref .mut ty, w)] =>
      let row ← inputBytes fixed input
      if exclusive pages cm c writes row (← load cm ty w) then some [guard 0] else none
    | true, 16, [(.opaqueHandle _, v)] =>
      let row ← inputBytes fixed input
      let _ ← writableImage pages cm writes row v
      some [.token 0]
    | _, _, _ => none

-- For delete_key, read the page request, search arguments and
-- finish_deletion request from the actual call operands. Require
-- the same allocator and helper fields as in the caller.
noncomputable def Receiver.remove (r : Receiver) (p : Program)
    (c : Config) (fixed : Bool) (a : Pages) (cm : CallerMemory)
    (pc : Nat) : List (MirTy × Val) → Option (List Data)
  | xs => do
    match pc, xs with
    | 1, [(_, x), (_, q), (_, .enumVal _ 0)] =>
      if r.atField 0 x then
        some [PlanDelete.allocator c, num (← Removal.number q), absent]
      else none
    | 5, [x, (_, h), (_, k), (_, .bool allow)] =>
      if r.borrow cm x then
        some [PlanDelete.helper c, ← Removal.pinned a cm h,
          ← byteOperand cm k, boolean allow]
      else none
    | 16, [x, (_, v), (_, .scalar ⟨.i64, false, n⟩)] =>
      if r.borrow cm x then
        some [PlanDelete.helper c, ← Removal.result p fixed a cm v, .word n.toNat]
      else none
    | _, _ => none

-- as_bytes produces an array on words and a slice on byte keys.
noncomputable def encodedValue (cm : CallerMemory) : Val → Option Data
  | .array xs => do
    let bs ← xs.mapM fun v =>
      match v with
      | .scalar ⟨.i8, false, n⟩ => some (BitVec.ofNat 8 n.toNat)
      | _ => none
    some (.bytes bs)
  | v => byteOperand cm v

end Update.Machine.Memory
