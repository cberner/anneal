-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineRunSpec
import DispatchDataSpec

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics
open Spec Dispatch

-- Only the three opaque backing variants use a storage service. Each
-- service receives the actual handle, including its provenance.
-- Resolve each writable handle to its page number and live image.
-- This includes the new value while the insert guard is held.
structure Pages where
  pinned : CallerMemory → List AllocByte → Option (Page × Bytes)
  writable : CallerMemory → List AllocByte → Option (Page × Bytes)
  shared : CallerMemory → List AllocByte → Option Bytes

def plain : List AllocByte → Option Bytes
  | [] => some []
  | .init b none :: bs => (plain bs).map (fun rest => b.toBitVec :: rest)
  | _ => none

noncomputable def buffer (cm : CallerMemory) (p : PtrVal) (n : Nat) :=
  match readBufBytesV2 (entryMemoryWithCaller cm) ⟨1, 0⟩ p 0 n with
  | .ok bs => plain bs
  | _ => none

noncomputable def load (cm : CallerMemory) (ty : MirTy) : Val → Option Val
  | .ptr ⟨some id, off, .isize⟩ =>
    match loadIndirectV2 (entryMemoryWithCaller cm) ty ⟨id, off.toNat⟩ with
    | .ok v => v
    | _ => none
  | _ => none

-- Reading a slice argument requires two loads. The pointer passed
-- by the caller addresses a fat pointer, not its data.
noncomputable def argument (cm : CallerMemory) (fixed : Bool) (v : Val) :
    Option Data :=
  if fixed then
    match load cm (.int .i64 false) v with
    | some (.scalar ⟨.i64, false, n⟩) => some (.word n.toNat)
    | _ => none
  else
    match load cm (.ref .shared (.slice (.int .i8 false))) v with
    | some (.slicePtr p n) => (buffer cm p n.toNat).map Data.bytes
    | _ => none

noncomputable def inputs (input : Query) (fixed : Bool) : Option (List Data) :=
  match input.args with
  | [_, k] => (argument input.callerMem fixed k).map (fun key => [key])
  | [_, k, v] => do
    let key ← argument input.callerMem fixed k
    let value ← argument input.callerMem fixed v
    some [key, value]
  | _ => none

structure Root where
  page : Page
  checksum : BitVec 128
  count : Nat

def size : Option Root → Nat
  | none => 0
  | some h => h.count

def decode : Val → Option (Option Root)
  | .adtVal 0 (.tuple []) => some none
  | .adtVal 1 (.tuple [.tuple [.tuple [.scalar ⟨.i32, false, r⟩,
      .scalar ⟨.i32, false, i⟩, .scalar ⟨.i8, false, o⟩],
      .scalar ⟨.i128, false, checksum⟩, .scalar ⟨.i64, false, count⟩]]) =>
    some (some ⟨⟨r.toNat, i.toNat, o.toNat⟩, checksum, count.toNat⟩)
  | _ => none

-- Use the captured layout to read the root from the original table
-- address, even when the call replaced its queue or root.
noncomputable def root (p : Program) (id : Nat) (input : Query)
    (cm : CallerMemory) : Option (Option Root) := do
  let b ← p.bodies[id]?
  let .ref .mut (.struct_ layout fields) ← b.locals[1]? | none
  let .ptr ⟨some aid, off, .isize⟩ ← input.args.head? | none
  let field ← fields[2]?
  let offset ← layout.fieldOffsets[2]?
  let m := entryMemoryWithCaller cm
  match loadIndirectV2 m field ⟨aid, off.toNat + offset⟩ with
  | .ok (some r) => decode r
  | _ => none

end Update.Machine.Memory
