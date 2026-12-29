-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicGuardSpec
import EditDataSpec

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow

variable {σ : Type}

-- Inspect the representation without a machine transition. A dead,
-- moved, partially initialized or unreadable local has no observation.
noncomputable def localValue (p : Program) (f : FrameState)
    (m : MemoryState) (i : Nat) : Option Val := do
  match ← f.locals[i]? with
  | .immediate v => v
  | .indirect ptr =>
    let b ← activeFrameBody p f
    let ty ← b.locals[i]?
    match loadIndirectV2 m ty ptr with
    | .ok v => v
    | .error _ => none
  | _ => none

-- The public result and removal replies carry just the old guard.
-- The insertion worker and its caller also pass back a mutable loan.
-- Check local zero and the destination after each of the two pops.
inductive ReplySlot where
  | single
  | pair
  | other

def selectSlot (id : Nat) (fixed : Bool) (frame i : Nat) :=
  if Nat.beq frame id && Nat.beq i 0 then ReplySlot.single
  else if Nat.beq id (insertId fixed) &&
      ((Nat.beq frame id && Nat.beq i 13) ||
       ((Nat.beq frame (Call.putHelper fixed) || Nat.beq frame (Call.putWorker fixed)) &&
         Nat.beq i 0)) then .pair
  else if Nat.beq id (removeId fixed) &&
      ((Nat.beq frame id && Nat.beq i 12) ||
       ((Nat.beq frame (Call.cutHelper fixed) || Nat.beq frame (Call.cutWorker fixed)) &&
         Nat.beq i 0)) then .single
  else .other

-- Read both operands from the caller before the public call mutates
-- memory. Compare the encoded key as well as the new value.
noncomputable def inputBytes (fixed : Bool) (input : Query) : Option Entry := do
  match fixed, ← inputs input fixed with
  | true, [.word k, .word v] => some (little 8 k, little 8 v)
  | false, [.bytes k, .bytes v] => some (k, v)
  | _, _ => none

-- Equal values can occur at different slots. Require the exact
-- value boundaries for a row bearing this key. A zero-width value
-- still starts on the boundary of its own column entry.
def atRow (c : Config) (row : Entry) (image : Bytes) (lo n : Nat) :=
  let count := readNat 2 (image.drop 2)
  let start := keyStart c count
  let key := Fields.boundary image c.keyWidth 4 start
  let first := Fields.valueStart c image count
  let value := Fields.boundary image c.valueWidth (Fields.valueTable c count) first
  image.head? == some 1 && Nat.ble start first && Nat.ble first lo &&
    select lo n image == some row.2 &&
    (List.range count).any fun i =>
      Nat.beq (value i) lo && Nat.beq (value (i + 1)) (lo + n) &&
      Nat.ble start (key i) && Nat.beq (key (i + 1)) (key i + row.1.length) &&
      Nat.ble (key (i + 1)) first && select (key i) row.1.length image == some row.1

-- The issued writes identify the destination independently of the
-- handle. A split has two new leaves and may also publish a parent.
-- Require one leaf write containing the input row.
noncomputable def destination (writes : List PageLog.Request) (row : Entry) : Option Page :=
  let targets := writes.filterMap fun r =>
    match PageLog.expected r.op with
    | some (.leaf xs) =>
      if xs.any (fun x => x.1 == row.1 && x.2 == row.2) then some r.target else none
    | _ => none
  match targets with
  | [p] => some p
  | _ => none

noncomputable def writableImage (a : Pages) (cm : CallerMemory)
    (writes : List PageLog.Request) (row : Entry) : Val → Option Bytes
  | .bytes h => do
    if !Nat.beq h.length 48 then none else
      let p ← destination writes row
      let (q, image) ← a.writable cm h
      if Nat.beq p.region q.region && Nat.beq p.index q.index &&
          Nat.beq p.order q.order then some image else none
  | _ => none

-- Resolve the actual mutable page while the guard is live. An
-- out-of-bounds range must fail even for a zero-length value.
noncomputable def exclusive (a : Pages) (cm : CallerMemory) (c : Config)
    (writes : List PageLog.Request) (row : Entry) : Val → Bool
  | .tuple [h, .scalar ⟨.isize, false, lo⟩, .scalar ⟨.isize, false, n⟩, .unit] =>
    (writableImage a cm writes row h).any fun image =>
      atRow c row image lo.toNat n.toNat
  | _ => false

-- Decode both guards before either destination is consumed. The
-- caller keeps only the old value. Check the new bytes here, before
-- the outer wrapper releases its exclusive access.
noncomputable def pairValue (a : Pages) (cm : CallerMemory) (c : Config)
    (writes : List PageLog.Request) (row : Entry) : Val → Option Data
  | .adtVal 0 (.tuple [.tuple [old, fresh]]) => do
    if !exclusive a cm c writes row fresh then none else
      let readGuard := fun v => (loan a cm v).map Loan.data
      let .tagged 0 [v] ← answer readGuard (.adtVal 0 (.tuple [old])) | none
      some (success (.fields [v, guard 0]))
  | _ => none

noncomputable def fromFrame (e : Engine σ) (id : Nat) (c : Config) (fixed : Bool)
    (input : Query) (pages : Pages) (writes : List PageLog.Request) (s : σ) (i : Nat)
    (other : FrameState → Option Data) : Option Data := do
  let f ← e.active s
  let m := e.memory s
  let readGuard := fun v => (loan pages ⟨m.allocations⟩ v).map Loan.data
  match selectSlot id fixed f.defId i with
  | .single => answer readGuard (← localValue e.program f m i)
  | .pair =>
    let row ← inputBytes fixed input
    pairValue pages ⟨m.allocations⟩ c writes row (← localValue e.program f m i)
  | .other => other f

end Update.Machine.Memory
