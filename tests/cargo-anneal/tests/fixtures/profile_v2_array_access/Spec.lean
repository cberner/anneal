-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

/-!
Each helper takes an array reference and moves the whole array through one
unaligned access. The specification says, for every valid entry, that

* the pointer is valid for the whole access at alignment one, since
  `readBytes _ _ _ 0` and `writeBytes _ _ 0 _` succeed on the entry memory,
* the value or the bytes are the little-endian ones, and
* nothing else in caller memory changes.

It also exhibits a valid entry with only the alignment of the array type.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The helpers are safe functions, so they ask nothing beyond valid
arguments. -/
def safetyPre (_ : String) (_ : Query) : Prop := True

/-- The `u64` with bit pattern `x`. -/
noncomputable def u64 (x : BitVec 128) : Val := .scalar ⟨.i64, false, x⟩

/-- `n` signed 64-bit lanes with the bit patterns `xs`, lowest first. -/
noncomputable def vector (xs : List (BitVec 64)) : Val :=
  .array (xs.map fun x => .scalar ⟨.i64, true, bvZeroExtend 128 x⟩)

/-- Split bytes into `n` little-endian lanes, lowest address first. -/
noncomputable def lanes : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | n + 1, bs => BitVec.ofNat 64 (decodeUInt .little (bs.take 8)) ::
      lanes n (bs.drop 8)

/-- The little-endian bytes of each lane, lowest address first. -/
noncomputable def laneBytes : List (BitVec 64) → List UInt8
  | [] => []
  | x :: xs => encodeUInt .little 8 x.toNat ++ laneBytes xs

/-- Body `i` reads `size` bytes through its argument, returns `value` of
them, and leaves caller memory unchanged. -/
def Loads (p : Program) (i size : Nat) (value : List UInt8 → Val) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies i with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (aid : AllocId) (off : UInt64) (span : List AllocByte)
        (bs : List UInt8),
        q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
        readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩
          size 0 = .ok span ∧
        initBytes? span = some bs ∧
        BehaviorV2 (entryProgForBody p i) q
          (TerminalOut.returned ⟨value bs, q.callerMem⟩)

/-- Body `i` writes the bytes `bs` of its value argument, as related by
`Stored`, through its pointer argument. The rest of caller memory is
unchanged. -/
def Stores (p : Program) (i : Nat) (Stored : Val → List UInt8 → Prop) :
    Prop :=
  match Trusted.MirSemantics.getElem? p.bodies i with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (aid : AllocId) (off : UInt64) (v : Val) (bs : List UInt8)
        (mem : MemoryState),
        q.args = [.ptr ⟨some aid, off, .isize⟩, v] ∧
        Stored v bs ∧
        writeBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ 0
          (bs.map fun b => .init b none) = .ok mem ∧
        BehaviorV2 (entryProgForBody p i) q
          (TerminalOut.returned
            ⟨.unit, extractCallerMemory q.callerMem mem⟩)

def StoredU64 (v : Val) (bs : List UInt8) : Prop :=
  ∃ x : BitVec 128, v = u64 x ∧ bs = encodeUInt .little 8 x.toNat

def StoredLanes (n : Nat) (v : Val) (bs : List UInt8) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = n ∧ v = vector xs ∧ bs = laneBytes xs

/-- Body `i` accepts an array of `size` bytes at offset `off` of an
allocation that promises only `2 ^ alignLog2` alignment. -/
def AcceptsAt (p : Program) (i : Nat) (alignLog2 : Nat) (off : UInt64)
    (size : Nat) (rest : List Val) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies i with
  | none => False
  | some body =>
    ValidEntryArgsV2 body ⟨.ptr ⟨some 1, off, .isize⟩ :: rest,
      ⟨[{ allocId := 1, alignLog2 := alignLog2, mutability := .mut
          bytes := List.replicate (off.toNat + size) (.init 0 none) }]⟩⟩

def property (p : Program) : Prop :=
  (Loads p 0 8 (fun bs => u64 (BitVec.ofNat 128 (decodeUInt .little bs))) ∧
    Stores p 1 StoredU64 ∧
    Loads p 2 32 (fun bs => vector (lanes 4 bs)) ∧
    Stores p 3 (StoredLanes 4) ∧
    Loads p 4 32 (fun bs => vector (lanes 4 bs)) ∧
    Stores p 5 (StoredLanes 4) ∧
    Loads p 6 64 (fun bs => vector (lanes 8 bs)) ∧
    Stores p 7 (StoredLanes 8) ∧
    Loads p 8 64 (fun bs => vector (lanes 8 bs)) ∧
    Stores p 9 (StoredLanes 8)) ∧
  AcceptsAt p 0 0 1 8 [] ∧
  AcceptsAt p 1 0 1 8 [u64 0] ∧
  AcceptsAt p 2 0 1 32 [] ∧
  AcceptsAt p 3 0 1 32 [vector [0, 0, 0, 0]] ∧
  AcceptsAt p 4 3 8 32 [] ∧
  AcceptsAt p 5 3 8 32 [vector [0, 0, 0, 0]] ∧
  AcceptsAt p 6 0 1 64 [] ∧
  AcceptsAt p 7 0 1 64 [vector [0, 0, 0, 0, 0, 0, 0, 0]] ∧
  AcceptsAt p 8 3 8 64 [] ∧
  AcceptsAt p 9 3 8 64 [vector [0, 0, 0, 0, 0, 0, 0, 0]]

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
