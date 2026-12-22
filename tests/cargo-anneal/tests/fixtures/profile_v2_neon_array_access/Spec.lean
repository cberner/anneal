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

* the pointer is valid for all 16 bytes at alignment one, since
  `readBytes _ _ 16 0` and `writeBytes _ _ 0 _` succeed on the entry memory,
* the lanes are unsigned, the lowest one first, and each `u64` lane holds or
  gives its bytes in little-endian order, and
* nothing else in caller memory changes.

It also exhibits a valid entry with only the alignment of the array type.
-/

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- The helpers are safe functions, so they ask nothing beyond valid
arguments. -/
def safetyPre (_ : String) (_ : Query) : Prop := True

/-- One unsigned lane per byte. -/
noncomputable def u8s (bs : List UInt8) : Val :=
  .array (bs.map fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)

/-- Two unsigned 64-bit lanes, lowest first. -/
noncomputable def u64s (x y : BitVec 64) : Val :=
  .array [.scalar ⟨.i64, false, bvZeroExtend 128 x⟩,
    .scalar ⟨.i64, false, bvZeroExtend 128 y⟩]

/-- The little-endian word in the first eight bytes. -/
noncomputable def word (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (decodeUInt .little (bs.take 8))

/-- Body `i` reads 16 bytes through its argument, returns `value` of them,
and leaves caller memory unchanged. -/
def Loads (p : Program) (i : Nat) (value : List UInt8 → Val) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies i with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (aid : AllocId) (off : UInt64) (span : List AllocByte)
        (bs : List UInt8),
        q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
        readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩
          16 0 = .ok span ∧
        initBytes? span = some bs ∧
        BehaviorV2 (entryProgForBody p i) q
          (TerminalOut.returned ⟨value bs, q.callerMem⟩)

/-- Body `i` writes both lanes of its value argument through its pointer
argument. The rest of caller memory is unchanged. -/
def Stores (p : Program) (i : Nat) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies i with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ (aid : AllocId) (off : UInt64) (x y : BitVec 64) (mem : MemoryState),
        q.args = [.ptr ⟨some aid, off, .isize⟩, u64s x y] ∧
        writeBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ 0
          ((encodeUInt .little 8 x.toNat ++ encodeUInt .little 8 y.toNat).map
            fun b => .init b none) = .ok mem ∧
        BehaviorV2 (entryProgForBody p i) q
          (TerminalOut.returned
            ⟨.unit, extractCallerMemory q.callerMem mem⟩)

/-- Body `i` accepts an array of 16 bytes at offset `off` of an allocation
that promises only `2 ^ alignLog2` alignment. -/
def AcceptsAt (p : Program) (i : Nat) (alignLog2 : Nat) (off : UInt64)
    (rest : List Val) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies i with
  | none => False
  | some body =>
    ValidEntryArgsV2 body ⟨.ptr ⟨some 1, off, .isize⟩ :: rest,
      ⟨[{ allocId := 1, alignLog2 := alignLog2, mutability := .mut
          bytes := List.replicate (off.toNat + 16) (.init 0 none) }]⟩⟩

def property (p : Program) : Prop :=
  Loads p 0 u8s ∧
  Loads p 1 (fun bs => u64s (word bs) (word (bs.drop 8))) ∧
  Stores p 2 ∧
  AcceptsAt p 0 0 1 [] ∧
  AcceptsAt p 1 3 8 [] ∧
  AcceptsAt p 2 3 8 [u64s 0 0]

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
