-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.CanariesV2
public import Anneal.MirWp.V2Memory.UnalignedTransfer

public section

namespace Anneal.MirWp.ArrayAccess

open Trusted.MirAst Trusted.MirSemantics

/-- Keep the minimal audit fixture independent of the transfer library.
Its example must still be exactly the baseline instance of this model. -/
theorem transfer_baseline (m : Mutability) (n : Nat) (w : IntWidth)
    (word : MirTy) (extra : List StatementKind) :
    transfer m n w word extra =
      Unaligned.transfer (if Mutability.beq m .mut then "store" else "load")
        .baseline m w n word extra :=
  rfl

noncomputable abbrev word := MirTy.simd (.int .i64 true) 4 5

noncomputable abbrev loadBody :=
  Unaligned.transfer "load" .avx2 .shared .i8 32 word

@[expose] def source (last : AllocByte) : Allocation :=
  { allocId := 1, alignLog2 := 0, mutability := .mut
    bytes := .init 31 (some 1) ::
      (List.replicate 31 (.init 0 none) ++ [last]) }

/-- Offset one tests an unaligned read ending exactly at the boundary.
The marks outside and inside the span must survive in caller memory. -/
theorem vector_load_boundary :
    let p := { (program .shared) with bodies := [loadBody] }
    let cm : CallerMemory := ⟨[source (.init 7 (some 1))]⟩
    let q : Query := ⟨[ptr], cm⟩
    let v := Unaligned.vector [0, 0, 0, 0x0700000000000000]
    ValidEntryArgsV2 loadBody q ∧
      execProgV2 p 20 q (fun o => o = .returned ⟨v, cm⟩) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

@[expose] noncomputable def readAt (body : Body) (a : Allocation) (v : Val)
    (word : MirTy := word) :=
  execCoreCallOpInBodyOutcome body (entryMemoryWithCaller ⟨[a]⟩)
    (.ptrReadUnaligned .shared word) [(.rawPtr .shared word, v)] word

/-- A marked prefix cannot hide an uninitialized byte, a short or
dead allocation, or a pointer without an allocation. -/
theorem vector_load_invalid :
    let a := source (.init 7 (some 1))
    let hole := { a with bytes := .init 31 none :: .init 1 (some 1) ::
      (List.replicate 30 (.init 0 none) ++ [.uninit]) }
    readAt loadBody hole ptr = .fault .undefined ∧
    readAt loadBody { a with bytes := a.bytes.take 32 } ptr = .fault .undefined ∧
    readAt loadBody { a with live := false } ptr = .fault .undefined ∧
    readAt loadBody a (.ptr ⟨none, 0, .isize⟩) = .fault .undefined ∧
    readAt loadBody a (.ptr ⟨some 2, 1, .isize⟩) = .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A competing access breaks the derivation. The raw call alone
cannot reinterpret even a single byte carrying provenance. -/
theorem vector_load_requires_array :
    let a := source (.init 7 (some 1))
    let other := Unaligned.transfer "load" .avx2 .shared .i8 32 word
      [.assign ⟨1, []⟩ (.use (.copy ⟨1, []⟩))]
    singleArrayAccessV2 other = false ∧
    readAt other a ptr = .fault .unsupported ∧
    execCoreCallOp (entryMemoryWithCaller ⟨[a]⟩)
      (.ptrReadUnaligned .shared word) [(.rawPtr .shared word, ptr)] word =
        .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

noncomputable abbrev u64 := MirTy.int .i64 false

noncomputable abbrev intBody :=
  Unaligned.transfer "load" .baseline .shared .i8 8 u64

@[expose] def intSource (last : AllocByte) : Allocation :=
  { allocId := 1, alignLog2 := 0, mutability := .mut
    bytes := .init 31 (some 1) ::
      (List.replicate 7 (.init 0 none) ++ [last]) }

/-- One integer load follows the same rule at an odd offset. The mark on
its most significant byte affects neither the value nor caller memory. -/
theorem int_load_boundary :
    let p := { (program .shared) with bodies := [intBody] }
    let cm : CallerMemory := ⟨[intSource (.init 7 (some 1))]⟩
    let q : Query := ⟨[ptr], cm⟩
    let v := Val.scalar ⟨.i64, false, 0x0700000000000000⟩
    ValidEntryArgsV2 intBody q ∧
      execProgV2 p 20 q (fun o => o = .returned ⟨v, cm⟩) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The store replaces marked bytes by the bytes of its argument, lowest
first, and keeps the marked byte in front of the array. -/
theorem int_store_boundary :
    let b := Unaligned.transfer "store" .baseline .mut .i8 8 u64
    let p := { (program .mut) with bodies := [b] }
    let q : Query :=
      ⟨[ptr, .scalar ⟨.i64, false, 0x0807060504030201⟩],
        ⟨[intSource (.init 7 (some 1))]⟩⟩
    let out : Allocation := { intSource .uninit with
      bytes := .init 31 (some 1) :: Unaligned.plain [1, 2, 3, 4, 5, 6, 7, 8] }
    ValidEntryArgsV2 b q ∧
      execProgV2 p 24 q (fun o => o = .returned ⟨.unit, ⟨[out]⟩⟩) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A marked byte in the span cannot hide an uninitialized one. An access
outside one live allocation is undefined as well. -/
theorem int_load_invalid :
    let a := intSource (.init 7 (some 1))
    let hole := { a with bytes := .init 31 none :: .init 1 (some 1) ::
      (List.replicate 6 (.init 0 none) ++ [.uninit]) }
    readAt intBody hole ptr u64 = .fault .undefined ∧
    readAt intBody { a with bytes := a.bytes.take 8 } ptr u64 =
      .fault .undefined ∧
    readAt intBody { a with live := false } ptr u64 = .fault .undefined ∧
    readAt intBody a (.ptr ⟨some 2, 1, .isize⟩) u64 = .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Outside the checked body, a marked byte refuses the integer load, both
with a competing access and with no body at all. -/
theorem int_load_requires_array :
    let a := intSource (.init 7 (some 1))
    let other := Unaligned.transfer "load" .baseline .shared .i8 8 u64
      [.assign ⟨1, []⟩ (.use (.copy ⟨1, []⟩))]
    singleArrayAccessV2 intBody = true ∧ singleArrayAccessV2 other = false ∧
    readAt other a ptr u64 = .fault .unsupported ∧
    execCoreCallOp (entryMemoryWithCaller ⟨[a]⟩)
      (.ptrReadUnaligned .shared u64) [(.rawPtr .shared u64, ptr)] u64 =
        .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Even in the checked body, the marks are readable only as an integer. A
function pointer is an admitted pointee and these bytes encode one, but the
call refuses to load it. -/
theorem int_load_requires_integer :
    let a := { intSource .uninit with
      bytes := .init 31 none :: List.replicate 8 (.init 1 (some 1)) }
    let v := Val.scalar ⟨.i64, false, 0x0101010101010101⟩
    let f := MirTy.fnPtr 1
    isSupportedV2PointeeTy f = true ∧
    decodeValV2 profileV2TargetEndian f (a.bytes.drop 1) =
      .ok (some (.ptr ⟨some 1, 0x0101010101010101, .isize⟩)) ∧
    readAt intBody a ptr u64 = .ok v (entryMemoryWithCaller ⟨[a]⟩) ∧
    readAt intBody a ptr f = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Keep function pointer encodings out of integer views. -/
theorem vector_load_symbolic_source :
    let f := MirTy.fnPtr 1
    let src := MirTy.ref .shared (.array f 4)
    let dst := MirTy.ref .shared (.array (.int .i8 false) 32)
    let fs := Val.array (List.replicate 4 (.ptr ⟨some 0, 7, .isize⟩))
    (match evalRefRvalueV2 [.array f 4] [.immediate (some fs)]
        entryMemory src .shared ⟨0, []⟩ with
      | .ok (v, _, m) => evalTransmuteV2 m src v dst = .error .unsupported
      | .error _ => False) ∧
    isSharedRefTransmutePairV2 (.ref .shared (.slice f))
      (.ref .shared (.slice (.int .i64 false))) = false ∧
    evalBitsTransmuteV2 (.array f 4) fs
      (.struct_ ⟨1, 32, 3, [0, 8]⟩ [.int .i64 false, .array f 3]) =
        .error .unsupported ∧
    evalBitsTransmuteV2 f (.ptr ⟨some 1, 0, .isize⟩) (.int .isize false) =
      .error .unsupported ∧
    evalBitsTransmuteV2 (.array f 4) fs (.array f 4) = .ok fs ∧
    isSharedRefTransmutePairV2 src src = true ∧
    isSharedRefTransmutePairV2
      (.ref .shared (.array (.int .i64 false) 4)) dst = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Full per-body verification also applies to the wider word-array store. -/
theorem vector_store_verified (specs : SpecsV2) :
    let b := Unaligned.transfer "store" .avx512f .mut .i64 8
      (.simd (.int .i64 true) 8 6)
    BodyVerifiedWithCallSafetyV2 { (program .mut) with bodies := [b] }
      0 b specs :=
  Unaligned.store_verified (name := "store") (feature := .avx512f)
    (w := .i64) (k := 8) (n := 8) (a := 6) specs rfl rfl rfl rfl rfl

/-- The same lemmas verify one integer over a byte array and over an array
of wider elements. -/
theorem int_transfers_verified (specs : SpecsV2) :
    let load := Unaligned.transfer "load" .baseline .shared .i32 2
      (.int .i64 true)
    let store := Unaligned.transfer "store" .baseline .mut .i8 8 u64
    BodyVerifiedWithCallSafetyV2
        { (program .shared) with bodies := [load] } 0 load specs ∧
      BodyVerifiedWithCallSafetyV2
        { (program .mut) with bodies := [store] } 0 store specs :=
  ⟨Unaligned.load_bits_verified (name := "load") (feature := .baseline)
      (w := .i32) (k := 2) specs (.int .i64 true) rfl rfl rfl rfl,
    Unaligned.store_bits_verified (name := "store") (feature := .baseline)
      (w := .i8) (k := 8) specs (.int .i64 false) rfl rfl rfl rfl⟩

/-! ## NEON helpers -/

noncomputable abbrev u8x16 := MirTy.simd (.int .i8 false) 16 4

noncomputable abbrev u64x2 := MirTy.simd (.int .i64 false) 2 4

noncomputable abbrev neonBytes :=
  Unaligned.neonTransfer "load" .shared .i8 16 u8x16

noncomputable abbrev neonWords :=
  Unaligned.neonTransfer "load" .shared .i64 2 u64x2

noncomputable abbrev neonStore :=
  Unaligned.neonTransfer "store" .mut .i64 2 u64x2

@[expose] noncomputable def neonProgram (m : Mutability) (b : Body) :
    Program :=
  { (program m) with bodies := [b], target := .aarch64UnknownLinuxGnu }

/-- Marked bytes in front of the array, one or eight of them so that the
reference to `[u8; 16]` or `[u64; 2]` has the least alignment it needs. The
array ends with `last`, at the end of the allocation. -/
@[expose] def neonSource (words : Bool) (last : AllocByte) : Allocation :=
  { allocId := 1, alignLog2 := if words then 3 else 0, mutability := .mut
    bytes := List.replicate (if words then 8 else 1) (.init 31 (some 1)) ++
      .init 3 none :: (List.replicate 14 (.init 0 none) ++ [last]) }

@[expose] noncomputable def wordPtr : Val := .ptr ⟨some 1, 8, .isize⟩

@[expose] noncomputable def neonU64s (x y : BitVec 128) : Val :=
  .array [.scalar ⟨.i64, false, x⟩, .scalar ⟨.i64, false, y⟩]

/-- Both loads read 16 bytes up to the boundary. The first byte is the low byte
of the first lane. Marks do not matter, and they stay in caller memory. -/
theorem neon_load_boundary :
    let cm := fun words : Bool =>
      CallerMemory.mk [neonSource words (.init 7 (some 1))]
    let u8 := fun x => Val.scalar ⟨.i8, false, x⟩
    let bytes := Val.array (u8 3 :: (List.replicate 14 (u8 0) ++ [u8 7]))
    ValidEntryArgsV2 neonBytes ⟨[ptr], cm false⟩ ∧
      ValidEntryArgsV2 neonWords ⟨[wordPtr], cm true⟩ ∧
      execProgV2 (neonProgram .shared neonBytes) 20 ⟨[ptr], cm false⟩
        (fun o => o = .returned ⟨bytes, cm false⟩) ∧
      execProgV2 (neonProgram .shared neonWords) 20 ⟨[wordPtr], cm true⟩
        (fun o => o =
          .returned ⟨neonU64s 3 0x0700000000000000, cm true⟩) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The store writes the first lane first, lowest byte first. It replaces a
marked byte, and keeps the bytes in front of the array. -/
theorem neon_store_boundary :
    let q : Query :=
      ⟨[wordPtr, neonU64s 0x0807060504030201 0x100f0e0d0c0b0a09],
        ⟨[neonSource true (.init 7 (some 1))]⟩⟩
    let out : Allocation := { neonSource true .uninit with
      bytes := List.replicate 8 (.init 31 (some 1)) ++ Unaligned.plain
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] }
    ValidEntryArgsV2 neonStore q ∧
      execProgV2 (neonProgram .mut neonStore) 24 q
        (fun o => o = .returned ⟨.unit, ⟨[out]⟩⟩) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- One NEON load, from a `*const u8` or a `*const u64`. -/
@[expose] noncomputable def neonAt (body : Body) (a : Allocation) (v : Val)
    (w : IntWidth) (word : MirTy) :=
  execCoreCallOpInBodyOutcome body (entryMemoryWithCaller ⟨[a]⟩)
    (.neonLd1 word) [(.rawPtr .shared (.int w false), v)] word

/-- An uninitialized byte, a short or dead allocation, and a pointer without
an allocation are undefined, as for the other loads. The load itself needs no
alignment. -/
theorem neon_load_invalid :
    let a := neonSource false (.init 7 (some 1))
    let v := neonU64s 3 0x0700000000000000
    neonAt neonWords a ptr .i64 u64x2 =
      .ok v (entryMemoryWithCaller ⟨[a]⟩) ∧
    neonAt neonWords (neonSource false .uninit) ptr .i64 u64x2 =
      .fault .undefined ∧
    neonAt neonWords { a with bytes := a.bytes.take 16 } ptr .i64 u64x2 =
      .fault .undefined ∧
    neonAt neonWords { a with live := false } ptr .i64 u64x2 =
      .fault .undefined ∧
    neonAt neonWords a (.ptr ⟨none, 0, .isize⟩) .i64 u64x2 =
      .fault .undefined ∧
    neonAt neonWords a (.ptr ⟨some 2, 1, .isize⟩) .i64 u64x2 =
      .fault .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A competing access breaks the derivation from the array. Then a marked
byte refuses the load. The element type must fit the vector. -/
theorem neon_load_requires_array :
    let a := neonSource false (.init 7 (some 1))
    let other := Unaligned.neonTransfer "load" .shared .i64 2 u64x2
      [.assign ⟨1, []⟩ (.use (.copy ⟨1, []⟩))]
    let short := Unaligned.neonTransfer "load" .shared .i64 1 u64x2
    singleArrayAccessV2 neonWords = true ∧
    singleArrayAccessV2 other = false ∧
    singleArrayAccessV2 short = false ∧
    neonAt other a ptr .i64 u64x2 = .fault .unsupported ∧
    neonAt neonWords a ptr .i8 u64x2 = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The same bodies are refused for the x86-64 target. -/
theorem neon_requires_aarch64 :
    let x86 := { neonProgram .shared neonWords with
      target := .x86_64UnknownLinuxGnu }
    BodyStaticAdmittedV2 (neonProgram .shared neonWords) neonWords = true ∧
      BodyStaticAdmittedV2 x86 neonWords = false :=
  ⟨rfl, rfl⟩

/-- Per-body verification of the three helpers. -/
theorem neon_transfers_verified (specs : SpecsV2) :
    BodyVerifiedWithCallSafetyV2 (neonProgram .shared neonBytes)
        0 neonBytes specs ∧
      BodyVerifiedWithCallSafetyV2 (neonProgram .shared neonWords)
        0 neonWords specs ∧
      BodyVerifiedWithCallSafetyV2 (neonProgram .mut neonStore)
        0 neonStore specs :=
  ⟨Unaligned.neon_load_verified specs .bytes rfl rfl,
    Unaligned.neon_load_verified specs (.words .shared) rfl rfl,
    Unaligned.neon_store_verified specs rfl rfl⟩

end Anneal.MirWp.ArrayAccess

end
