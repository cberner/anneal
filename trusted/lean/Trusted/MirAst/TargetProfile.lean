-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra

@[expose] public section

namespace Trusted.MirAst

/-!
# Target Data-Layout Profile (`Trusted.MirAst.TargetProfile`)

Tactic-free Ring-0 target data-layout AST types used by Rust MIR
(`Trusted.MirAst.Program` / `Trusted.MirSemantics`) and downstream target
profiles. Mirrors the fields
of `rustc_abi::TargetDataLayout` (`compiler/rustc_abi/src/lib.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, identical at
`8144389c895da997dbdecaa635e41d6a50be6ffd`) that record pointer width, byte
order, ABI integer and aggregate alignments, and standard container handle
layouts:

> "pub struct TargetDataLayout {
>     pub endian: Endian,
>     pub i1_align: Align,
>     pub i8_align: Align,
>     pub i16_align: Align,
>     pub i32_align: Align,
>     pub i64_align: Align,
>     pub i128_align: Align,
>     ...
>     pub aggregate_align: Align,
>     ...
>     pub default_address_space: AddressSpace,
>     pub default_address_space_pointer_spec: PointerSpec,
>     ...
> }"

(`pointer_size()` and `pointer_align()` read from
`default_address_space_pointer_spec`.)

This module stays strictly within the pure AST layer (no operational layout or
byte-encoding rules) so it remains safe under the `Trusted.MirAst.*`
reference-evaluator boundary. Every structure carries zero field defaults so no
producer can silently inherit 64-bit little-endian assumptions, and every
function carries `noncomputable` so Lean 4 emits zero `._unsafe_rec` or
`partial` auxiliaries.

`TargetLayoutProfile` is a class, and each module of `Trusted.MirSemantics`
declares `variable [tp : TargetLayoutProfile]`. A definition there that depends
on the target's layout therefore takes the profile as a parameter, and one that
omits it does not compile, because no instance is in scope in those modules.
The last line of `Trusted.MirSemantics.Boundary` declares the default instance,
`lp64Layout`. The root claims of Profile v2 (`CrateTheoremV2`, `UnitTheoremV2`)
do not depend on it. They take the layout from the target of the program.
-/

/-- Pointer width (and `usize`/`isize` width) of a modeled target:
- `.p16`: 16-bit pointers (2 bytes; e.g., `msp430`).
- `.p32`: 32-bit pointers (4 bytes; e.g., `i686`, `wasm32`, `arm`, `thumbv6m`,
  `powerpc`).
- `.p64`: 64-bit pointers (8 bytes; e.g., `x86_64`, `aarch64`, `riscv64gc`,
  `s390x`, `powerpc64`). -/
inductive PtrWidth where
  | p16
  | p32
  | p64

/-- Byte order of multi-byte integers in memory, corresponding to
`rustc_abi::Endian` (`compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, identical at
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum Endian {
>     Little,
>     Big,
> }" -/
inductive TargetEndian where
  | little
  | big

/-- Explicit ABI alignment table (log2 bytes) mirroring
`rustc_abi::TargetDataLayout`. Captures non-natural integer alignments such as
`i686` (`i64AlignLog2 = 2`, 4-byte `i64` alignment) and `s390x` / `arm` /
`thumbv6m` / `powerpc` (`i128AlignLog2 = 3`, 8-byte `i128` alignment). -/
structure AbiAlignTable where
  i8AlignLog2        : Nat
  i16AlignLog2       : Nat
  i32AlignLog2       : Nat
  i64AlignLog2       : Nat
  i128AlignLog2      : Nat
  ptrAlignLog2       : Nat
  aggregateAlignLog2 : Nat

/-- Capture-verified `alloc::vec::Vec<T>` handle field offsets (in
pointer-sized words). A valid layout is a permutation of `{0, 1, 2}`. -/
structure VecHandleLayout where
  capWordIdx : Nat
  ptrWordIdx : Nat
  lenWordIdx : Nat

/-- Complete target data-layout profile of a compilation target
(`Trusted.MirAst.CaptureTarget.layoutProfile`), and the class through which the
definitions of `Trusted.MirSemantics` receive it.

The semantics reads `ptrWidth` and `aligns`. It does not read the other fields:
`profileV2TargetEndian` fixes the byte order, the `Vec` handle has one modeled
word order, and capture refuses a target that differs from either. -/
class TargetLayoutProfile where
  ptrWidth     : PtrWidth
  endian       : TargetEndian
  aligns       : AbiAlignTable
  vecLayout    : VecHandleLayout
  maxAlignLog2 : Nat

/-- Structural equality on `PtrWidth`. -/
noncomputable def PtrWidth.beq : PtrWidth → PtrWidth → Bool
  | .p16, .p16 => true
  | .p32, .p32 => true
  | .p64, .p64 => true
  | _,    _    => false

/-- Structural equality on `TargetEndian`. -/
noncomputable def TargetEndian.beq : TargetEndian → TargetEndian → Bool
  | .little, .little => true
  | .big,    .big    => true
  | _,       _       => false

/-- Structural equality on `AbiAlignTable`. -/
noncomputable def AbiAlignTable.beq (a b : AbiAlignTable) : Bool :=
  Nat.beq a.i8AlignLog2 b.i8AlignLog2 &&
    Nat.beq a.i16AlignLog2 b.i16AlignLog2 &&
    Nat.beq a.i32AlignLog2 b.i32AlignLog2 &&
    Nat.beq a.i64AlignLog2 b.i64AlignLog2 &&
    Nat.beq a.i128AlignLog2 b.i128AlignLog2 &&
    Nat.beq a.ptrAlignLog2 b.ptrAlignLog2 &&
    Nat.beq a.aggregateAlignLog2 b.aggregateAlignLog2

/-- Structural equality on `VecHandleLayout`. -/
noncomputable def VecHandleLayout.beq (a b : VecHandleLayout) : Bool :=
  Nat.beq a.capWordIdx b.capWordIdx &&
    Nat.beq a.ptrWordIdx b.ptrWordIdx &&
    Nat.beq a.lenWordIdx b.lenWordIdx

/-- Structural equality on `TargetLayoutProfile`. -/
noncomputable def TargetLayoutProfile.beq
    (a b : TargetLayoutProfile) : Bool :=
  PtrWidth.beq a.ptrWidth b.ptrWidth &&
    TargetEndian.beq a.endian b.endian &&
    AbiAlignTable.beq a.aligns b.aligns &&
    VecHandleLayout.beq a.vecLayout b.vecLayout &&
    Nat.beq a.maxAlignLog2 b.maxAlignLog2

/-- Pointer width in bytes (`2` on `.p16`, `4` on `.p32`, `8` on `.p64`). -/
@[reducible] noncomputable def PtrWidth.bytes : PtrWidth → Nat
  | .p16 => 2
  | .p32 => 4
  | .p64 => 8

/-- Pointer width in bits (`16` on `.p16`, `32` on `.p32`, `64` on `.p64`). -/
@[reducible] noncomputable def PtrWidth.bits : PtrWidth → Nat
  | .p16 => 16
  | .p32 => 32
  | .p64 => 64

/-- Maximum natural pointer alignment log2 (`1` on `.p16`, `2` on `.p32`, `3` on
`.p64`). -/
@[reducible] noncomputable def PtrWidth.maxAlignLog2 : PtrWidth → Nat
  | .p16 => 1
  | .p32 => 2
  | .p64 => 3

/-! The functions of a profile that the semantics uses match on `tp`. On a
known profile, `rw` and `simp` then see the number that the match gives. They
would not evaluate a projection from the class, a product, or a difference. So
a proof about a 64-bit target meets `8`, `16`, `24` and `2 ^ 63` as if they
stood in the semantics. -/

/-- Pointer size in bytes for `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.ptrBytes
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { ptrWidth := w, .. } => w.bytes

/-- Size in bytes of two pointers. -/
@[reducible] noncomputable def TargetLayoutProfile.twoPtrBytes
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { ptrWidth := .p16, .. } => 4
  | { ptrWidth := .p32, .. } => 8
  | { ptrWidth := .p64, .. } => 16

/-- Size in bytes of three pointers. -/
@[reducible] noncomputable def TargetLayoutProfile.threePtrBytes
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { ptrWidth := .p16, .. } => 6
  | { ptrWidth := .p32, .. } => 12
  | { ptrWidth := .p64, .. } => 24

/-- Pointer size in bits for `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.ptrBits
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { ptrWidth := w, .. } => w.bits

/-- `isize::MAX + 1` on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.isizeBound
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { ptrWidth := .p16, .. } => Nat.pow 2 15
  | { ptrWidth := .p32, .. } => Nat.pow 2 31
  | { ptrWidth := .p64, .. } => Nat.pow 2 63

/-- `log2` of the alignment of `i8` on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.i8AlignLog2
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { aligns := { i8AlignLog2 := a, .. }, .. } => a

/-- `log2` of the alignment of `i16` on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.i16AlignLog2
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { aligns := { i16AlignLog2 := a, .. }, .. } => a

/-- `log2` of the alignment of `i32` on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.i32AlignLog2
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { aligns := { i32AlignLog2 := a, .. }, .. } => a

/-- `log2` of the alignment of `i64` on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.i64AlignLog2
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { aligns := { i64AlignLog2 := a, .. }, .. } => a

/-- `log2` of the alignment of `i128` on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.i128AlignLog2
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { aligns := { i128AlignLog2 := a, .. }, .. } => a

/-- `log2` of the alignment of a pointer on `tp`. -/
@[reducible] noncomputable def TargetLayoutProfile.ptrAlignLog2
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { aligns := { ptrAlignLog2 := a, .. }, .. } => a

/-- Exclusive upper bound on the size in bytes of a type on `tp`, matching
`TargetDataLayout::obj_size_bound` (`compiler/rustc_abi/src/lib.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "/// Returns **exclusive** upper bound on object size in bytes, in the
> /// default data address space.
> ...
> pub fn obj_size_bound(&self) -> u64 {
>     match self.pointer_size().bits() {
>         16 => 1 << 15,
>         32 => 1 << 31,
>         64 => 1 << 61," -/
@[reducible] noncomputable def TargetLayoutProfile.objSizeBound
    (tp : TargetLayoutProfile) : Nat :=
  match tp with
  | { ptrWidth := .p16, .. } => Nat.pow 2 15
  | { ptrWidth := .p32, .. } => Nat.pow 2 31
  | { ptrWidth := .p64, .. } => Nat.pow 2 61

/-- The layout of 64-bit little-endian targets whose integers have natural
alignment, such as `x86_64-unknown-linux-gnu` and `aarch64-unknown-linux-gnu`
(`i64:64-i128:128`). -/
@[reducible] def lp64Layout : TargetLayoutProfile where
  ptrWidth := .p64
  endian := .little
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 2
    i64AlignLog2 := 3
    i128AlignLog2 := 4
    ptrAlignLog2 := 3
    aggregateAlignLog2 := 0 }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 29

/-- Well-formedness check for `AbiAlignTable` under pointer width `pw` and
maximum alignment exponent `maxAlignLog2`: alignments are bounded by natural
type sizes, non-decreasing across `i8 <= i16 <= i32 <= i64 <= i128`, and
bounded by `maxAlignLog2`. -/
noncomputable def AbiAlignTable.valid (a : AbiAlignTable)
    (pw : PtrWidth) (maxAlignLog2 : Nat) : Bool :=
  Nat.beq a.i8AlignLog2 0 &&
    Nat.ble a.i16AlignLog2 1 &&
    Nat.ble a.i32AlignLog2 2 &&
    Nat.ble a.i64AlignLog2 3 &&
    Nat.ble a.i128AlignLog2 4 &&
    Nat.ble a.i8AlignLog2 a.i16AlignLog2 &&
    Nat.ble a.i16AlignLog2 a.i32AlignLog2 &&
    Nat.ble a.i32AlignLog2 a.i64AlignLog2 &&
    Nat.ble a.i64AlignLog2 a.i128AlignLog2 &&
    Nat.ble a.ptrAlignLog2 pw.maxAlignLog2 &&
    Nat.ble a.i128AlignLog2 maxAlignLog2 &&
    Nat.ble a.ptrAlignLog2 maxAlignLog2 &&
    Nat.ble a.aggregateAlignLog2 maxAlignLog2

/-- Well-formedness check for `VecHandleLayout`: `(cap, ptr, len)` must be a
permutation of `{0, 1, 2}`. -/
noncomputable def VecHandleLayout.valid (v : VecHandleLayout) : Bool :=
  Nat.blt v.capWordIdx 3 &&
    Nat.blt v.ptrWordIdx 3 &&
    Nat.blt v.lenWordIdx 3 &&
    !Nat.beq v.capWordIdx v.ptrWordIdx &&
    !Nat.beq v.capWordIdx v.lenWordIdx &&
    !Nat.beq v.ptrWordIdx v.lenWordIdx

/-- Well-formedness check for `TargetLayoutProfile`: alignment table and `Vec`
handle layout are valid and `maxAlignLog2 <= 29` (matching Rust's `2^29`
maximum alignment ceiling in `rustc_abi::Align::MAX`). -/
noncomputable def validTargetLayoutProfile
    (tp : TargetLayoutProfile) : Bool :=
  Nat.ble tp.maxAlignLog2 29 &&
    tp.aligns.valid tp.ptrWidth tp.maxAlignLog2 &&
    tp.vecLayout.valid

end Trusted.MirAst

end
