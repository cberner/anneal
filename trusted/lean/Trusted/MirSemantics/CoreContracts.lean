-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Bitwise.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Core Library Contract Semantics (`Trusted.MirSemantics.CoreContracts`)

Operational semantics for modeled `core` operations (`CoreCallOp` additions)
aligned with pinned `rustc` (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
- `core::ops::Index` / `IndexMut` for `Range`, `RangeFrom`, and `RangeTo`
  over `usize`
- `core::num` scalar methods (`is_multiple_of`, `next_multiple_of`, `div_ceil`,
  `midpoint`,
  `checked_{add,mul,sub,shl}`, `saturating_{add,sub,mul}`, `wrapping_{shl,shr}`,
  `rotate_{left,right}`, `leading_zeros`, `count_ones`, `trailing_zeros`,
  `count_zeros`, `swap_bytes`, `reverse_bits`, `{to,from}_{le,be}`,
  `next_power_of_two`, `is_power_of_two`, `overflowing_{add,sub,mul}`) and
  `core::num::NonZero::{get, new, new_unchecked}`
- `core::cmp::{min, max}`, `core::cmp::Ord::{cmp, min, max, clamp}`, and
  `PartialEq::{eq, ne}` on `()` and `&int`
- `core::default::Default::default` on primitive integers and `bool`
- `core::slice::{is_empty, split_at, split_at_mut, get, last}` and
  `core::slice::{copy_from_slice, copy_within, as_chunks_mut}`
- `core::mem::{replace, swap}`
- `core::option::Option::{is_some, is_none, take, unwrap}`

Safe panicking traps (out-of-bounds slice and array ranges, `split_at` past
length, unequal `copy_from_slice` lengths, invalid `copy_within` bounds,
zero chunk sizes in `as_chunks` or
`as_chunks_mut`, `Option::unwrap` on `None`, and primitive integer `Ord::clamp`
with `min > max`) return `CoreCallOutcome.panicked` from
`execCoreContractOpOutcome`,
which `evalTerminatorV2` routes through `evalSingleFrameUnwindPanicV2`.
-/

/-- Fail-closed trap returned when a safe `core` arithmetic precondition panics
(distinct from `.undefined` memory UB; maps to `.unsupported` in this profile).
Used by `next_power_of_two`, `next_multiple_of`, and `div_ceil`, which remain
fail-closed traps; the slice-range, array-range, `split_at`, and
`Option::unwrap` panics instead return `CoreCallOutcome.panicked` for
`evalTerminatorV2` to dispatch via `evalSingleFrameUnwindPanicV2`.

Matches the panicking branches in `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
- `library/core/src/num/uint_macros.rs:3873-3906` (`next_power_of_two` overflow)
- `library/core/src/num/uint_macros.rs:3755-3763` (`div_ceil` by zero)
- `library/core/src/num/uint_macros.rs:3789-3794` (`next_multiple_of` by zero
  or overflow) -/
noncomputable def corePanicTrap : FaultKind := .unsupported

/-- Outcome of evaluating a `CoreCallOp` with a modeled safe panic path
(distinct from structural `.unsupported` and memory-UB `.undefined` faults),
allowing `evalTerminatorV2` to abort or unwind on safe panics while keeping
structural faults fail-closed. -/
inductive CoreCallOutcome where
  | ok (val : Val) (mem : MemoryState)
  | panicked
  | fault (k : FaultKind)

/-- Lift a contract result that has no modeled panic path into
`CoreCallOutcome`, mapping every error to `.fault`. -/
noncomputable def CoreCallOutcome.ofExcept :
    Except FaultKind (Val × MemoryState) → CoreCallOutcome
  | .ok (v, m) => .ok v m
  | .error k => .fault k

/-- Count leading zero bits across the lowest `n` bit positions of `bits`,
returning `w.bitWidth` when `bits = 0`. Mirrors `leading_zeros` in
`library/core/src/num/uint_macros.rs:153-155` and
`library/core/src/num/int_macros.rs:112-114` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn leading_zeros(self) -> u32 {
>     return intrinsics::ctlz(self as $ActualT);
> }" -/
noncomputable def leadingZerosFrom (bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 then 0
    else 1 + leadingZerosFrom bits n

/-- Count `1` bits across the lowest `n` bit positions of `bits`. Mirrors
`count_ones` in `library/core/src/num/uint_macros.rs:84-86` and
`library/core/src/num/int_macros.rs:76` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn count_ones(self) -> u32 {
>     return intrinsics::ctpop(self);
> }" -/
noncomputable def countOnesFrom (bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.land bits 1 + countOnesFrom (Nat.shiftRight bits 1) n

/-- Count trailing zero bits across the lowest `n` bit positions of `bits`,
returning `n` when all `n` low bits are `0`. Mirrors `trailing_zeros` in
`library/core/src/num/uint_macros.rs:177-179` and
`library/core/src/num/int_macros.rs:130-132` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn trailing_zeros(self) -> u32 {
>     return intrinsics::cttz(self);
> }" -/
noncomputable def trailingZerosFrom (bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if Nat.beq (Nat.land bits 1) 1 then 0
    else 1 + trailingZerosFrom (Nat.shiftRight bits 1) n

/-- Reverse the lowest `n` bits of `bits`, accumulating into `acc`. Mirrors
`reverse_bits` in `library/core/src/num/uint_macros.rs` and
`library/core/src/num/int_macros.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn reverse_bits(self) -> Self {
>     intrinsics::bitreverse(self)
> }" -/
noncomputable def reverseBitsFrom (bits acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 =>
    reverseBitsFrom (Nat.shiftRight bits 1)
      (Nat.lor (Nat.shiftLeft acc 1) (Nat.land bits 1)) n

/-- Reverse the byte order of the `w.byteSize` two's-complement bytes of
`bits`. Mirrors `swap_bytes` in `library/core/src/num/uint_macros.rs` and
`library/core/src/num/int_macros.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn swap_bytes(self) -> Self {
>     intrinsics::bswap(self)
> }" -/
noncomputable def swapBytesBits (w : IntWidth) (bits : Nat) : Nat :=
  decodeUInt .big (encodeUInt .little w.byteSize bits)

/-- Convert the `w.byteSize` two's-complement bytes of `bits` between
`targetEndian` and `requestedEndian` (identity when they match, byte-swapped
when they differ). Mirrors `{to,from}_{le,be}` in
`library/core/src/num/uint_macros.rs` and `library/core/src/num/int_macros.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def convertEndianBits (targetEndian requestedEndian : TargetEndian)
    (w : IntWidth) (bits : Nat) : Nat :=
  match targetEndian, requestedEndian with
  | .little, .little | .big, .big => bits
  | .little, .big | .big, .little => swapBytesBits w bits

/-- Compute `self.next_power_of_two()` on unsigned `w`-bit `bits`, failing
closed via `corePanicTrap` when `bits > 2^(w.bitWidth - 1)` (where `core`
overflows `one_less_than_next_power_of_two() + 1` and panics under
`#[rustc_inherit_overflow_checks]` or wraps to `0` in release). Mirrors
`library/core/src/num/uint_macros.rs:3873-3906` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn next_power_of_two(self) -> Self {
>     self.one_less_than_next_power_of_two() + 1
> }" -/
noncomputable def execNextPowerOfTwo (w : IntWidth) (bits : Nat) :
    Except FaultKind ScalarVal :=
  if Nat.blt (Nat.pow 2 (w.bitWidth - 1)) bits then
    .error corePanicTrap
  else
    let res :=
      if Nat.ble bits 1 then 1
      else
        let z := leadingZerosFrom (bits - 1) w.bitWidth
        let oneLess := Nat.shiftRight (Nat.pow 2 w.bitWidth - 1) z
        oneLess + 1
    .ok ⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩

/-- Compute `self.next_multiple_of(rhs)` on unsigned `w`-bit values, failing
closed via `corePanicTrap` when `rhs = 0` (`self % 0` panics) or when
`self + (rhs - r)` overflows `2^w.bitWidth` under
`#[rustc_inherit_overflow_checks]`. Mirrors
`library/core/src/num/uint_macros.rs:3789-3794` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn next_multiple_of(self, rhs: Self) -> Self {
>     match self % rhs {
>         0 => self,
>         r => self + (rhs - r)
>     }
> }" -/
noncomputable def execNextMultipleOf (w : IntWidth) (l r : Nat) :
    Except FaultKind ScalarVal :=
  if Nat.beq r 0 then
    .error corePanicTrap
  else
    let rem := Nat.mod l r
    let res := if Nat.beq rem 0 then l else l + (r - rem)
    if Nat.ble (Nat.pow 2 w.bitWidth) res then
      .error corePanicTrap
    else
      .ok ⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩

/-- Signed maximum representable integer at width `w` (`2^(w - 1) - 1`). -/
noncomputable def signedMaxInt (w : IntWidth) : Int :=
  HPow.hPow (2 : Int) (w.bitWidth - 1) - 1

/-- Unsigned maximum representable integer at width `w` (`2^w - 1`). -/
noncomputable def unsignedMaxInt (w : IntWidth) : Int :=
  HPow.hPow (2 : Int) w.bitWidth - 1

/-- Detect mathematical overflow past the 128-bit `BitVec 128` carrier used by
`truncateScalar`, matching `hostOverflow` in `evalArithOp`. -/
noncomputable def intHostOverflow (s : Bool) (value : Int) : Bool :=
  if s then
    decide (value < Neg.neg (HPow.hPow (2 : Int) 127)) ||
      decide (HPow.hPow (2 : Int) 127 ≤ value)
  else
    decide (value < 0) || decide (HPow.hPow (2 : Int) 128 ≤ value)

/-- Truncate mathematical integer `value` to `(w, s)`, reporting overflow when
`value` exceeds either `(w, s)` or the 128-bit host carrier. -/
noncomputable def truncateScalarWithHostOverflow (w : IntWidth) (s : Bool)
    (value : Int) : Except FaultKind (ScalarVal × Bool) :=
  match truncateScalar w s value with
  | .error k => .error k
  | .ok (sv, truncOvf) => .ok (sv, intHostOverflow s value || truncOvf)

/-- Saturate mathematical integer `value` to `(w, s)`, matching
`intrinsics::saturating_add(self, rhs)` in
`library/core/src/num/uint_macros.rs:2427-2429` and
`library/core/src/num/int_macros.rs:1959-1961` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def saturateScalar (w : IntWidth) (s : Bool) (value : Int) :
    Except FaultKind ScalarVal :=
  match truncateScalarWithHostOverflow w s value with
  | .error k => .error k
  | .ok (sv, ovf) =>
    if !ovf then
      .ok sv
    else if s then
      if decide (value < 0) then
        .ok ⟨w, true, truncateBits w (bvOfInt 128 (signedMinInt w))⟩
      else
        .ok ⟨w, true, truncateBits w (bvOfInt 128 (signedMaxInt w))⟩
    else if decide (value < 0) then
      .ok ⟨w, false, 0⟩
    else
      .ok ⟨w, false, truncateBits w (bvOfInt 128 (unsignedMaxInt w))⟩

/-- Execute a checked integer arithmetic contract (`checked_{add,mul,sub}`)
returning `Option<T>`, matching `library/core/src/num/uint_macros.rs`
(`896-901`, `1050-1055`, `1288-1289`) and `library/core/src/num/int_macros.rs`
(`591-594`, `731-734`, `871-874`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let (a, b) = self.overflowing_mul(rhs);
> if intrinsics::unlikely(b) { None } else { Some(a) }" -/
noncomputable def execCheckedArith (op : BinOp) (w : IntWidth) (s : Bool)
    (lSv rSv : ScalarVal) (m : MemoryState) :
    Except FaultKind (Val × MemoryState) :=
  let l := decodeScalar lSv
  let r := decodeScalar rSv
  let mathVal : Option Int :=
    match op with
    | .add => some (l + r)
    | .sub => some (l - r)
    | .mul => some (l * r)
    | _ => none
  match mathVal with
  | none => .error .unsupported
  | some v =>
    match truncateScalarWithHostOverflow w s v with
    | .error k => .error k
    | .ok (resSv, ovf) =>
      if ovf then .ok (.optionVal none, m)
      else .ok (.optionVal (some (.scalar resSv)), m)

/-- Execute an overflowing integer arithmetic contract
(`overflowing_{add,sub,mul}`) returning `(T, bool)`, matching
`library/core/src/num/uint_macros.rs:2955-2958,3054-3057,3177-3180` and
`library/core/src/num/int_macros.rs:2563-2566,2669-2672,2775-2778`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let (a, b) = intrinsics::mul_with_overflow(self as $ActualT,
>     rhs as $ActualT);
> (a as Self, b)" -/
noncomputable def execOverflowingArith (op : BinOp) (w : IntWidth) (s : Bool)
    (lSv rSv : ScalarVal) (m : MemoryState) :
    Except FaultKind (Val × MemoryState) :=
  let l := decodeScalar lSv
  let r := decodeScalar rSv
  let mathVal : Option Int :=
    match op with
    | .add => some (l + r)
    | .sub => some (l - r)
    | .mul => some (l * r)
    | _ => none
  match mathVal with
  | none => .error .unsupported
  | some v =>
    match truncateScalarWithHostOverflow w s v with
    | .error k => .error k
    | .ok (resSv, ovf) =>
      .ok (.tuple [.scalar resSv, .bool ovf], m)

/-- Execute `core::ops::Index` for `Range`, `RangeFrom`, or `RangeTo` on
`&[elem]` / `&mut [elem]` (`index_mut` shares the same bounds and panic
behavior), returning `CoreCallOutcome` so out-of-bounds ranges return
`.panicked`
rather than `.fault`, matching `library/core/src/slice/index.rs:435-458,567-588`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "if let Some(new_len) = usize::checked_sub(self.end, self.start)
>     && self.end <= slice.len()"
> "if self.start > slice.len() {
>     slice_index_fail(self.start, slice.len(), slice.len())
> }" -/
noncomputable def execSliceSubsliceOutcome (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (startOff endOff : Nat) : CoreCallOutcome :=
  if !(isSizedNoRefV2Ty elem || (isSharedRecord elem && Mutability.beq inMut .shared &&
      Mutability.beq reqMut .shared)) then
    .fault .unsupported
  else if Mutability.beq inMut .shared && Mutability.beq reqMut .mut then
    .fault .undefined
  else
    match refValidInMem m inMut (.slice elem) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      if !Nat.ble startOff endOff || !Nat.ble endOff len.toNat then
        .panicked
      else
        match layoutOfTyV2 elem with
        | none => .fault .unsupported
        | some lay =>
          match ptrAddInMem m lay.size p startOff with
          | .error k => .fault k
          | .ok p' => .ok (.slicePtr p' (UInt64.ofNat (endOff - startOff))) m

/-- Execute `core::ops::Index` for `Range`, `RangeFrom`, or `RangeTo` on
`&[elem; len]` / `&mut [elem; len]` (`index_mut` shares the same bounds and
panic behavior), returning `CoreCallOutcome` so out-of-bounds ranges return
`.panicked`, matching `library/core/src/array/mod.rs:383-405` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "fn index(&self, index: I) -> &Self::Output {
>     Index::index(self as &[T], index)
> }" -/
noncomputable def execArraySubsliceOutcome (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (len : Nat) (p : PtrVal)
    (startOff endOff : Nat) : CoreCallOutcome :=
  if !Nat.blt len (Nat.pow 2 tp.ptrBits) then
    .fault .unsupported
  else
    execSliceSubsliceOutcome m reqMut inMut elem p (UInt64.ofNat len)
      startOff endOff

/-- The element at `idx` in a shared slice. `last` uses saturating natural
subtraction `len - 1`, so the empty case also fails the bounds test.
`library/core/src/slice/mod.rs:281-283,572-577` and
`library/core/src/slice/index.rs:218-225` at `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:

> if let [.., last] = self { Some(last) } else { None }
> index.get(self)
> if self < slice.len() {
>     // SAFETY: `self` is checked to be in bounds.
>     unsafe { Some(slice_get_unchecked(slice, self)) }
> } else {
>     None
> } -/
noncomputable def execSliceElement (m : MemoryState) (elem inElem : MirTy)
    (p : PtrVal) (len : UInt64) (idx : Nat) (dstTy : MirTy) : CoreCallOutcome :=
  if !(isSizedNoRefV2Ty elem || isSharedRecord elem || isPathElement elem) || !MirTy.beq elem inElem ||
      !MirTy.beq dstTy (.option (.ref .shared elem)) then
    .fault .unsupported
  else
    match refValidInMem m .shared (.slice elem) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      if !Nat.blt idx len.toNat then .ok (.optionVal none) m
      else
        match layoutOfTyV2 elem with
        | none => .fault .unsupported
        | some lay =>
          match ptrAddInMem m lay.size p idx with
          | .error k => .fault k
          | .ok q => .ok (.optionVal (some (.ptr q))) m

/-- The element types of the slices that `split_at` and `split_at_mut` are
modeled on: sized data without references, arrays of integers, and owned data.
Each half keeps the elements that it covers, so splitting neither copies nor
drops an element. -/
noncomputable def sliceSplitElemV2 (elem : MirTy) : Bool :=
  (isSizedNoRefV2Ty elem ||
    match elem with
    | .array (.int _ _) _ => true
    | _ => false) ||
    isOwnedDataTyV2 elem

/-- Execute `core::slice::split_at` or `split_at_mut` returning a structured
`CoreCallOutcome`: validates `elem`, forbids `&[T]` -> `&mut [T]` upgrades,
validates the input slice in `m`, returns `.panicked` when `mid > len`, and
otherwise returns `(prefix, suffix)` where `prefix` covers `[p, p + mid*size)`
and `suffix` covers `[p + mid*size, p + len*size)` (disjoint spans whose union
equals the input span, preserving provenance on both subslices). Matches
`library/core/src/slice/mod.rs:1953-1958,1987-1992,2154-2162` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "match self.split_at_checked(mid) {
>     Some(pair) => pair,
>     None => panic!("mid > len"),
> }" -/
noncomputable def execSliceSplitAtOutcome (m : MemoryState)
    (reqMut inMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (mid : Nat) : CoreCallOutcome :=
  if !sliceSplitElemV2 elem then
    .fault .unsupported
  else if Mutability.beq inMut .shared && Mutability.beq reqMut .mut then
    .fault .undefined
  else
    match refValidInMem m inMut (.slice elem) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      if !Nat.ble mid len.toNat then
        .panicked
      else
        match layoutOfTyV2 elem with
        | none => .fault .unsupported
        | some lay =>
          match ptrAddInMem m lay.size p mid with
          | .error k => .fault k
          | .ok p' =>
            let prefixVal := Val.slicePtr p (UInt64.ofNat mid)
            let suffixVal := Val.slicePtr p' (UInt64.ofNat (len.toNat - mid))
            .ok (.tuple [prefixVal, suffixVal]) m

/-- Type-checked `CoreCallOp.sliceSplitAt` entry point returning
`CoreCallOutcome` so `evalTerminatorV2` can distinguish safe `mid > len`
panics from structural `.unsupported` and memory-UB `.undefined` faults. -/
noncomputable def execSliceSplitAtCall (m : MemoryState) (reqMut : Mutability)
    (elem : MirTy) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match args with
  | [(.ref inMut (.slice inElem), .slicePtr p len),
     (.int .isize false, .scalar midSv)] =>
    match dstTy with
    | .tuple [.ref outMut1 (.slice outE1), .ref outMut2 (.slice outE2)] =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outE1 ||
          !MirTy.beq elem outE2 || !Mutability.beq reqMut outMut1 ||
          !Mutability.beq reqMut outMut2 then
        .fault .unsupported
      else
        let mid := (truncateBits .isize midSv.bits).toNat
        execSliceSplitAtOutcome m reqMut inMut elem p len mid
    | _ => .fault .unsupported
  | _ => .fault .unsupported

/-- `ty` is `core::array::TryFromSliceError`, the error of the slice-to-array
conversions: a struct whose one field is `()`
(`library/core/src/array/mod.rs:182-183`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "#[derive(Debug, Copy, Clone)]
> pub struct TryFromSliceError(());" -/
noncomputable def isTryFromSliceErrorTyV2 : MirTy → Bool
  | .struct_ _ [.unit] => true
  | _ => false

/-- `ty` is `&[elem; len]` (shared) over sized ref-free elements, the `Ok`
payload of `<&[elem; len] as TryFrom<&[elem]>>::try_from`. -/
noncomputable def isSharedArrayRefTyV2 : MirTy → Bool
  | .ref .shared (.array elem _) => isSizedNoRefV2Ty elem
  | _ => false

/-- Element types of `as_chunks` and `as_chunks_mut`: sized ref-free data, or
an array of plain data that occupies at least one byte and has no interior
mutability, such as `[u8; 64]`. The split only offsets the data pointer by
whole elements, so an array needs nothing but its layout, whose size is the
stride of the slice (`src/type-layout.md:75,80`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "An array of `[T; N]` has a size of `size_of::<T>() * N` and the same
> alignment of `T`."
> "Slices have the same layout as the section of the array they slice."

Rust also defines the split of zero-sized arrays and of arrays with interior
mutability. The model refuses both. -/
noncomputable def sliceAsChunksElemV2 (elem : MirTy) : Bool :=
  isSizedNoRefV2Ty elem ||
    match elem, layoutOfTyV2 elem with
    | .array _ _, some lay =>
      Nat.blt 0 lay.size && isSupportedV2DataTy elem &&
        !tyContainsUnsafeCellOrAtomic elem
    | _, _ => false

/-- Common precondition of the slice-to-array operations on the shared slice
`&[elem]` with data pointer `p` and `len` elements, for the chunk type
`[elem; n]`: `elem` is an element type that the operation admits (`elemOk`;
sized ref-free data unless the operation says otherwise), the chunk type has
a Profile v2 layout of fewer than `isize::MAX + 1` bytes (the model admits no
larger chunk), and the slice reference is valid in `m` (`refValidInMem`).
Returns the element size in bytes; a structural mismatch fails with
`.unsupported` and an invalid slice with the fault of `refValidInMem`. -/
noncomputable def sliceChunkPrecheckV2 (m : MemoryState) (elem : MirTy)
    (n : Nat) (p : PtrVal) (len : UInt64)
    (elemOk : MirTy → Bool := isSizedNoRefV2Ty) : Except FaultKind Nat :=
  if !elemOk elem then
    .error .unsupported
  else
    match layoutOfTyV2 elem, layoutOfTyV2 (.array elem n) with
    | some elemLay, some chunkLay =>
      if !Nat.blt chunkLay.size isizeMaxBytes then
        .error .unsupported
      else
        match refValidInMem m .shared (.slice elem) (.slicePtr p len) with
        | .error k => .error k
        | .ok () => .ok elemLay.size
    | _, _ => .error .unsupported

/-- Execute `<[elem]>::first_chunk::<n>`, `<[elem]>::last_chunk::<n>`, or
`<[elem]>::as_chunks::<n>` (`.sliceFirstChunk`, `.sliceLastChunk`, or
`.sliceAsChunks`) on the shared slice argument, after
`sliceChunkPrecheckV2`. The returned references keep the provenance of the
slice, and `.panicked` is the safe panic of `as_chunks` when `n = 0`.
`library/core/src/slice/mod.rs:327-335,509-517,1397-1407`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

```rust
pub const fn first_chunk<const N: usize>(&self) -> Option<&[T; N]> {
    if self.len() < N {
        None
    } else {
        // SAFETY: We explicitly check for the correct number of elements,
        //   and do not let the reference outlive the slice.
        Some(unsafe { &*(self.as_ptr().cast_array()) })
    }
}
```

```rust
pub const fn last_chunk<const N: usize>(&self) -> Option<&[T; N]> {
    // FIXME(const-hack): Without const traits, we need this instead of `get`.
    let Some(index) = self.len().checked_sub(N) else { return None };
    let (_, last) = self.split_at(index);

    // SAFETY: We explicitly check for the correct number of elements,
    //   and do not let the references outlive the slice.
    Some(unsafe { &*(last.as_ptr().cast_array()) })
}
```

```rust
pub const fn as_chunks<const N: usize>(&self) -> (&[[T; N]], &[T]) {
    assert!(N != 0, "chunk size must be non-zero");
    let len_rounded_down = self.len() / N * N;
    // SAFETY: The rounded-down value is always the same or smaller than the
    // original length, and thus must be in-bounds of the slice.
    let (multiple_of_n, remainder) = unsafe { self.split_at_unchecked(len_rounded_down) };
    // SAFETY: We already panicked for zero, and ensured by construction
    // that the length of the subslice is a multiple of N.
    let array_slice = unsafe { multiple_of_n.as_chunks_unchecked() };
    (array_slice, remainder)
}
```

The destination type must be `Option<&[elem; n]>` (`.option`) for
`first_chunk` and `last_chunk`, and `(&[[elem; n]], &[elem])` for
`as_chunks`; any other operation or shape fails closed with `.unsupported`.
Only `as_chunks` admits array elements (`sliceAsChunksElemV2`). -/
noncomputable def execSliceChunkCall (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args, dstTy with
  | .sliceFirstChunk elem n, [(.ref .shared (.slice inElem), .slicePtr p len)],
      .option (.ref .shared (.array outElem outN)) =>
    if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
        !Nat.beq n outN then
      .fault .unsupported
    else
      match sliceChunkPrecheckV2 m elem n p len with
      | .error k => .fault k
      | .ok _ =>
        if Nat.blt len.toNat n then .ok (.optionVal none) m
        else .ok (.optionVal (some (.ptr p))) m
  | .sliceLastChunk elem n, [(.ref .shared (.slice inElem), .slicePtr p len)],
      .option (.ref .shared (.array outElem outN)) =>
    if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
        !Nat.beq n outN then
      .fault .unsupported
    else
      match sliceChunkPrecheckV2 m elem n p len with
      | .error k => .fault k
      | .ok elemSize =>
        if Nat.blt len.toNat n then
          .ok (.optionVal none) m
        else
          match ptrAddInMem m elemSize p (len.toNat - n) with
          | .error k => .fault k
          | .ok p' => .ok (.optionVal (some (.ptr p'))) m
  | .sliceAsChunks elem n, [(.ref .shared (.slice inElem), .slicePtr p len)],
      .tuple [.ref .shared (.slice (.array chunkElem outN)),
        .ref .shared (.slice restElem)] =>
    if !MirTy.beq elem inElem || !MirTy.beq elem chunkElem ||
        !MirTy.beq elem restElem || !Nat.beq n outN then
      .fault .unsupported
    else
      match sliceChunkPrecheckV2 m elem n p len sliceAsChunksElemV2 with
      | .error k => .fault k
      | .ok elemSize =>
        if Nat.beq n 0 then
          .panicked
        else
          let chunks := Nat.div len.toNat n
          let rounded := chunks * n
          match ptrAddInMem m elemSize p rounded with
          | .error k => .fault k
          | .ok p' =>
            .ok (.tuple [.slicePtr p (UInt64.ofNat chunks),
              .slicePtr p' (UInt64.ofNat (len.toNat - rounded))]) m
  | _, _, _ => .fault .unsupported

/-- A mutable split requires writable storage and two mutable outputs.
After checking these, reuse the shared split's layout, shape and bounds
checks. Values carry provenance and length, while the type carries
mutability. The two byte spans are disjoint because the remainder starts
at `(len / n) * n` elements. At `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`library/core/src/slice/mod.rs:1553-1563`:

```rust
assert!(N != 0, "chunk size must be non-zero");
let len_rounded_down = self.len() / N * N;
// SAFETY: The rounded-down value is always the same or smaller than the
// original length, and thus must be in-bounds of the slice.
let (multiple_of_n, remainder) = unsafe { self.split_at_mut_unchecked(len_rounded_down) };
``` -/
noncomputable def execSliceAsChunksMutCall (m : MemoryState) (elem : MirTy)
    (n : Nat) (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match args, dstTy with
  | [(.ref .mut (.slice inElem), .slicePtr p len)],
      .tuple [.ref .mut chunks, .ref .mut rest] =>
    match refValidInMem m .mut (.slice inElem) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      execSliceChunkCall m (.sliceAsChunks elem n)
        [(.ref .shared (.slice inElem), .slicePtr p len)]
        (.tuple [.ref .shared chunks, .ref .shared rest])
  | _, _ => .fault .unsupported

/-- Execute the slice-to-array conversion
`<&[elem; n] as TryFrom<&[elem]>>::try_from` (`.arrayRefTryFromSlice`) or
`<[elem; n] as TryFrom<&[elem]>>::try_from` (`.arrayTryFromSlice`) on the
shared slice argument, after `sliceChunkPrecheckV2`. Both return
`Err(TryFromSliceError(()))` (variant `1`) unless the slice has exactly `n`
elements. Then `.arrayRefTryFromSlice` returns `Ok` (variant `0`) of a
reference with the provenance of the slice, and `.arrayTryFromSlice` returns
`Ok` of the `n` elements read from the slice, where a read of bytes that do
not decode as `[elem; n]` is `.undefined`.
`library/core/src/array/mod.rs:252-262,304-311` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

```rust
impl<T, const N: usize> const TryFrom<&[T]> for [T; N]
where
    T: Copy,
{
    type Error = TryFromSliceError;

    #[inline]
    fn try_from(slice: &[T]) -> Result<[T; N], TryFromSliceError> {
        <&Self>::try_from(slice).copied()
    }
}
```

```rust
impl<'a, T, const N: usize> const TryFrom<&'a [T]> for &'a [T; N] {
    type Error = TryFromSliceError;

    #[inline]
    fn try_from(slice: &'a [T]) -> Result<&'a [T; N], TryFromSliceError> {
        slice.as_array().ok_or(TryFromSliceError(()))
    }
}
```

and `library/core/src/slice/mod.rs:851-861` (same pin):

```rust
pub const fn as_array<const N: usize>(&self) -> Option<&[T; N]> {
    if self.len() == N {
        let ptr = self.as_ptr().cast_array();

        // SAFETY: The underlying array of a slice can be reinterpreted as an actual array `[T; N]` if `N` is not greater than the slice's length.
        let me = unsafe { &*ptr };
        Some(me)
    } else {
        None
    }
}
```

The destination type must be the capture of
`Result<&[elem; n], TryFromSliceError>` or
`Result<[elem; n], TryFromSliceError>`, with
`TryFromSliceError` as `isTryFromSliceErrorTyV2` describes it, and for
`.arrayTryFromSlice` the array must be plain data (`isSupportedV2DataTy`);
any other operation or shape fails closed with `.unsupported`. -/
noncomputable def execSliceToArrayCall (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args, dstTy with
  | .arrayRefTryFromSlice elem n,
      [(.ref .shared (.slice inElem), .slicePtr p len)],
      .adtEnum _ [.struct_ _ [.ref .shared (.array okElem okN)],
        .struct_ _ [errTy]] =>
    if !MirTy.beq elem inElem || !MirTy.beq elem okElem ||
        !Nat.beq n okN || !isTryFromSliceErrorTyV2 errTy then
      .fault .unsupported
    else
      match sliceChunkPrecheckV2 m elem n p len with
      | .error k => .fault k
      | .ok _ =>
        if Nat.beq len.toNat n then .ok (.adtVal 0 (.tuple [.ptr p])) m
        else .ok (.adtVal 1 (.tuple [.tuple [.unit]])) m
  | .arrayTryFromSlice elem n,
      [(.ref .shared (.slice inElem), .slicePtr p len)],
      .adtEnum _ [.struct_ _ [.array okElem okN], .struct_ _ [errTy]] =>
    if !MirTy.beq elem inElem || !MirTy.beq elem okElem ||
        !Nat.beq n okN || !isTryFromSliceErrorTyV2 errTy ||
        !isSupportedV2DataTy (.array elem n) then
      .fault .unsupported
    else
      match sliceChunkPrecheckV2 m elem n p len with
      | .error k => .fault k
      | .ok _ =>
        if !Nat.beq len.toNat n then
          .ok (.adtVal 1 (.tuple [.tuple [.unit]])) m
        else
          let loaded :=
            match p.allocId with
            | none => decodeValV2 profileV2TargetEndian (.array elem n) []
            | some aid =>
              loadIndirectV2 m (.array elem n) ⟨aid, p.offsetBytes.toNat⟩
          match loaded with
          | .error k => .fault k
          | .ok none => .fault .undefined
          | .ok (some arr) =>
            if !checkValV2 arr (.array elem n) then .fault .undefined
            else .ok (.adtVal 0 (.tuple [arr])) m
  | _, _, _ => .fault .unsupported

/-- Execute `core::mem::replace::<ty>(dst : &mut ty, src : ty) -> ty`,
matching `library/core/src/mem/mod.rs:916,930-932` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let result = crate::intrinsics::read_via_copy(dest);
> crate::intrinsics::write_via_move(dest, src);
> result"

`ty` is plain sized data (`isSizedNoRefV2Ty`) or owned data
(`isOwnedDataTyV2`), such as a payload enum or an `Option` that owns
`Vec`/`Box` buffers; references and raw pointers inside `ty` stay
`.unsupported`. Before the overwrite, `*dest` must hold a valid `ty` at a
mutable place (`refValidInMem`), so the returned old value and every heap
buffer it owns are valid (`.undefined` otherwise), and all active spans of
`*dest` (including any owned buffers inside the replaced old value via
`nestedOwnedRefSpansV2`) and `src` (`valueAccessSpansList` over
`[.ref .mut ty, ty]`) must be pairwise disjoint so `mem::replace` cannot
alias buffers across `*dest`, `src`, and the returned old value. The caller,
`evalTerminatorV2`, checks the operands (`coreCallOperandsAdmittedV2`). -/
noncomputable def execMemReplace (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (srcVal : Val) : Except FaultKind (Val × MemoryState) :=
  if !(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) || !checkValV2 srcVal ty then
    .error .unsupported
  else if !refsValidInMem m ty srcVal then
    .error (valuesFaultV2 [] m [ty] [srcVal])
  else
    match refValidInMem m .mut ty (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match p.allocId with
        | none =>
          if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
              !Nat.beq (Nat.mod p.offsetBytes.toNat
                (Nat.pow 2 lay.alignLog2)) 0 then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian ty [] with
            | .ok (some oldVal) => .ok (oldVal, m)
            | .ok none => .error .undefined
            | .error k => .error k
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error .undefined
          | some a =>
            if !a.live || (Nat.blt 0 lay.size &&
                !Mutability.beq a.mutability .mut) then
              .error .undefined
            else
              let place : MemPlace := ⟨aid, p.offsetBytes.toNat⟩
              match loadIndirectV2 m ty place with
              | .error k => .error k
              | .ok none => .error .undefined
              | .ok (some oldVal) =>
                if !spansPairwiseDisjoint
                    (valueAccessSpansList m [.ref .mut ty, ty]
                      [.ptr p, srcVal]) then
                  .error .undefined
                else
                  match storeIndirectV2 m ty place srcVal with
                  | .error k => .error k
                  | .ok m1 => .ok (oldVal, m1)

/-- Validate and read one mutable `&mut ty` endpoint of `core::mem::swap`.
Returns `(some place, val)` for a provenance-bearing allocation and
`(none, val)` for a non-null aligned provenance-free zero-sized pointer. -/
noncomputable def loadMutSwapEndpointV2 (m : MemoryState) (ty : MirTy)
    (lay : LayoutData) (p : PtrVal) :
    Except FaultKind (Option MemPlace × Val) :=
  match p.allocId with
  | none =>
    if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
        !Nat.beq (Nat.mod p.offsetBytes.toNat
          (Nat.pow 2 lay.alignLog2)) 0 then
      .error .undefined
    else
      match decodeValV2 profileV2TargetEndian ty [] with
      | .ok (some v) => .ok (none, v)
      | .ok none => .error .undefined
      | .error k => .error k
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || (Nat.blt 0 lay.size && !Mutability.beq a.mutability .mut) then
        .error .undefined
      else
        let place : MemPlace := ⟨aid, p.offsetBytes.toNat⟩
        match loadIndirectV2 m ty place with
        | .error k => .error k
        | .ok none => .error .undefined
        | .ok (some v) => .ok (some place, v)

/-- Execute `core::mem::swap::<ty>(x : &mut ty, y : &mut ty) -> ()`, matching
`library/core/src/mem/mod.rs:785-789` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn swap<T>(x: &mut T, y: &mut T) {
>     // SAFETY: `&mut` guarantees these are typed readable and writable
>     // as well as non-overlapping.
>     unsafe { intrinsics::typed_swap_nonoverlapping(x, y) }
> }"

`ty` is plain sized data (`isSizedNoRefV2Ty`) or owned data (`isOwnedDataTyV2`),
matching `execMemReplace`; references and raw pointers inside `ty` stay
`.unsupported`. Both `&mut ty` references must be live, aligned, initialized,
and writable (with zero-sized types accepted in live `.shared` allocations and
non-null aligned dangling pointers, matching `execMemReplace`), and all active
spans across both `&mut ty` places and any nested owned heap buffers
(`valueAccessSpansList` over `[.ref .mut ty, .ref .mut ty]`) must be pairwise
disjoint so overlapping or same-location non-zero swaps and shared-buffer heap
aliasing fault with `.undefined`. -/
noncomputable def execMemSwap (m : MemoryState) (ty : MirTy)
    (p1 p2 : PtrVal) : Except FaultKind (Val × MemoryState) :=
  if !(isSizedNoRefV2Ty ty || isOwnedDataTyV2 ty) then
    .error .unsupported
  else
    match refValidInMem m .mut ty (.ptr p1),
        refValidInMem m .mut ty (.ptr p2) with
    | .error k, _ => .error k
    | _, .error k => .error k
    | .ok (), .ok () =>
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match loadMutSwapEndpointV2 m ty lay p1,
            loadMutSwapEndpointV2 m ty lay p2 with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (optPlace1, val1), .ok (optPlace2, val2) =>
          if !spansPairwiseDisjoint
              (valueAccessSpansList m [.ref .mut ty, .ref .mut ty]
                [.ptr p1, .ptr p2]) then
            .error .undefined
          else if Nat.beq lay.size 0 then
            .ok (.unit, m)
          else
            match optPlace1, optPlace2 with
            | some place1, some place2 =>
              match storeIndirectV2 m ty place1 val2 with
              | .error k => .error k
              | .ok m1 =>
                match storeIndirectV2 m1 ty place2 val1 with
                | .error k => .error k
                | .ok m2 => .ok (.unit, m2)
            | _, _ => .error .undefined

/-- `loadOptionRefV2` for an `Option` of a reference, whose layout is that of
the reference (`encodeOptionRefV2`). Any other payload fails closed. -/
noncomputable def loadOptionOfRefV2 (m : MemoryState) (reqMut : Mutability)
    (inner : MirTy) (p : PtrVal) : Except FaultKind (Option Val) :=
  let optTy := MirTy.option inner
  if !isRefHolderTyV2 optTy then
    .error .unsupported
  else
    match refValidInMem m reqMut optTy (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match loadIndirectV2 m optTy ⟨aid, p.offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok (some (.optionVal v)) => .ok v
        | .ok _ => .error .undefined

/-- Validate and read `&Option<inner>` from memory via pointer `p`
(`library/core/src/option.rs:597-606`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Fails closed unless `inner` has a
checked layout for reference-free data, a byte vector, a supported
reference holder or a pending insertion box. Validate
the option in memory before loading the active payload. -/
noncomputable def loadOptionRefV2 (m : MemoryState) (reqMut : Mutability)
    (inner : MirTy) (p : PtrVal) : Except FaultKind (Option Val) :=
  let optTy := MirTy.option inner
  if !(isSizedNoRefV2Ty inner && isOptionPayloadSupportedV2 inner) &&
      !MirTy.beq inner (.vec (.int .i8 false)) && !isPendingInsert inner then
    loadOptionOfRefV2 m reqMut inner p
  else
    match refValidInMem m reqMut optTy (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match loadIndirectV2 m optTy ⟨aid, p.offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok (some (.optionVal v)) => .ok v
        | .ok _ => .error .undefined

/-- Whether capture always represents `Option<inner>` as `MirTy.option`, so that
a payload enum of that shape (`adtOptionShapeV2`) is ill-typed. `Option<&mut T>`
is `MirTy.option` in Profile v2 captures and a payload enum in Tree Borrows
captures. -/
noncomputable def optionTyIsNativeV2 (inner : MirTy) : Bool :=
  match inner with
  | .ref _ _ => false
  | _ => (layoutOfTyV2 (.option inner)).isSome

/-- Whether the variants `vs` of a payload enum have the shape of
`Option<inner>` (`library/core/src/option.rs:597-606`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): variant 0 (`None`) without
fields and variant 1 (`Some`) with one field of type `inner`. Capture
uses this representation for layout-checked payload enums. Immediate
Option values carry their payload without a variant struct. -/
noncomputable def adtOptionShapeV2 (inner : MirTy) : List MirTy → Bool
  | [.struct_ _ [], .struct_ _ [t]] => MirTy.beq t inner
  | _ => false

/-- `get(Range<usize>)` and indexing perform the same bounds check. Only
the bounds failure becomes `None`. An invalid reference still faults. Under
Tree Borrows the option is a payload enum with a null pointer niche.
Profile v2 uses an immediate Option for the shared byte slice.
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`library/core/src/slice/index.rs:362-375`:

> if let Some(new_len) = usize::checked_sub(self.end, self.start)
>     && self.end <= slice.len()
> ...
>     unsafe { Some(&*get_offset_len_noubcheck(slice, self.start, new_len)) }
> } else {
>     None
> } -/
noncomputable def execSliceGetRange (m : MemoryState) (elem : MirTy)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match elem, args, dstTy with
  | .int .i8 false,
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len),
       (.range (.int .isize false), .range lo hi)],
      .option (.ref .shared (.slice (.int .i8 false))) =>
    match execSliceSubsliceOutcome m .shared .shared elem p len lo.toNat hi.toNat with
    | .fault k => .fault k
    | .panicked => .ok (.optionVal none) m
    | .ok v m' => .ok (.optionVal (some v)) m'
  | .int _ _,
      [(.ref .shared (.slice inner), .slicePtr p len),
       (.range (.int .isize false), .range lo hi)], .adtEnum _ vs =>
    if !MirTy.beq elem inner || !adtOptionShapeV2 (.ref .shared (.slice elem)) vs then
      .fault .unsupported
    else
      match execSliceSubsliceOutcome m .shared .shared elem p len lo.toNat hi.toNat with
      | .fault k => .fault k
      | .panicked => .ok (.adtVal 0 (.tuple [])) m
      | .ok v m' => .ok (.adtVal 1 (.tuple [v])) m'
  | _, _, _ => .fault .unsupported

/-- Tree Borrows captures an Option of a shared reference with its
rustc-checked null niche. Keep an invalid source distinct from None. -/
noncomputable def sharedItemOption (inner dstTy : MirTy)
    (result : CoreCallOutcome) : CoreCallOutcome :=
  match dstTy with
  | .adtEnum _ vs =>
    if !adtOptionShapeV2 inner vs then .fault .unsupported
    else
      match result with
      | .fault k => .fault k
      | .panicked => .panicked
      | .ok (.optionVal none) m => .ok (.adtVal 0 (.tuple [])) m
      | .ok (.optionVal (some item)) m => .ok (.adtVal 1 (.tuple [item])) m
      | .ok _ _ => .fault .unsupported
  | _ => .fault .unsupported

/-- `vs` are the variants `[Ok(ok), Err(err)]` of `Result<ok, err>`. -/
noncomputable def adtResultShapeV2 (ok err : MirTy) : List MirTy → Bool
  | [.struct_ _ [o], .struct_ _ [e]] => MirTy.beq o ok && MirTy.beq e err
  | _ => false

/-- `ty` is `?`'s residual `Result<Infallible, err>`, whose `Ok` holds `!`. -/
noncomputable def adtResultResidualV2 (err : MirTy) : MirTy → Bool
  | .adtEnum _ vs => adtResultShapeV2 .never err vs
  | _ => false

/-- `ty` is `?`'s residual `Option<Infallible>`, whose `Some` holds `!`. -/
noncomputable def adtOptionResidualV2 : MirTy → Bool
  | .adtEnum _ vs => adtOptionShapeV2 .never vs
  | _ => false

/-- `ty` is `ControlFlow<B, cont>`, with variants `[Continue(cont), Break(B)]`
(`library/core/src/ops/control_flow.rs`), for a `B` satisfying
`isResidual`. -/
noncomputable def adtControlFlowV2 (cont : MirTy) (isResidual : MirTy → Bool) :
    MirTy → Bool
  | .adtEnum _ [.struct_ _ [c], .struct_ _ [b]] =>
    MirTy.beq c cont && isResidual b
  | _ => false

/-- Validate `&ty` for a payload enum `ty` via pointer `p` and read the
variant it holds, decoding empty bytes for zero-sized payload enums behind a
non-null aligned provenance-free pointer. -/
noncomputable def loadAdtRefVariantV2 (m : MemoryState) (reqMut : Mutability)
    (ty : MirTy) (p : PtrVal) : Except FaultKind Nat :=
  match refValidInMem m reqMut ty (.ptr p) with
  | .error k => .error k
  | .ok () =>
    match p.allocId with
    | none =>
      match decodeValV2 profileV2TargetEndian ty [] with
      | .error k => .error k
      | .ok (some (.adtVal i _)) => .ok i
      | .ok _ => .error .undefined
    | some aid =>
      match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.adtVal i _)) => .ok i
      | .ok _ => .error .undefined

/-- Validate a `&&int(w, s)` reference `p` (both outer and inner indirections
via `refValidInMem`) and load the pointed-to integer scalar from `m`, matching
`core`'s forwarding `impl<A, B> PartialEq<&B> for &A`
(`library/core/src/cmp.rs:2117-2129`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "impl<A: PointeeSized, B: PointeeSized> const PartialEq<&B> for &A
> where
>     A: [const] PartialEq<B>,
> {
>     #[inline]
>     fn eq(&self, other: &&B) -> bool {
>         PartialEq::eq(*self, *other)
>     }
>     #[inline]
>     fn ne(&self, other: &&B) -> bool {
>         PartialEq::ne(*self, *other)
>     }
> }"

and primitive `impl PartialEq for $t` (`library/core/src/cmp.rs:1876-1881`,
same pin):

> "fn eq(&self, other: &Self) -> bool { *self == *other }
> fn ne(&self, other: &Self) -> bool { *self != *other }" -/
noncomputable def loadRefIntV2 (m : MemoryState) (w : IntWidth) (s : Bool)
    (p : PtrVal) : Except FaultKind Val :=
  let innerRefTy := MirTy.ref .shared (.int w s)
  match refValidInMem m .shared innerRefTy (.ptr p) with
  | .error k => .error k
  | .ok () =>
    match p.allocId with
    | none => .error .undefined
    | some outerAid =>
      match loadIndirectV2 m innerRefTy ⟨outerAid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.ptr innerP)) =>
        match innerP.allocId with
        | none => .error .undefined
        | some innerAid =>
          match loadIndirectV2 m (.int w s)
              ⟨innerAid, innerP.offsetBytes.toNat⟩ with
          | .error k => .error k
          | .ok (some (.scalar sv)) => .ok (.scalar sv)
          | .ok _ => .error .undefined
      | .ok _ => .error .undefined

/-- The extra forwarding layer of PartialEq on a borrowed pair.
After loading the slot for `&&u8`, the same two dereferences as
`loadRefIntV2` remain. See the forwarding implementation quoted there. -/
noncomputable def loadPrefixByteV2 (m : MemoryState) (p : PtrVal) :
    Except FaultKind Val :=
  let ty := MirTy.ref .shared (.ref .shared (.int .i8 false))
  match p.allocId with
  | none => .error .undefined
  | some id =>
    match loadNonemptySlotV2 m ty ⟨id, p.offsetBytes.toNat⟩ with
    | .error k => .error k
    | .ok (some (.ptr q)) => loadRefIntV2 m .i8 false q
    | _ => .error .undefined

/-- Validate and dereference a `&int(w, s)` argument of
`CoreCallOp.refIntOrdCmp` (`library/core/src/cmp.rs:2008-2012,2080`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "impl const Ord for $t {
>     #[inline]
>     fn cmp(&self, other: &Self) -> Ordering {
>         crate::intrinsics::three_way_compare(*self, *other)
>     }
> }" -/
noncomputable def loadIntRefV2 (m : MemoryState) (w : IntWidth) (s : Bool)
    (p : PtrVal) : Except FaultKind Val :=
  match p.allocId with
  | none => .error .undefined
  | some aid =>
    match loadIndirectV2 m (.int w s) ⟨aid, p.offsetBytes.toNat⟩ with
    | .error k => .error k
    | .ok (some (.scalar sv)) => .ok (.scalar sv)
    | .ok _ => .error .undefined

/-- Compare the discriminants before dereferencing the two active
pointers. "(Some(l), Some(r)) => *l == *r," and "(None, None) => true,"
are the only arms that can succeed. The forwarding impl calls
"PartialEq::eq(*self, *other)". Capture checks the forwarding and
integer impls. rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/option.rs:2438-2466 and library/core/src/cmp.rs:1446-1448,
2117-2129. For strict comparison,
"self.partial_cmp(other).is_some_and(Ordering::is_gt)" uses
"(Some(l), Some(r)) => l.partial_cmp(r)," with Some greater
than None and None equal to None. -/
noncomputable def compareWordOptionsV2 (gt : Bool) (m : MemoryState) (p q : PtrVal) :
    Except FaultKind (Val × MemoryState) :=
  let item := MirTy.ref .shared (.int .isize false)
  match loadOptionRefV2 m .shared item p, loadOptionRefV2 m .shared item q with
  | .error k, _ | _, .error k => .error k
  | .ok none, .ok none => .ok (.bool (!gt), m)
  | .ok (some _), .ok none => .ok (.bool gt, m)
  | .ok (some (.ptr a)), .ok (some (.ptr b)) =>
    match loadIntRefV2 m .isize false a, loadIntRefV2 m .isize false b with
    | .error k, _ | _, .error k => .error k
    | .ok (.scalar l), .ok (.scalar r) =>
      .ok (.bool (if gt then Nat.blt r.bits.toNat l.bits.toNat
        else Nat.beq l.bits.toNat r.bits.toNat), m)
    | _, _ => .error .unsupported
  | .ok _, .ok _ => .ok (.bool false, m)

/-- The six Ordering predicates test the signed tag against zero, e.g.
"self.as_raw() < 0" and "self.as_raw() >= 0". The values are "Less = -1",
"Equal = 0", "Greater = 1". Read the negative tag as the byte 255.
library/core/src/cmp.rs:397-415,444-539, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def orderingTestValue (op : BinOp) (o : OrderingVal) :
    Except FaultKind Bool :=
  let tag := orderingTagBits o
  match op with
  | .lt => .ok (Nat.beq tag 255)
  | .gt => .ok (Nat.beq tag 1)
  | .le => .ok (!Nat.beq tag 1)
  | .ge => .ok (!Nat.beq tag 255)
  | .eq => .ok (Nat.beq tag 0)
  | .ne => .ok (!Nat.beq tag 0)
  | _ => .error .unsupported

/-- Read a shared Ordering argument using the checked enum decoder. -/
noncomputable def orderingRefTag (m : MemoryState) (p : PtrVal) :
    Except FaultKind Nat :=
  match p.allocId with
  | none => .error .undefined
  | some aid =>
    match loadIndirectV2 m .ordering ⟨aid, p.offsetBytes.toNat⟩ with
    | .error k => .error k
    | .ok (some (.ordering o)) => .ok (orderingTagBits o)
    | .ok _ => .error .undefined

/-- The core reference impls forward "PartialOrd::le(*self, *other)" and
"Ord::cmp(*self, *other)" (library/core/src/cmp.rs:2117-2181, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1). Distinguish the wide slice from
a pointer to a two-word slot. Validate both references before use. -/
noncomputable def byteCmpSlice (m : MemoryState) (byRef : Bool)
    (arg : MirTy × Val) : Except FaultKind (PtrVal × UInt64) :=
  match byRef, arg with
  | false, (.ref .shared (.slice (.int .i8 false)), .slicePtr p n) =>
    match refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr p n) with
    | .error k => .error k
    | .ok () => .ok (p, n)
  | true, (.ref .shared (.ref .shared (.slice (.int .i8 false))), .ptr slot) =>
    let ty := MirTy.ref .shared (.slice (.int .i8 false))
    match refValidInMem m .shared ty (.ptr slot), slot.allocId with
    | .error k, _ => .error k
    | _, none => .error .undefined
    | .ok (), some aid =>
      match loadIndirectV2 m ty ⟨aid, slot.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.slicePtr p n)) => .ok (p, n)
      | .ok _ => .error .undefined
  | _, _ => .error .unsupported

/-- The equality specialization first tests "if len == other.len()" and
only then uses "compare_bytes(lhs as _, rhs as _, size) == 0". Ordering
reads the common prefix: "let len = if left.len() < right.len() { left.len()
} else { right.len() };". The u8 SliceChain methods also dispatch via
"match SliceOrd::compare(left, right)". library/core/src/slice/cmp.rs:19-27,
151-157,320-378, rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def byteCmpReadSize (op : BinOp) (l r : Nat) : Nat :=
  match op with
  | .eq | .ne => if Nat.beq l r then l else 0
  | _ => Nat.min l r

/-- Read only the prefix passed to compare_bytes. Zero-length slices may
use a dangling, aligned pointer. Reject symbolic pointer representations. -/
noncomputable def byteCmpRead (m : MemoryState) (p : PtrVal) (n : Nat) :
    Except FaultKind (List UInt8) :=
  if Nat.beq n 0 then .ok []
  else match p.allocId with
    | none => .error .undefined
    | some aid =>
      match readBytes m ⟨aid, p.offsetBytes.toNat⟩ n 0 with
      | .error k => .error k
      | .ok bs =>
        if anyByteHasProv bs then .error .unsupported
        else match initBytes? bs with
          | none => .error .undefined
          | some bytes => .ok bytes

/-- "let mut order = unsafe { compare_bytes(left, right, len) as isize };"
followed by "if order == 0 { order = diff; }" and "order.cmp(&0)".
Compare the lengths directly for the sign of their difference, including
unequal-length equality tests where the prefix read was skipped.
library/core/src/slice/cmp.rs:326-344, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def execByteCmp (m : MemoryState) (op : BinOp)
    (l r : PtrVal × UInt64) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  let n := byteCmpReadSize op l.2.toNat r.2.toNat
  match byteCmpRead m l.1 n, byteCmpRead m r.1 n with
  | .error k, _ | _, .error k => .error k
  | .ok a, .ok b =>
    let ord := match byteListCmp8 a b with
      | .lt => OrderingVal.less
      | .gt => OrderingVal.greater
      | .eq => cmpOrderingOfInt (Int.ofNat l.2.toNat) (Int.ofNat r.2.toNat)
    match op, dstTy with
    | .cmp, .ordering => .ok (.ordering ord, m)
    | _, .bool =>
      match orderingTestValue op ord with
      | .error k => .error k
      | .ok v => .ok (.bool v, m)
    | _, _ => .error .unsupported

/-- Validate a by-value payload crossing a `Try::branch` or
`FromResidual::from_residual` call boundary: embedded references and heap
handles must satisfy `refsValidInMem`, and active mutable/owned byte spans
must be pairwise disjoint. -/
noncomputable def tryPayloadValidV2 (m : MemoryState) (ty : MirTy) (v : Val) : Bool :=
  refsValidInMem m ty v && spansPairwiseDisjoint (valueAccessSpans m ty v)

/-- Validate a pointer participating in a zero-byte `copy_nonoverlapping`.
Upstream `core::ptr::copy_nonoverlapping` requires only proper alignment when
`count * size_of::<T>() = 0` and permits null pointers
(`library/core/src/ptr/mod.rs:457-461,472-473,542-545`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "`src` must be [valid] for reads of `count * size_of::<T>()` bytes or that
> number must be 0."
> "`dst` must be [valid] for writes of `count * size_of::<T>()` bytes or that
> number must be 0."
> "Note that even if the effectively copied size (`count * size_of::<T>()`) is
> `0`, the pointers must be properly aligned."

For provenance-free pointers (`allocId = none`), upstream `copy_nonoverlapping`
permits null (`offsetBytes = 0`) when the effective byte count is zero
(`library/core/src/ptr/mod.rs:457-461,530-545`,
`ub_checks::maybe_is_aligned_and_not_null(ptr, align, zero_size)`), requiring
only alignment (`offsetBytes % 2^alignLog2 == 0`, which `0` satisfies). For
provenance-bearing pointers (`allocId = some aid`), unknown or out-of-bounds
allocations fail closed with `.unsupported`, while in-bounds pointers check
alignment via zero-length `readBytes` / `writeBytes` (which skip liveness and
writability when length is `0`, matching `Memory.lean` and upstream
`core::ptr::copy_nonoverlapping`). -/
noncomputable def checkZeroByteCopyPtr (m : MemoryState) (isMut : Bool)
    (alignLog2 : Nat) (p : PtrVal) : Except FaultKind Unit :=
  match p.allocId with
  | none =>
    if !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 alignLog2)) 0 then
      .error .undefined
    else
      .ok ()
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .unsupported
    | some a =>
      if !Nat.ble p.offsetBytes.toNat a.bytes.length then
        .error .unsupported
      else if isMut then
        match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ alignLog2 [] with
        | .error k => .error k
        | .ok _ => .ok ()
      else
        match readBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 alignLog2 with
        | .error k => .error k
        | .ok _ => .ok ()

/-- Execute untyped byte-preserving `core::ptr::copy_nonoverlapping`
(and `<*const T>::copy_to_nonoverlapping`, `<*mut T>::copy_to_nonoverlapping`,
and `<*mut T>::copy_from_nonoverlapping` with swapped `src`/`dst`) copying
`count * size_of::<elem>()` bytes (`library/core/src/ptr/mod.rs:439-473`,
`530-545`, `const_ptr.rs:1247-1253`, `mut_ptr.rs:1339-1385`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Rejects total byte counts
`> isize::MAX` (`≥ isize::MAX + 1 = 2^63`), overlapping source/destination
ranges in the same allocation, provenance-free non-zero copies, misaligned or
out-of-bounds spans, and misaligned zero-byte pointers as `.undefined`
(accepting aligned provenance-free null pointers on zero-byte copies per
upstream `mod.rs:457-461,530-545`), while failing closed with
`.unsupported` on unknown or out-of-bounds provenance pointers in zero-byte
copies, preserves per-byte initialization, and fails closed with
`.error .unsupported` whenever any copied source byte carries pointer
provenance (`anyByteHasProv bytes`), preventing byte-granular pointer splicing
under CTFE `OFFSET_IS_ADDR = false`:

> "The copy is 'untyped' in the sense that data may be uninitialized or
> otherwise violate the requirements of `T`. The initialization state is
> preserved exactly."
> "The region of memory beginning at `src` with a size of
> `count * size_of::<T>()` bytes must *not* overlap with the region of memory
> beginning at `dst` with the same size."
> "Note that even if the effectively copied size (`count * size_of::<T>()`) is
> `0`, the pointers must be properly aligned." -/
noncomputable def execPtrCopyNonoverlapping (m : MemoryState) (elem : MirTy)
    (srcPtr dstPtr : PtrVal) (count : Nat) :
    Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq srcPtr.width .isize || !IntWidth.beq dstPtr.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      let totalBytes := count * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        .error .undefined
      else if Nat.beq totalBytes 0 then
        match checkZeroByteCopyPtr m false lay.alignLog2 srcPtr,
            checkZeroByteCopyPtr m true lay.alignLog2 dstPtr with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (), .ok () => .ok (.unit, m)
      else
        match srcPtr.allocId, dstPtr.allocId with
        | some sAid, some dAid =>
          let sOff := srcPtr.offsetBytes.toNat
          let dOff := dstPtr.offsetBytes.toNat
          if Nat.beq sAid dAid &&
              !(Nat.ble (sOff + totalBytes) dOff ||
                Nat.ble (dOff + totalBytes) sOff) then
            .error .undefined
          else
            match readBytes m ⟨sAid, sOff⟩ totalBytes lay.alignLog2 with
            | .error k => .error k
            | .ok bytes =>
              if anyByteHasProv bytes then
                .error .unsupported
              else
                match writeBytes m ⟨dAid, dOff⟩ lay.alignLog2 bytes with
                | .error k => .error k
                | .ok m' => .ok (.unit, m')
        | _, _ => .error .undefined

/-- Check both references before comparing lengths. Equal lengths use the
same non-overlap, alignment, provenance and memory update checks as the
underlying intrinsic. The `Copy` bound does not invoke user code.
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`library/core/src/slice/mod.rs:4321-4327,5578-5588`:

> if dest.len() != src.len() {
>     len_mismatch_fail(dest.len(), src.len());
> }
> ...
> ptr::copy_nonoverlapping(src.as_ptr(), dest.as_mut_ptr(), dest.len()); -/
noncomputable def execSliceCopyFromSlice (m : MemoryState) (elem : MirTy)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match args, dstTy with
  | [(.ref .mut (.slice dstElem), .slicePtr dst n),
     (.ref .shared (.slice srcElem), .slicePtr src k)], .unit =>
    if !isSizedNoRefV2Ty elem || !MirTy.beq dstElem elem ||
        !MirTy.beq srcElem elem then
      .fault .unsupported
    else
      match refValidInMem m .mut (.slice elem) (.slicePtr dst n),
          refValidInMem m .shared (.slice elem) (.slicePtr src k) with
      | .error e, _ | _, .error e => .fault e
      | .ok (), .ok () =>
        if !Nat.beq n.toNat k.toNat then .panicked
        else CoreCallOutcome.ofExcept
          (execPtrCopyNonoverlapping m elem src dst n.toNat)
  | _, _ => .fault .unsupported

/-- Execute untyped byte-preserving `core::ptr::copy` (and
`<*const T>::copy_to`, `<*mut T>::copy_to`, and `<*mut T>::copy_from` with
swapped `src`/`dst`), copying `count * size_of::<elem>()` bytes with `memmove`
semantics that allow overlapping source and destination regions
(`library/core/src/ptr/mod.rs:560-589,627-644`, `const_ptr.rs:1227`,
`mut_ptr.rs:1319,1359`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Reads the full source byte span
into an intermediate list before writing to destination, rejecting total byte
counts `≥ isizeMaxBytes`, provenance-free non-zero copies, misaligned or
out-of-bounds spans, dead allocations, read-only destinations, and misaligned
zero-byte pointers as `.undefined` (accepting aligned provenance-free null
pointers on zero-byte copies per `mod.rs:575-589,630-641`), while failing
closed with `.unsupported` on unknown or out-of-bounds provenance pointers in
zero-byte copies or whenever any copied source byte carries pointer provenance
(`anyByteHasProv`, preserving CTFE `OFFSET_IS_ADDR = false`):

> "Copying takes place as if the bytes were copied from `src` to a temporary
> array and then copied from the array to `dst`."
> "The copy is 'untyped' in the sense that data may be uninitialized or
> otherwise violate the requirements of `T`. The initialization state is
> preserved exactly."
> "Note that even if the effectively copied size (`count * size_of::<T>()`) is
> `0`, the pointers must be properly aligned." -/
noncomputable def execPtrCopy (m : MemoryState) (elem : MirTy)
    (srcPtr dstPtr : PtrVal) (count : Nat) :
    Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
      !IntWidth.beq srcPtr.width .isize || !IntWidth.beq dstPtr.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay =>
      let totalBytes := count * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        .error .undefined
      else if Nat.beq totalBytes 0 then
        match checkZeroByteCopyPtr m false lay.alignLog2 srcPtr,
            checkZeroByteCopyPtr m true lay.alignLog2 dstPtr with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (), .ok () => .ok (.unit, m)
      else
        match srcPtr.allocId, dstPtr.allocId with
        | some sAid, some dAid =>
          let sOff := srcPtr.offsetBytes.toNat
          let dOff := dstPtr.offsetBytes.toNat
          match readBytes m ⟨sAid, sOff⟩ totalBytes lay.alignLog2 with
          | .error k => .error k
          | .ok srcBytes =>
            if anyByteHasProv srcBytes then
              .error .unsupported
            else
              match writeBytes m ⟨dAid, dOff⟩ lay.alignLog2 srcBytes with
              | .error k => .error k
              | .ok m' => .ok (.unit, m')
        | _, _ => .error .undefined

/-- Validate `copy_within` once for the memory update and the borrow
accesses. Both pointers derive from one receiver. A bad range or destination
returns `none` (panic), even for an empty range past the end. Compute the
count only after checking the order, and compare against the space left
without adding two machine-sized indices.
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`library/core/src/slice/mod.rs:4356-4372`:

> ... = slice::range(src, ..self.len());
> let count = src_end - src_start;
> assert!(dest <= self.len() - count, "dest is out of bounds");
> ...
> let ptr = self.as_mut_ptr();
> let src_ptr = ptr.add(src_start);
> let dest_ptr = ptr.add(dest);
> ptr::copy(src_ptr, dest_ptr, count); -/
noncomputable def sliceCopyWithinRegion (m : MemoryState) (elem : MirTy)
    (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Option (PtrVal × PtrVal × Nat)) :=
  match elem, args, dstTy with
  | .int _ _,
      [(.ref .mut (.slice inner), .slicePtr p len),
       (.range (.int .isize false), .range lo hi),
       (.int .isize false, .scalar dest)], .unit =>
    if !MirTy.beq elem inner || !checkValV2 (.scalar dest) (.int .isize false) then
      .error .unsupported
    else
      match refValidInMem m .mut (.slice elem) (.slicePtr p len), layoutOfTyV2 elem with
      | .error k, _ => .error k
      | _, none => .error .unsupported
      | .ok (), some lay =>
        if !Nat.ble lo.toNat hi.toNat || !Nat.ble hi.toNat len.toNat then .ok none
        else
          let count := hi.toNat - lo.toNat
          if !Nat.ble dest.bits.toNat (len.toNat - count) then .ok none
          else
            match ptrAddInMem m lay.size p lo.toNat, ptrAddInMem m lay.size p dest.bits.toNat with
            | .error k, _ | _, .error k => .error k
            | .ok src, .ok dst => .ok (some (src, dst, count))
  | _, _, _ => .error .unsupported

/-- Execute untyped byte-preserving `core::ptr::swap` and `<*mut T>::swap`
(`library/core/src/ptr/mod.rs:1245-1331`, `mut_ptr.rs:1508-1514`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "The two pointed-to values may overlap. If the values do overlap, then the
> overlapping region of memory from `x` will be used."
> "The operation is 'untyped' in the sense that data may be uninitialized or
> otherwise violate the requirements of `T`. The initialization state is
> preserved exactly."
> "copy_nonoverlapping(x, tmp.as_mut_ptr(), 1); copy(y, x, 1);
> copy_nonoverlapping(tmp.as_ptr(), y, 1);"

Reads both `x` and `y` spans before mutating, writes `y`'s original bytes to
`x`, then writes `x`'s original bytes to `y`, matching the pinned 3-copy
implementation for disjoint, equal (`x == y`), and partially overlapping
regions. Rejects non-zero accesses through provenance-free, dead,
out-of-bounds, misaligned, or read-only pointers and misaligned zero-sized
pointers as `.undefined`, and fails closed with `.unsupported` when any
swapped byte carries pointer provenance (`anyByteHasProv`) or on unknown /
out-of-bounds provenance pointers for ZSTs. -/
noncomputable def execPtrSwap (m : MemoryState) (ty : MirTy)
    (xPtr yPtr : PtrVal) : Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy ty || !isSupportedV2PointeeTy ty ||
      !IntWidth.beq xPtr.width .isize || !IntWidth.beq yPtr.width .isize then
    .error .unsupported
  else
    match layoutOfTyV2 ty with
    | none => .error .unsupported
    | some lay =>
      if !Nat.blt lay.size isizeMaxBytes then
        .error .undefined
      else if Nat.beq lay.size 0 then
        match checkZeroByteCopyPtr m true lay.alignLog2 xPtr,
            checkZeroByteCopyPtr m true lay.alignLog2 yPtr with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok (), .ok () => .ok (.unit, m)
      else
        match xPtr.allocId, yPtr.allocId with
        | some xAid, some yAid =>
          let xOff := xPtr.offsetBytes.toNat
          let yOff := yPtr.offsetBytes.toNat
          match readBytes m ⟨xAid, xOff⟩ lay.size lay.alignLog2,
              readBytes m ⟨yAid, yOff⟩ lay.size lay.alignLog2 with
          | .error k, _ => .error k
          | _, .error k => .error k
          | .ok xBytes, .ok yBytes =>
            if anyByteHasProv xBytes || anyByteHasProv yBytes then
              .error .unsupported
            else
              match writeBytes m ⟨xAid, xOff⟩ lay.alignLog2 yBytes with
              | .error k => .error k
              | .ok m1 =>
                match writeBytes m1 ⟨yAid, yOff⟩ lay.alignLog2 xBytes with
                | .error k => .error k
                | .ok m2 => .ok (.unit, m2)
        | _, _ => .error .undefined

/-- A successful step returns the item, updated bounds and exhausted flag.
A bound is the number of values of the index type below it, so one definition
serves every index type. The strict branch ensures that the increment and
decrement stay between the bounds and so fit in the index type. The last
inclusive item sets the flag without stepping beyond a representable bound.
See rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/range.rs:899-908 ("if self.start < self.end"),
1301-1314 and 1346-1359 ("self.exhausted = true"), and
library/core/src/iter/adapters/rev.rs:51-54 ("self.iter.next_back()"). -/
noncomputable def rangeIteratorStep (inclusive reverse exhausted : Bool)
    (lo hi : Nat) : Option (Nat × Nat × Nat × Bool) :=
  if exhausted then none
  else if Nat.blt lo hi then
    if reverse then
      some (if inclusive then hi else hi - 1, lo, hi - 1, false)
    else some (lo, lo + 1, hi, false)
  else if inclusive && Nat.beq lo hi then some (lo, lo, hi, true)
  else none

noncomputable def isUsizeRange : MirTy → Bool
  | .range (.int .isize false)
  | .struct_ _ [.int .isize false, .int .isize false, .bool] => true
  | _ => false

noncomputable def isUsizeRangeIter : MirTy → Bool
  | .struct_ _ [inner] => isUsizeRange inner
  | ty => isUsizeRange ty

/-- The index type of an admitted `Range<T>` or `RangeInclusive<T>`. Capture
lowers `Range<usize>` to `.range`, and `Range<T>` for every other primitive
integer `T` and `RangeInclusive<T>` to a `.struct_` with the fields in
declaration order at the offsets of `rustc`'s layout. Both bounds must have
the same type. `Step` is also implemented for `char`, `AsciiChar`, `NonZero`,
`Ipv4Addr`, and `Ipv6Addr`, whose steps are not those of an integer type.

This goes by the fields alone, so a struct of the captured crate with the same
fields has an index type too. Capture gives the operations of a range only to
the types of `core` (`Ty::range_index` in
`trusted/rustc-capture/src/ir/types.rs`). -/
noncomputable def rangeIndexTy? : MirTy → Option (IntWidth × Bool)
  | .range (.int .isize false) => some (.isize, false)
  | .struct_ _ [.int w s, .int v t]
  | .struct_ _ [.int w s, .int v t, .bool] =>
    if IntWidth.beq w v && s == t then some (w, s) else none
  | _ => none

/-- The index type of a range or of `Rev` over a range, whose only field is
the inner iterator. -/
noncomputable def rangeIterIndexTy? : MirTy → Option (IntWidth × Bool)
  | .struct_ _ [inner] => rangeIndexTy? inner
  | ty => rangeIndexTy? ty

noncomputable def iteratorUsize (n : Nat) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- The rank of `v`: the number of values of its type below it. An unsigned
integer is its own rank. Flipping the sign bit of a signed integer adds
`2^(bits - 1)`, the magnitude of `MIN`, so `MIN` has rank 0 and the order is
unchanged. `Iterator::next` and `next_back` compare the bounds with `<` and
step by one, and both agree with `<`, `+ 1`, and `- 1` on ranks as long as the
result is representable. See rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, library/core/src/iter/range.rs: for
an unsigned type, 215 ("unsafe { start.unchecked_add(n as Self) }") and 221
("unsafe { start.unchecked_sub(n as Self) }"), and for a signed type, 199
("unsafe { start.checked_add_unsigned(n as $unsigned).unwrap_unchecked() }") and
205 ("unsafe { start.checked_sub_unsigned(n as $unsigned).unwrap_unchecked()
}"). -/
noncomputable def rangeRank (v : ScalarVal) : Nat :=
  let bits := (truncateBits v.width v.bits).toNat
  if v.signed then
    Nat.mod (bits + Nat.pow 2 (v.width.bitWidth - 1)) (Nat.pow 2 v.width.bitWidth)
  else bits

/-- The value of type `int w s` with the given rank. For a signed type,
flipping the sign bit again undoes `rangeRank`, and truncation drops the carry
out of the type. -/
noncomputable def rangeIndexAt (w : IntWidth) (s : Bool) (rank : Nat) : Val :=
  .scalar ⟨w, s,
    match s with
    | false => BitVec.ofNat 128 rank
    | true =>
      truncateBits w (BitVec.ofNat 128 (rank + Nat.pow 2 (w.bitWidth - 1)))⟩

/-- Interpret the fields of Range and RangeInclusive in declaration order.
The Rev wrapper is a struct with the inner iterator as its only field. -/
noncomputable def rangeNextValue (reverse : Bool) (v : Val) :
    Except FaultKind (Val × Val) :=
  match v with
  | .range lo hi =>
    match rangeIteratorStep false reverse false lo.toNat hi.toNat with
    | none => .ok (.optionVal none, v)
    | some (item, a, b, _) =>
      .ok (.optionVal (some (iteratorUsize item)),
        .range (UInt64.ofNat a) (UInt64.ofNat b))
  | .tuple [.scalar lo, .scalar hi, .bool done] =>
    match rangeIteratorStep true reverse done lo.bits.toNat hi.bits.toNat with
    | none => .ok (.optionVal none, v)
    | some (item, a, b, flag) =>
      .ok (.optionVal (some (iteratorUsize item)),
        .tuple [iteratorUsize a, iteratorUsize b, .bool flag])
  | _ => .error .unsupported

/-- `rangeNextValue` for the ranges that `isUsizeRange` leaves out: those over
the other integer types, whose bounds step by their ranks. -/
noncomputable def intRangeNextValue (reverse : Bool) (v : Val) :
    Except FaultKind (Val × Val) :=
  match v with
  | .tuple [.scalar lo, .scalar hi] =>
    let index := rangeIndexAt lo.width lo.signed
    match rangeIteratorStep false reverse false (rangeRank lo) (rangeRank hi) with
    | none => .ok (.optionVal none, v)
    | some (item, a, b, _) =>
      .ok (.optionVal (some (index item)), .tuple [index a, index b])
  | .tuple [.scalar lo, .scalar hi, .bool done] =>
    let index := rangeIndexAt lo.width lo.signed
    match rangeIteratorStep true reverse done (rangeRank lo) (rangeRank hi) with
    | none => .ok (.optionVal none, v)
    | some (item, a, b, flag) =>
      .ok (.optionVal (some (index item)), .tuple [index a, index b, .bool flag])
  | _ => .error .unsupported

/-- A successful range step writes only start, end (for Rev), or the
exhausted flag (for the inclusive singleton). Preserve the other field
bytes, their provenance, and any initialized padding. See rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, library/core/src/iter/range.rs:
899-908 "self.start = unsafe { Step::forward_unchecked(old, 1) };",
1301-1314 and 1346-1359 "self.exhausted = true". -/
noncomputable def storeRangeStep (m : MemoryState) (reverse : Bool)
    (ty : MirTy) (place : MemPlace) (updated : Val) : Except FaultKind MemoryState :=
  let atOff (n : Nat) : MemPlace := ⟨place.allocId, place.offset + n⟩
  match ty, updated with
  | .range (.int .isize false), .range lo hi =>
    if reverse then
      storeIndirectV2 m (.int .isize false) (atOff tp.ptrBytes) (iteratorUsize hi.toNat)
    else storeIndirectV2 m (.int .isize false) place (iteratorUsize lo.toNat)
  | .struct_ l [loTy, hiTy], .tuple [lo, hi] =>
    match l.fieldOffsets with
    | [a, b] =>
      if reverse then storeIndirectV2 m hiTy (atOff b) hi
      else storeIndirectV2 m loTy (atOff a) lo
    | _ => .error .unsupported
  | .struct_ l [loTy, hiTy, .bool], .tuple [lo, hi, .bool done] =>
    match l.fieldOffsets with
    | [a, b, flag] =>
      if done then storeIndirectV2 m .bool (atOff flag) (.bool true)
      else if reverse then storeIndirectV2 m hiTy (atOff b) hi
      else storeIndirectV2 m loTy (atOff a) lo
    | _ => .error .unsupported
  | _, _ => .error .unsupported

noncomputable def storeRangeProgress (m : MemoryState) (ty : MirTy)
    (place : MemPlace) (updated : Val) : Except FaultKind MemoryState :=
  match ty, updated with
  | .struct_ l [inner], .tuple [v] =>
    match l.fieldOffsets with
    | [off] => storeRangeStep m true inner ⟨place.allocId, place.offset + off⟩ v
    | _ => .error .unsupported
  | _, _ => storeRangeStep m false ty place updated

/-- Read and update through the actual mutable receiver, preserving the
backing allocation and its provenance. The call itself cannot unwind. -/
noncomputable def execIteratorNext (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (step : Val → Except FaultKind (Val × Val))
    (store : MemPlace → Val → Except FaultKind MemoryState) :
    Except FaultKind (Val × MemoryState) :=
  match refValidInMem m .mut ty (.ptr p), layoutOfTyV2 ty with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    match loadMutSwapEndpointV2 m ty lay p with
    | .error k => .error k
    | .ok (none, _) => .error .unsupported
    | .ok (some place, v) =>
      match step v with
      | .error k => .error k
      | .ok (.optionVal none, updated) =>
        -- Take spends one unit of a positive budget even when its
        -- source is empty. See nextBufferItem below.
        match ty, v with
        | .struct_ _ [_, .int .isize false], .tuple [_, .scalar n] =>
          if isBufferCursorV2 ty && !Nat.beq n.bits.toNat 0 then
            match store place updated with
            | .error k => .error k
            | .ok m1 => .ok (.optionVal none, m1)
          else .ok (.optionVal none, m)
        | _, _ => .ok (.optionVal none, m)
      | .ok (item, updated) =>
        match store place updated with
        | .error k => .error k
        | .ok m1 => .ok (item, m1)

noncomputable def rangeIteratorNextValue : Val → Except FaultKind (Val × Val)
  | .tuple [inner] =>
    match rangeNextValue true inner with
    | .error k => .error k
    | .ok (item, updated) => .ok (item, .tuple [updated])
  | v => rangeNextValue false v

/-- `rangeIteratorNextValue` for the ranges of `intRangeNextValue`. -/
noncomputable def intRangeIteratorNextValue : Val → Except FaultKind (Val × Val)
  | .tuple [inner] =>
    match intRangeNextValue true inner with
    | .error k => .error k
    | .ok (item, updated) => .ok (item, .tuple [updated])
  | v => intRangeNextValue false v

/-- The logical cursor is the unconsumed suffix. This is also the progress
measure for zip (two or three suffixes) and enumerate (one suffix).
ChunksExact keeps an inaccessible trailing remainder here: the cursor can
advance only by a full chunk.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1:
* library/core/src/slice/iter/macros.rs:157-190, "self.ptr = ptr.add(1);"
  (for a ZST, "len.unchecked_sub(1)" instead).
* library/core/src/slice/iter.rs:1894-1900, "self.v = rest;".
* library/core/src/iter/adapters/zip.rs:303-312, "if self.index < self.len"
  then "self.index += 1;". A nested zip of slice iterators also has
  side-effect-free indexing (lines 416-431,
  "A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT;").
  A triple advances all three cursors and returns ((a, b), c) while all
  three have items. On exhaustion no further item can be observed.
* library/core/src/iter/adapters/enumerate.rs:79-84,
  "let a = self.iter.next()?;"
  then "self.count += 1;". There are at most usize::MAX elements, and an
  enumerated ChunksExact counts chunks of at least one element each. -/
noncomputable def sliceIteratorStep (len width : Nat) : Option Nat :=
  if Nat.blt 0 width && Nat.ble width len then some (len - width) else none

/-- Return the head and disjoint tail, keeping the original provenance. -/
noncomputable def sliceIteratorTake (m : MemoryState) (elem : MirTy) (s : Val)
    (width : Nat) (chunks : Bool) : Except FaultKind (Option (Val × Val)) :=
  match s, layoutOfTyV2 elem with
  | .slicePtr p len, some lay =>
    match sliceIteratorStep len.toNat width with
    | none => .ok none
    | some remaining =>
      match ptrAddInMem m lay.size p width with
      | .error k => .error k
      | .ok tail =>
        let head := if chunks then Val.slicePtr p (UInt64.ofNat width) else Val.ptr p
        .ok (some (head, .slicePtr tail (UInt64.ofNat remaining)))
  | _, _ => .error .unsupported

/-- The item type follows the slice's mutability, including both sides of
a Zip. -/
noncomputable def sliceIteratorItem : MirTy → Option MirTy
  | .struct_ _ [.ref mu (.slice e)] => some (.ref mu e)
  | .struct_ _ [.ref .shared (.slice e), .nonZero .isize false] =>
    some (.ref .shared (.slice e))
  | .struct_ _ [.ref mu (.slice e), .int .isize false] =>
    some (.tuple [.int .isize false, .ref mu e])
  | .struct_ _ [.ref mu (.slice e), .ref nu (.slice f)]
  | .struct_ _ [.ref mu (.slice e), .ref nu (.slice f),
      .int .isize false, .int .isize false] =>
    some (.tuple [.ref mu e, .ref nu f])
  | .struct_ _ [.ref mu (.slice e), .ref nu (.slice f), .ref xi (.slice g)] =>
    some (.tuple [.tuple [.ref mu e, .ref nu f], .ref xi g])
  | .struct_ _ [.ref .shared (.slice e), .int .isize false, .unit] =>
    some (.ref .shared (.slice e))
  | .struct_ _ [.ref .shared (.slice e), .int .isize false, .int .isize false] =>
    some (.tuple [.int .isize false, .ref .shared (.slice e)])
  | _ => none

/-- The private Take contains a slice cursor and a remaining budget.
A nonzero budget decreases even if the source has no next element.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/adapters/take.rs:36-43
> if self.n != 0 {
>     self.n -= 1;
>     self.iter.next()
-/
noncomputable def nextBufferItem (m : MemoryState) (ty : MirTy) (v : Val) :
    Except FaultKind (Val × Val) :=
  match ty, v with
  | .struct_ _ [.ref .shared (.slice e), .int .isize false],
      .tuple [s, .scalar n] =>
    if !checkValV2 (.scalar n) (.int .isize false) then .error .undefined
    else if Nat.beq n.bits.toNat 0 then .ok (.optionVal none, v)
    else
      let left := iteratorUsize (n.bits.toNat - 1)
      match sliceIteratorTake m e s 1 false with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, .tuple [s, left])
      | .ok (some (x, tail)) => .ok (.optionVal (some x), .tuple [tail, left])
  | .struct_ _ [.ref .shared (.slice e)], .tuple [s] =>
    match sliceIteratorTake m e s 1 false with
    | .error k => .error k
    | .ok none => .ok (.optionVal none, v)
    | .ok (some (x, tail)) => .ok (.optionVal (some x), .tuple [tail])
  | _, _ => .error .unsupported

/-- A Take of pairs yields a shared item. The same field list for a
primitive iterator represents Enumerate and yields an index too. -/
noncomputable def cursorItemWith (buffer : MirTy → Bool) (ty : MirTy) :
    Option MirTy :=
  if buffer ty then match ty with
    | .struct_ _ [.ref .shared (.slice e)]
    | .struct_ _ [.ref .shared (.slice e), .int .isize false] =>
      some (.ref .shared e)
    | _ => none
  else sliceIteratorItem ty

/-- Shared, trusted-random-access Zip indexes both original iterators.
"if self.index < self.len" guards the unchecked access. The private
constructor sets "let len = cmp::min(a.size(), b.size());".
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/adapters/zip.rs:291-315. -/
noncomputable def pathZipAt (m : MemoryState) (e : MirTy) (i : Nat)
    (s : Val) : Except FaultKind Val :=
  match s, layoutOfTyV2 e with
  | .slicePtr p n, some l =>
    if !Nat.blt i n.toNat then .error .undefined
    else match ptrAddInMem m l.size p i with
      | .ok q => .ok (.ptr q)
      | .error k => .error k
  | _, _ => .error .unsupported

/-- Take the next item of the iterator `v : ty` that `p` points to. The check of
`p` as a `&mut` (`execIteratorNext`) has found every slice in `v` valid, except
those of scalars. `iteratorFaultV2` has the fault if one is not valid, or
overlaps the iterator or another one. -/
noncomputable def sliceNextValue (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (v : Val) : Except FaultKind (Val × Val) :=
  if !refsValidInMem m ty v || !spansPairwiseDisjoint
      (valueAccessSpansList m [.ref .mut ty, ty] [.ptr p, v]) then
    .error (iteratorFaultV2 m ty v)
  else if isBufferCursorV2 ty then nextBufferItem m ty v
  else
    match ty, v with
    | .struct_ _ [.ref _ (.slice e)], .tuple [s] =>
      match sliceIteratorTake m e s 1 false with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, v)
      | .ok (some (x, tail)) => .ok (.optionVal (some x), .tuple [tail])
    | .struct_ _ [.ref _ (.slice e), .int .isize false], .tuple [s, .scalar n] =>
      match sliceIteratorTake m e s 1 false with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, v)
      | .ok (some (x, tail)) =>
        .ok (.optionVal (some (.tuple [.scalar n, x])),
          .tuple [tail, iteratorUsize (n.bits.toNat + 1)])
    -- isPathZip checks that both references are shared. Match the
    -- arity before inspecting them so the ordinary Zip case below
    -- still reduces for arbitrary reference mutabilities.
    | .struct_ _ [.ref _ (.slice e), .ref _ (.slice _),
        .int .isize false, .int .isize false], .tuple [s, t, .scalar i, .scalar n] =>
      if !isPathZip ty then .error .unsupported
      else if !Nat.blt i.bits.toNat n.bits.toNat then .ok (.optionVal none, v)
      else
        match pathZipAt m e i.bits.toNat s, pathZipAt m e i.bits.toNat t with
        | .error k, _ | _, .error k => .error k
        | .ok a, .ok b =>
          .ok (.optionVal (some (.tuple [a, b])),
            .tuple [s, t, iteratorUsize (i.bits.toNat + 1), .scalar n])
    | .struct_ _ [.ref _ (.slice e), .ref _ (.slice f)], .tuple [s, t] =>
      match sliceIteratorTake m e s 1 false, sliceIteratorTake m f t 1 false with
      | .error k, _ | _, .error k => .error k
      | .ok none, _ | _, .ok none => .ok (.optionVal none, v)
      | .ok (some (x, a)), .ok (some (y, b)) =>
        .ok (.optionVal (some (.tuple [x, y])), .tuple [a, b])
    | .struct_ _ [.ref _ (.slice e), .ref _ (.slice f), .ref _ (.slice g)],
        .tuple [s, t, u] =>
      match sliceIteratorTake m e s 1 false, sliceIteratorTake m f t 1 false,
          sliceIteratorTake m g u 1 false with
      | .error k, _, _ | _, .error k, _ | _, _, .error k => .error k
      | .ok none, _, _ | _, .ok none, _ | _, _, .ok none => .ok (.optionVal none, v)
      | .ok (some (x, a)), .ok (some (y, b)), .ok (some (z, c)) =>
        .ok (.optionVal (some (.tuple [.tuple [x, y], z])), .tuple [a, b, c])
    | .struct_ _ [.ref .shared (.slice e), .int .isize false, .unit],
        .tuple [s, .scalar w, .unit] =>
      match sliceIteratorTake m e s w.bits.toNat true with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, v)
      | .ok (some (x, tail)) =>
        .ok (.optionVal (some x), .tuple [tail, .scalar w, .unit])
    -- Enumerate<ChunksExact>: the inner iterator splits off a whole chunk,
    -- and the counter advances by one per chunk ("Some((i, a))").
    | .struct_ _ [.ref .shared (.slice e), .int .isize false, .int .isize false],
        .tuple [s, .scalar w, .scalar n] =>
      match sliceIteratorTake m e s w.bits.toNat true with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, v)
      | .ok (some (x, tail)) =>
        .ok (.optionVal (some (.tuple [.scalar n, x])),
          .tuple [tail, .scalar w, iteratorUsize (n.bits.toNat + 1)])
    -- Windows::next yields a whole window but advances by one element.
    -- "if self.size.get() > self.v.len()" then None. Otherwise
    -- "let ret = Some(&self.v[..self.size.get()]);"
    -- "self.v = &self.v[1..];"
    -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
    -- library/core/src/slice/iter.rs:1350-1362.
    | .struct_ _ [.ref .shared (.slice (.int .isize false)), .nonZero .isize false],
        .tuple [.slicePtr start len, .scalar w] =>
      let width := w.bits.toNat
      if !checkValV2 (.scalar w) (.nonZero .isize false) then .error .undefined
      else if Nat.blt len.toNat width then .ok (.optionVal none, v)
      else
        match ptrAddInMem m tp.ptrBytes start 1 with
        | .error k => .error k
        | .ok next =>
          let tail := Val.slicePtr next (UInt64.ofNat (len.toNat - 1))
          .ok (.optionVal (some (.slicePtr start (UInt64.ofNat width))),
            .tuple [tail, .scalar w])
    | _, _ => .error .unsupported

/-- Validate each logical field at construction. Both windows and
chunks_exact panic on a zero width. See the respective arms of
`execSliceIterator` and "assert!(chunk_size != 0, ...);" in rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/slice/mod.rs:1116-1119,1243-1246. -/
noncomputable def makeSliceIterator (m : MemoryState) (dstTy : MirTy)
    (fields : List MirTy) (values : List Val) : CoreCallOutcome :=
  let v := Val.tuple values
  match dstTy with
  | .struct_ l _ =>
    if !(isSliceIteratorState dstTy || isBufferCursorV2 dstTy || isSharedRecordCursor dstTy) ||
        !MirTy.beq dstTy (.struct_ l fields) then
      .fault .unsupported
    else if !checkValV2 v dstTy || !tryPayloadValidV2 m dstTy v then
      .fault (iteratorFaultV2 m dstTy v)
    else .ok v m
  | _ => .fault .unsupported

/-- See pathZipAt. Both slices carry the original element type,
including the nominal lease id, and retain independent provenance. -/
noncomputable def makePathZip (m : MemoryState) (it dstTy elem : MirTy)
    (left right : Val) : CoreCallOutcome :=
  let view := MirTy.ref .shared (.slice elem)
  match it, left, right with
  | .struct_ _ [t], .slicePtr _ a, .slicePtr _ b =>
    if !isSharedRecordCursor it || !isPathZip dstTy || !MirTy.beq view t then
      .fault .unsupported
    else makeSliceIterator m dstTy [view, view, .int .isize false, .int .isize false]
      [left, right, iteratorUsize 0, iteratorUsize (Nat.min a.toNat b.toNat)]
  | _, _, _ => .fault .unsupported

noncomputable def execSliceIterator (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args with
  | .sliceIter, [(t, s)] => makeSliceIterator m dstTy [t] [s]
  | .sliceTake, [(it, .tuple [s]), (.int .isize false, n)] =>
    match it with
    | .struct_ _ [t] =>
      if !isBufferCursorV2 it || !isBufferCursorV2 dstTy then .fault .unsupported
      else makeSliceIterator m dstTy [t, .int .isize false] [s, n]
    | _ => .fault .unsupported
  -- "NonZero::new(size).expect(\"window size must be non-zero\")"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/slice/mod.rs:1116-1119.
  | .sliceWindows, [(.ref .shared (.slice (.int .isize false)), s),
      (.int .isize false, .scalar w)] =>
    let slice := MirTy.slice (.int .isize false)
    if !checkValV2 (.scalar w) (.int .isize false) then .fault .unsupported
    else
      match refValidInMem m .shared slice s with
      | .error k => .fault k
      | .ok () =>
        if Nat.beq w.bits.toNat 0 then .panicked
        else makeSliceIterator m dstTy [.ref .shared slice, .nonZero .isize false]
          [s, .scalar w]
  | .sliceChunksExact, [(t, s), (.int .isize false, .scalar w)] =>
    match makeSliceIterator m dstTy [t, .int .isize false, .unit] [s, .scalar w, .unit] with
    | .ok v m' => if Nat.beq w.bits.toNat 0 then .panicked else .ok v m'
    | .fault k => .fault k
    | .panicked => .panicked
  | .sliceIntoIter, [(t, v)] =>
    if !(isSliceIteratorState t || isBufferCursorV2 t || isSharedRecordCursor t ||
        isChildChainV2 true t) || !MirTy.beq t dstTy then .fault .unsupported
    else if !tryPayloadValidV2 m t v then .fault (iteratorFaultV2 m t v)
    else .ok v m
  | .sliceEnumerate, [(.struct_ l [t], .tuple [s])] =>
    if !(isSliceIteratorState (.struct_ l [t]) || isSharedRecordCursor (.struct_ l [t])) then
      .fault .unsupported
    else makeSliceIterator m dstTy [t, .int .isize false] [s, iteratorUsize 0]
  -- library/core/src/iter/adapters/enumerate.rs:24, rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1: "Enumerate { iter, count: 0 }".
  -- The count takes the place of the marker of ChunksExact.
  | .sliceEnumerate, [(.struct_ l [t, .int .isize false, .unit],
      .tuple [s, .scalar w, .unit])] =>
    if !isSliceIteratorState (.struct_ l [t, .int .isize false, .unit]) then
      .fault .unsupported
    else
      makeSliceIterator m dstTy [t, .int .isize false, .int .isize false]
        [s, .scalar w, iteratorUsize 0]
  | .sliceZip, [(.struct_ l [t], .tuple [s]), (.struct_ rLayout [u], .tuple [r])] =>
    if !isSliceIteratorState (.struct_ l [t]) || !isSliceIteratorState (.struct_ rLayout [u]) then
      .fault .unsupported
    else makeSliceIterator m dstTy [t, u] [s, r]
  | .sliceZip, [(.struct_ l [t], .tuple [s]), (.ref mu (.slice e), r)] =>
    if !(isSliceIteratorState (.struct_ l [t]) || isSharedRecordCursor (.struct_ l [t])) then
      .fault .unsupported
    else makeSliceIterator m dstTy [t, .ref mu (.slice e)] [s, r]
  | .sliceZip, [(.struct_ l [t, u], .tuple [s, r]), (.struct_ k [w], .tuple [x])] =>
    if !isSliceIteratorState (.struct_ l [t, u]) || !isSliceIteratorState (.struct_ k [w]) then
      .fault .unsupported
    else makeSliceIterator m dstTy [t, u, w] [s, r, x]
  | .sliceZip, [(.struct_ l [t, u], .tuple [s, r]), (.ref mu (.slice e), x)] =>
    if !isSliceIteratorState (.struct_ l [t, u]) then .fault .unsupported
    else makeSliceIterator m dstTy [t, u, .ref mu (.slice e)] [s, r, x]
  | .sliceNext, [(.ref .mut t, .ptr p)] =>
    match cursorItemWith isBufferCursorV2 t with
    | none => .fault .unsupported
    | some item =>
      if !(isSliceIteratorState t || isBufferCursorV2 t || isSharedRecordCursor t) ||
          !MirTy.beq dstTy (.option item) then .fault .unsupported
      else CoreCallOutcome.ofExcept
        (execIteratorNext m t p (sliceNextValue m t p) (storeIndirectV2 m t))
  | _, _ => .fault .unsupported

/-- Borrow the active range's two words inside the original allocation.
"Some(ref x) => Some(x)," and "None => None," at
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/option.rs:741-746. -/
noncomputable def borrowRangeV2 (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (dstTy : MirTy) : Except FaultKind Val :=
  let range := MirTy.range (.int .isize false)
  match ty with
  | .adtEnum _ vs =>
    if !adtOptionShapeV2 range vs || !MirTy.beq dstTy (.option (.ref .shared range)) then
      .error .unsupported
    else match loadAdtRefVariantV2 m .shared ty p with
      | .error k => .error k
      | .ok 0 => .ok (.optionVal none)
      | .ok 1 =>
        match adtVariantPayloadV2 ty 1 with
        | some (.struct_ ⟨_, _, _, [off]⟩ [_]) =>
          match ptrAddInMem m 1 p off with
          | .error k => .error k
          | .ok q =>
            match refValidInMem m .shared range (.ptr q) with
            | .error k => .error k
            | .ok () => .ok (.optionVal (some (.ptr q)))
        | _ => .error .unsupported
      | .ok _ => .error .undefined
  | _ => .error .unsupported

/-- The endpoint operations support direct tags on Bound. Check both
payloads and every tag even for Unbounded. With the logical discriminants
0, 1, 2, `adtEnumHeadWfV2` ensures the tag bits survive conversion.
Apply the same wrapping range check as `adtDecodeVariantV2`.
See CoreCallOp.rangeFullBound, rangeKeyBound and CallVia.boundMap. -/
noncomputable def endpointPayloadV2 (ty : MirTy) : Option MirTy :=
  match ty with
  | .adtEnum l _ =>
    let direct := match l.encoding with | .direct => true | _ => false
    let valid := inWrappingRangeV2 l.tagValidStart l.tagValidEnd
    if direct && (layoutOfTyV2 ty).isSome && l.discriminants.all valid then
      boundPayload ty
    else none
  | _ => none

/-- Half-open ranges borrow the field slot, even for a slice key.
Use rustc's offset for that field. See CoreCallOp.rangeKeyBound. -/
noncomputable def rangeKeyBoundV2 (m : MemoryState) (ty : MirTy)
    (p : PtrVal) (upper : Bool) (dstTy : MirTy) : Except FaultKind Val :=
  match ty, endpointPayloadV2 dstTy with
  | .struct_ l [a, b], some (.ref .shared k) =>
    if !MirTy.beq a k || !MirTy.beq b k || !isBoundKeyRef (.ref .shared k) then
      .error .unsupported
    else match l.fieldOffsets with
      | [start, stop] =>
        match refValidInMem m .shared ty (.ptr p) with
        | .error e => .error e
        | .ok () =>
          match ptrAddInMem m 1 p (if upper then stop else start) with
          | .error e => .error e
          | .ok q =>
            match refValidInMem m .shared k (.ptr q) with
            | .error e => .error e
            | .ok () => .ok (.adtVal (if upper then 1 else 0) (.tuple [.ptr q]))
      | _ => .error .unsupported
  | _, _ => .error .unsupported

/-- Bound::as_ref maps "Included(ref x) => Included(x)," and
"Excluded(ref x) => Excluded(x),". Both borrow the field within self,
even when the field is itself a reference. "Unbounded => Unbounded,"
needs no field. Use the active variant's actual layout so a niche tag
never implies a fixed offset for the payload.
library/core/src/ops/range.rs:704-715, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def borrowBoundV2 (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (dstTy : MirTy) : Except FaultKind Val :=
  match boundPayload ty, endpointPayloadV2 dstTy with
  | some x, some (.ref .shared y) =>
    if !isBoundInput x || !MirTy.beq x y then .error .unsupported
    else match loadAdtRefVariantV2 m .shared ty p with
      | .error k => .error k
      | .ok 2 => .ok (.adtVal 2 (.tuple []))
      | .ok i =>
        match adtVariantPayloadV2 ty i with
        | some (.struct_ l [_]) =>
          match l.fieldOffsets with
          | [off] =>
            match ptrAddInMem m 1 p off with
            | .error k => .error k
            | .ok q =>
              match refValidInMem m .shared x (.ptr q) with
              | .error k => .error k
              | .ok () => .ok (.adtVal i (.tuple [.ptr q]))
          | _ => .error .unsupported
        | _ => .error .unsupported
  | _, _ => .error .unsupported

/-- Execute `CoreCallOp` contract calls added for `core` scalars, slices,
`mem::replace`, `Range`, `Option`, `Default`, and `PartialEq` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Existing Profile v2 slice and raw
pointer ops are handled in `execCoreCallOp` and wrapped via
`execCoreCallWithMemOutcome`.

Upstream implementations for non-helper arms:
- `<[T]>::is_empty` (`library/core/src/slice/mod.rs:136-138`):
  `self.len() == 0`
- `core::ptr::write_unaligned` / `<*mut T>::write_unaligned`
  (`library/core/src/ptr/mod.rs:18-20,1952-1957,2014-2023`,
  `mut_ptr.rs:1473-1479`): writes encoded bytes with alignment requirement `0`
  (`align = 1`), requiring a non-null pointer even for ZSTs and failing closed
  with `.unsupported` on ZST writes through unknown or out-of-bounds
  provenance pointers (`"A [null] pointer is *never* valid for reads/writes"`,
  `"`dst` must be [valid] for writes"`).
- `core::ptr::copy_nonoverlapping` / `<*{const,mut} T>::copy_to_nonoverlapping`
  / `<*mut T>::copy_from_nonoverlapping` (`execPtrCopyNonoverlapping`,
  `library/core/src/ptr/mod.rs:439-473,530-545`, `const_ptr.rs:1247-1253`,
  `mut_ptr.rs:1339-1385`).
- `core::ptr::write` / `<*mut T>::write`
  (`library/core/src/ptr/mod.rs:41-44,1839-1850,1910-1935`,
  `mut_ptr.rs:1413-1419`): writes encoded bytes with alignment requirement
  `lay.alignLog2` without reading or dropping the old value; for ZSTs,
  requires proper alignment via `checkZeroByteCopyPtr` (allowing aligned null
  pointers per `mod.rs:41,1843,1848,1931`).
- `core::ptr::copy` / `<*{const,mut} T>::copy_to` / `<*mut T>::copy_from`
  (`execPtrCopy`, `library/core/src/ptr/mod.rs:560-589,627-644`,
  `const_ptr.rs:1227`, `mut_ptr.rs:1319,1359`).
- `core::ptr::swap` / `<*mut T>::swap` (`execPtrSwap`,
  `library/core/src/ptr/mod.rs:1245-1331`, `mut_ptr.rs:1508-1514`).
- `<uint>::is_multiple_of` (`library/core/src/num/uint_macros.rs:3840-3845`):
  `match rhs { 0 => self == 0, _ => self % rhs == 0 }`
- Unsigned `midpoint` in `library/core/src/num/mod.rs` uses
  `((self as $WideT + rhs as $WideT) / 2) as $SelfT` for smaller types and
  `((self ^ rhs) >> 1) + (self & rhs)` for `u128`. These agree since
  the exact sum counts common bits twice and differing bits once.
  https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/mod.rs#L129-L155
  https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/mod.rs#L190-L212
- `<uint>::div_ceil` (`library/core/src/num/uint_macros.rs:3755-3763`):
  `if rhs == 0` panics (`corePanicTrap`); otherwise
  `let d := l / r; if l % r > 0 then d + 1 else d`
- `checked_shl` (`library/core/src/num/uint_macros.rs:1975-1983`,
  `int_macros.rs:1412-1420`):
  `if rhs < Self::BITS then Some(self.unchecked_shl(rhs)) else None`
- `wrapping_{shl,shr}` (`library/core/src/num/uint_macros.rs:2836,2880` and
  `int_macros.rs:2400,2437`): `self.unchecked_shl(rhs & (Self::BITS - 1))`
  (equivalent to `rhs % BITS` for power-of-2 integer widths)
- `rotate_{left,right}` (`library/core/src/num/uint_macros.rs:472-474,501-503`
  and `int_macros.rs:382-384,410-412`): bitwise rotation of the `Self::BITS`
  two's-complement representation by `n % Self::BITS` bits
- `<uint>::is_power_of_two` (`library/core/src/num/uint_macros.rs:3859-3861`):
  `pub const fn is_power_of_two(self) -> bool { self.count_ones() == 1 }`
- `NonZero::new` (`library/core/src/num/nonzero.rs:404-408`):
  `pub const fn new(n: T) -> Option<Self> { unsafe {`
  `intrinsics::transmute_unchecked(n) } }` (returns `None` when `n == 0` and
  `Some(NonZero(n))` otherwise)
- `NonZero::new_unchecked` (`library/core/src/num/nonzero.rs:421-436`):
  `match Self::new(n) { Some(n) => n, None => {`
  `ub_checks::assert_unsafe_precondition!(check_language_ub, ..., () => false);`
  `intrinsics::unreachable() } }` (immediate language UB `.undefined` on `0`)
- `NonZero::get` (`library/core/src/num/nonzero.rs:483-503`):
  `pub const fn get(self) -> T { unsafe { intrinsics::transmute_unchecked(self) } }`
  (returns the underlying non-zero primitive; an invalid zero value faults
  `.undefined`)
- `Ord::min` (`library/core/src/cmp.rs:1073-1078`):
  `if other < self { other } else { self }` (returns `self` on equal values)
- `Ord::max` (`library/core/src/cmp.rs:1034-1039`):
  `if other < self { self } else { other }` (returns `other` on equal values)
- `Option::{is_some, is_none}` (`library/core/src/option.rs:632-634,681-683`):
  `matches!(*self, Some(_))` and `!self.is_some()`
- `Option::take` (`library/core/src/option.rs:1900-1903`):
  `mem::replace(self, None)`
- `<T as Default>::default` (`library/core/src/default.rs:165,169-181`):
  `default_impl! { bool, false, ... }`, `default_impl! { usize..i128, 0, ... }`
- `<() as PartialEq>::{eq, ne}` (`library/core/src/cmp.rs:1887-1896`):
  `fn eq(&self, _other: &()) -> bool { true }` and
  `fn ne(&self, _other: &()) -> bool { false }`, after validating both `&()`
  references via `refValidInMem` (`src/behavior-considered-undefined.md:44-45`,
  `rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`).

This covers the operations without a modeled panic path;
`execCoreContractOpOutcome` dispatches the slice-range, `split_at`, and
`Option::unwrap` operations, which can panic. -/
noncomputable def execCoreContractOpInfallible (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  match op, args with
  | .borrowKey, [(.ref .shared k, .ptr p)] =>
    if !isBoundKeyRef dstTy || !MirTy.beq dstTy (.ref .shared k) then .error .unsupported
    else match refValidInMem m .shared k (.ptr p) with
      | .error e => .error e
      | .ok () => .ok (.ptr p, m)
  | .rangeFullBound, [(.ref .shared (.struct_ l []), .ptr p)] =>
    match endpointPayloadV2 dstTy with
    | some k =>
      if !Nat.beq l.size 0 || !Nat.beq l.alignLog2 0 || !l.fieldOffsets.isEmpty ||
          !isBoundKeyRef k then .error .unsupported
      else match refValidInMem m .shared (.struct_ l []) (.ptr p) with
        | .error e => .error e
        | .ok () => .ok (.adtVal 2 (.tuple []), m)
    | none => .error .unsupported
  | .rangeKeyBound upper, [(.ref .shared ty, .ptr p)] =>
    match rangeKeyBoundV2 m ty p upper dstTy with
    | .error e => .error e
    | .ok v => .ok (v, m)
  | .boundAsRef, [(.ref .shared ty, .ptr p)] =>
    match borrowBoundV2 m ty p dstTy with
    | .error k => .error k
    | .ok v => .ok (v, m)
  | .rangeInclusiveNew, [(loTy, lo), (hiTy, hi)] =>
    match dstTy with
    | .struct_ _ [a, b, .bool] =>
      if (rangeIndexTy? dstTy).isSome && MirTy.beq a loTy && MirTy.beq b hiTy then
        .ok (.tuple [lo, hi, .bool false], m)
      else .error .unsupported
    | _ => .error .unsupported
  | .rangeRev, [(ty, v)] =>
    match dstTy with
    | .struct_ _ [inner] =>
      if (rangeIndexTy? ty).isSome && MirTy.beq ty inner then .ok (.tuple [v], m)
      else .error .unsupported
    | _ => .error .unsupported
  -- The constructor is the authenticated Some item. Preserve the
  -- error. "Ok(t) => Ok(op(t))," and "Err(e) => Err(e)," in
  -- library/core/src/result.rs:831-839 at rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .resultMapSome, [(src, v)] =>
    match src, dstTy with
    | .adtEnum _ [.struct_ _ [leaf], .struct_ _ [err]],
        .adtEnum _ [.struct_ _ [.adtEnum _ vs], .struct_ _ [e]] =>
      if !isOwnedDataTyV2 src || !isLeafCursor leaf || !MirTy.beq e err ||
          !adtOptionShapeV2 leaf vs || (layoutOfTyV2 dstTy).isNone then .error .unsupported
      else if !checkValV2 v src then .error .undefined
      else match v with
        | .adtVal 0 (.tuple [x]) =>
          if !tryPayloadValidV2 m leaf x then .error (refFaultV2 m leaf x)
          else .ok (.adtVal 0 (.tuple [.adtVal 1 (.tuple [x])]), m)
        | .adtVal 1 (.tuple [x]) =>
          if !tryPayloadValidV2 m err x then .error (refFaultV2 m err x)
          else .ok (v, m)
        | _ => .error .undefined
    | _, _ => .error .unsupported
  -- "if self { Some(t) } else { None }". Arguments are eager.
  -- Restrict t to a scalar, which has no destructor on the false arm.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/bool.rs:36-38.
  | .boolThenSome, [(.bool, .bool b), (.int .isize false, v)] =>
    if !MirTy.beq dstTy (.option (.int .isize false)) then .error .unsupported
    else if !checkValV2 v (.int .isize false) then .error .undefined
    else .ok (.optionVal (if b then some v else none), m)
  | .rangeIntoIter, [(ty, v)] =>
    if (rangeIterIndexTy? ty).isSome && MirTy.beq ty dstTy then .ok (v, m)
    else .error .unsupported
  -- Derived Clone copies the two usize fields. ExactSizeIterator::len
  -- takes "let (lower, upper) = self.size_hint();" and returns lower.
  -- Range::size_hint uses "Step::steps_between(&self.start, &self.end)"
  -- for increasing bounds, "(0, Some(0))" otherwise. Nat subtraction
  -- saturates in exactly the latter case.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/ops/range.rs:77-89 ("#[derive_const(Clone,"),
  -- iter/traits/exact_size.rs:116-124 and iter/range.rs:989-995.
  -- ExactSizeIterator for &mut I forwards "(**self).len()".
  -- Read the reference slot and then the two bounds, without consuming
  -- the original reference or changing the cursor (exact_size.rs:154-157
  -- at rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1).
  | .rangeLen, [(.ref .shared (.ref .mut (.range (.int .isize false))), .ptr slot)] =>
    let r := MirTy.range (.int .isize false)
    match refValidInMem m .shared (.ref .mut r) (.ptr slot), slot.allocId with
    | .error k, _ => .error k
    | _, none => .error .undefined
    | .ok (), some aid =>
      match loadIndirectV2 m (.ref .mut r) ⟨aid, slot.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.ptr p)) =>
        match p.allocId, dstTy with
        | some bid, .int .isize false =>
          match loadIndirectV2 m r ⟨bid, p.offsetBytes.toNat⟩ with
          | .error k => .error k
          | .ok (some (.range lo hi)) => .ok (iteratorUsize (hi.toNat - lo.toNat), m)
          | _ => .error .undefined
        | _, _ => .error .unsupported
      | _ => .error .undefined
  | .rangeIsEmpty, [(.ref .shared (.range (.int .isize false)), .ptr p)]
  | .rangeLen, [(.ref .shared (.range (.int .isize false)), .ptr p)]
  | .rangeClone, [(.ref .shared (.range (.int .isize false)), .ptr p)] =>
    let ty := MirTy.range (.int .isize false)
    match refValidInMem m .shared ty (.ptr p), p.allocId with
    | .error k, _ => .error k
    | _, none => .error .undefined
    | .ok (), some aid =>
      match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.range lo hi)) =>
        match op, dstTy with
        | .rangeLen, .int .isize false => .ok (iteratorUsize (hi.toNat - lo.toNat), m)
        -- "!(self.start < self.end)" in library/core/src/ops/range.rs:151-156,
        -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        | .rangeIsEmpty, .bool => .ok (.bool (!Nat.blt lo.toNat hi.toNat), m)
        | .rangeClone, .range (.int .isize false) => .ok (.range lo hi, m)
        | _, _ => .error .unsupported
      | .ok _ => .error .undefined
  -- This step reads the whole range, and `core` reads only `exhausted` if it is
  -- set. That changes no verdict: a `&mut` to a range without values for its
  -- bounds is undefined behavior where it is made (`refValidInMem`).
  | .rangeNext, [(.ref .mut ty, .ptr p)] =>
    if isUsizeRangeIter ty && MirTy.beq dstTy (.option (.int .isize false)) then
      execIteratorNext m ty p rangeIteratorNextValue (storeRangeProgress m ty)
    else
      match rangeIterIndexTy? ty with
      | some (w, s) =>
        if MirTy.beq dstTy (.option (.int w s)) then
          execIteratorNext m ty p intRangeIteratorNextValue (storeRangeProgress m ty)
        else .error .unsupported
      | none => .error .unsupported
  | .sliceIsEmpty elem, [(.ref reqMut (.slice inElem), .slicePtr p len)] =>
    if !MirTy.beq elem inElem || !MirTy.beq dstTy .bool ||
        !isSizedNoRefV2Ty elem then
      .error .unsupported
    else
      match refValidInMem m reqMut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.bool (Nat.beq len.toNat 0), m)
  | .numIsMultipleOf w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      let l := (truncateBits w lSv.bits).toNat
      let r := (truncateBits w rSv.bits).toNat
      if Nat.beq r 0 then .ok (.bool (Nat.beq l 0), m)
      else .ok (.bool (Nat.beq (Nat.mod l r) 0), m)
  | .numNextMultipleOf w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      let l := (truncateBits w lSv.bits).toNat
      let r := (truncateBits w rSv.bits).toNat
      match execNextMultipleOf w l r with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numMidpoint w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        lSv.signed || rSv.signed || !lSv.wf || !rSv.wf ||
        !IntWidth.beq w lSv.width || !IntWidth.beq w rSv.width ||
        !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      -- The exact average fits the input width. Widen before adding,
      -- even for u128 where the sum may need 129 bits.
      let mid := Nat.div (lSv.bits.toNat + rSv.bits.toNat) 2
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 mid⟩, m)
  | .numDivCeil w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if s || ls || rs || !IntWidth.beq w lw || !IntWidth.beq w rw ||
        !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      let l := (truncateBits w lSv.bits).toNat
      let r := (truncateBits w rSv.bits).toNat
      if Nat.beq r 0 then
        .error corePanicTrap
      else
        let d := Nat.div l r
        let res := if Nat.blt 0 (Nat.mod l r) then d + 1 else d
        .ok (.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128 res)⟩, m)
  | .numCheckedAdd w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      execCheckedArith .add w s lSv rSv m
  | .numCheckedMul w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      execCheckedArith .mul w s lSv rSv m
  | .numCheckedSub w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      execCheckedArith .sub w s lSv rSv m
  | .numCheckedShl w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.option (.int w s)) then
      .error .unsupported
    else
      let amt := (truncateBits .i32 rSv.bits).toNat
      if !Nat.blt amt w.bitWidth then
        .ok (.optionVal none, m)
      else
        match evalShiftOp .shl w s (decodeScalar lSv) (Int.ofNat amt) with
        | .error k => .error k
        | .ok res => .ok (.optionVal (some res), m)
  | .numSaturatingAdd w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match saturateScalar w s (decodeScalar lSv + decodeScalar rSv) with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numSaturatingSub w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match saturateScalar w s (decodeScalar lSv - decodeScalar rSv) with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numSaturatingMul w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match saturateScalar w s (decodeScalar lSv * decodeScalar rSv) with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numWrappingShl w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      match evalShiftOp .shl w s (decodeScalar lSv) (Int.ofNat amt) with
      | .error k => .error k
      | .ok res => .ok (res, m)
  | .numWrappingShr w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      match evalShiftOp .shr w s (decodeScalar lSv) (Int.ofNat amt) with
      | .error k => .error k
      | .ok res => .ok (res, m)
  | .numRotateLeft w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      let rot :=
        if Nat.beq amt 0 then bits
        else Nat.lor (Nat.shiftLeft bits amt)
          (Nat.shiftRight bits (w.bitWidth - amt))
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 rot)⟩, m)
  | .numRotateRight w s,
      [(.int lw ls, .scalar lSv), (.int .i32 false, .scalar rSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let amt := Nat.mod (truncateBits .i32 rSv.bits).toNat w.bitWidth
      let rot :=
        if Nat.beq amt 0 then bits
        else Nat.lor (Nat.shiftRight bits amt)
          (Nat.shiftLeft bits (w.bitWidth - amt))
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 rot)⟩, m)
  | .numLeadingZeros w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := leadingZerosFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numCountOnes w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := countOnesFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numTrailingZeros w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := trailingZerosFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numCountZeros w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.int .i32 false) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let count := w.bitWidth - countOnesFrom bits w.bitWidth
      .ok (.scalar ⟨.i32, false, truncateBits .i32 (BitVec.ofNat 128 count)⟩, m)
  | .numSwapBytes w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let swapped := swapBytesBits w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 swapped)⟩, m)
  | .numReverseBits w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let rev := reverseBitsFrom bits 0 w.bitWidth
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 rev)⟩, m)
  | .numToLe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .little w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numFromLe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .little w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numToBe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .big w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numFromBe w s, [(.int lw ls, .scalar lSv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      let conv := convertEndianBits profileV2TargetEndian .big w bits
      .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 conv)⟩, m)
  | .numNextPowerOfTwo w s, [(.int lw ls, .scalar lSv)] =>
    if s || ls || !IntWidth.beq w lw || !MirTy.beq dstTy (.int w false) then
      .error .unsupported
    else
      match execNextPowerOfTwo w (truncateBits w lSv.bits).toNat with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m)
  | .numIsPowerOfTwo w, [(.int lw ls, .scalar lSv)] =>
    if ls || !IntWidth.beq w lw || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      let bits := (truncateBits w lSv.bits).toNat
      .ok (.bool (Nat.beq (countOnesFrom bits w.bitWidth) 1), m)
  | .nonZeroGet w s, [(.nonZero lw ls, .scalar sv)] =>
    if !IntWidth.beq w lw || !(s == ls) || !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else if !checkValV2 (.scalar sv) (.nonZero w s) then
      .error .undefined
    else
      .ok (.scalar sv, m)
  | .nonZeroNew w s, [(.int lw ls, .scalar sv)] =>
    if !IntWidth.beq w lw || !(s == ls) then
      .error .unsupported
    else
      match dstTy with
      | .adtEnum l vs =>
        if !adtOptionShapeV2 (.nonZero w s) vs ||
            (layoutOfTyV2 (.adtEnum l vs)).isNone then
          .error .unsupported
        else if !checkVal (.scalar sv) (.int w s) then
          .error .undefined
        else if Nat.beq sv.bits.toNat 0 then
          .ok (.adtVal 0 (.tuple []), m)
        else
          .ok (.adtVal 1 (.tuple [.scalar sv]), m)
      | _ => .error .unsupported
  | .nonZeroNewUnchecked w s, [(.int lw ls, .scalar sv)] =>
    if !IntWidth.beq w lw || !(s == ls) ||
        !MirTy.beq dstTy (.nonZero w s) then
      .error .unsupported
    else if !checkVal (.scalar sv) (.int w s) || Nat.beq sv.bits.toNat 0 then
      .error .undefined
    else
      .ok (.scalar sv, m)
  | .numOverflowingAdd w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.tuple [.int w s, .bool]) then
      .error .unsupported
    else
      execOverflowingArith .add w s lSv rSv m
  | .numOverflowingSub w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.tuple [.int w s, .bool]) then
      .error .unsupported
    else
      execOverflowingArith .sub w s lSv rSv m
  | .numOverflowingMul w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.tuple [.int w s, .bool]) then
      .error .unsupported
    else
      execOverflowingArith .mul w s lSv rSv m
  | .cmpMin w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else if decide (decodeScalar lSv ≤ decodeScalar rSv) then
      .ok (.scalar lSv, m)
    else
      .ok (.scalar rSv, m)
  | .cmpMax w s,
      [(.int lw ls, .scalar lSv), (.int rw rs, .scalar rSv)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) || !(s == rs) ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else if decide (decodeScalar rSv < decodeScalar lSv) then
      .ok (.scalar lSv, m)
    else
      .ok (.scalar rSv, m)
  | .memReplace ty, [(.ref .mut argPt, .ptr p), (srcTy, srcVal)] =>
    if !MirTy.beq ty argPt || !MirTy.beq ty srcTy || !MirTy.beq ty dstTy then
      .error .unsupported
    else
      execMemReplace m ty p srcVal
  | .memSwap ty, [(.ref .mut pt1, .ptr p1), (.ref .mut pt2, .ptr p2)] =>
    if !MirTy.beq ty pt1 || !MirTy.beq ty pt2 || !MirTy.beq dstTy .unit then
      .error .unsupported
    else
      execMemSwap m ty p1 p2
  | .optionBorrow .shared (.range (.int .isize false)), [(.ref .shared ty, .ptr p)] =>
    match borrowRangeV2 m ty p dstTy with
    | .error k => .error k
    | .ok v => .ok (v, m)
  -- Both arguments are evaluated. Neither needs drop glue.
  -- "x @ Some(_) => x," and "None => optb," in
  -- library/core/src/option.rs:1618-1626,
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .optionOrRange, [(ty, .optionVal a), (other, .optionVal b)] =>
    if !MirTy.beq ty (.option (.ref .shared (.range (.int .isize false)))) ||
        !MirTy.beq ty other || !MirTy.beq ty dstTy then .error .unsupported
    else if !tryPayloadValidV2 m ty (.optionVal a) ||
        !tryPayloadValidV2 m ty (.optionVal b) then
      .error (valuesFaultV2 [] m [ty, ty] [.optionVal a, .optionVal b])
    else .ok (.optionVal (if a.isSome then a else b), m)
  | .optionGtWordRef, [(.ref .shared a, .ptr p), (.ref .shared b, .ptr q)]
  | .optionEqWordRef, [(.ref .shared a, .ptr p), (.ref .shared b, .ptr q)] =>
    if MirTy.beq dstTy .bool && MirTy.beq a b &&
        MirTy.beq a (.option (.ref .shared (.int .isize false))) then
      compareWordOptionsV2 (match op with | .optionGtWordRef => true | _ => false) m p q
    else .error .unsupported
  | .optionIsSome inner, [(.ref reqMut (.option inInner), .ptr p)] =>
    if !MirTy.beq inner inInner || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadOptionRefV2 m reqMut inner p with
      | .error k => .error k
      | .ok optV => .ok (.bool optV.isSome, m)
  | .optionIsNone inner, [(.ref reqMut (.option inInner), .ptr p)] =>
    if !MirTy.beq inner inInner || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadOptionRefV2 m reqMut inner p with
      | .error k => .error k
      | .ok optV => .ok (.bool optV.isNone, m)
  -- An `Option<inner>` that is a payload enum holds `Some` in variant 1.
  | .optionIsSome inner, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 1), m)
  | .optionIsNone inner, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 0), m)
  | .optionTake inner, [(.ref .mut (.option inInner), .ptr p)] =>
    if !MirTy.beq inner inInner || !MirTy.beq dstTy (.option inner) then
      .error .unsupported
    else
      execMemReplace m (.option inner) p (.optionVal none)
  | .optionTake inner, [(.ref .mut (.adtEnum l vs), .ptr p)] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq dstTy (.adtEnum l vs) ||
        optionTyIsNativeV2 inner then
      .error .unsupported
    else
      execMemReplace m (.adtEnum l vs) p (.adtVal 0 (.tuple []))
  -- `<Result<ok, err> as Try>::branch` (`library/core/src/result.rs:2177-2182`,
  -- `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  -- "Ok(v) => ControlFlow::Continue(v), Err(e) => ControlFlow::Break(Err(e))".
  -- By-value payloads cross a call boundary, so dangling references, invalid
  -- heap handles, or aliasing owned handles fail with `.undefined`.
  | .tryBranchResult ok err, [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtResultShapeV2 ok err vs ||
        !adtControlFlowV2 ok (adtResultResidualV2 err) dstTy then
      .error .unsupported
    else
      match i, p with
      | 0, .tuple [v] =>
        if !tryPayloadValidV2 m ok v then
          .error (refFaultV2 m ok v)
        else
          .ok (.adtVal 0 (.tuple [v]), m)
      | 1, .tuple [e] =>
        if !tryPayloadValidV2 m err e then
          .error (refFaultV2 m err e)
        else
          .ok (.adtVal 1 (.tuple [.adtVal 1 (.tuple [e])]), m)
      | _, _ => .error .undefined
  -- `<Option<inner> as Try>::branch` (`library/core/src/option.rs:2779-2784`):
  -- "Some(v) => ControlFlow::Continue(v), None => ControlFlow::Break(None)".
  | .tryBranchOption inner, [(.option inInner, .optionVal o)] =>
    if !MirTy.beq inner inInner ||
        !adtControlFlowV2 inner adtOptionResidualV2 dstTy then
      .error .unsupported
    else if tyHasDynV2 inner then
      .error .unsupported
    else
      match o with
      | some v =>
        if !tryPayloadValidV2 m inner v then
          .error (refFaultV2 m inner v)
        else
          .ok (.adtVal 0 (.tuple [v]), m)
      | none => .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), m)
  | .tryBranchOption inner, [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtOptionShapeV2 inner vs ||
        !adtControlFlowV2 inner adtOptionResidualV2 dstTy then
      .error .unsupported
    else if tyHasDynV2 inner then
      .error .unsupported
    else
      match i, p with
      | 1, .tuple [v] =>
        if !tryPayloadValidV2 m inner v then
          .error (refFaultV2 m inner v)
        else
          .ok (.adtVal 0 (.tuple [v]), m)
      | 0, .tuple [] => .ok (.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), m)
      | _, _ => .error .undefined
  -- `FromResidual<Result<Infallible, err>>` for `Result<ok, err>`
  -- (`library/core/src/result.rs:2192-2196`): "Err(e) => Err(From::from(e))",
  -- where `From` is the identity because both error types are `err`.
  | .fromResidualResult ok err, [(resTy, .adtVal 1 (.tuple [e]))] =>
    if !adtResultResidualV2 err resTy then
      .error .unsupported
    else
      match dstTy with
      | .adtEnum _ vs =>
        if !adtResultShapeV2 ok err vs then
          .error .unsupported
        else if !tryPayloadValidV2 m err e then
          .error (refFaultV2 m err e)
        else
          .ok (.adtVal 1 (.tuple [e]), m)
      | _ => .error .unsupported
  -- `FromResidual<Option<Infallible>>` for `Option<inner>`
  -- (`library/core/src/option.rs:2793-2797`): "None => None".
  | .fromResidualOption inner, [(resTy, .adtVal 0 (.tuple []))] =>
    if !adtOptionResidualV2 resTy then
      .error .unsupported
    else
      match dstTy with
      | .option dInner =>
        if MirTy.beq dInner inner then .ok (.optionVal none, m)
        else .error .unsupported
      | .adtEnum _ vs =>
        if adtOptionShapeV2 inner vs then .ok (.adtVal 0 (.tuple []), m)
        else .error .unsupported
      | _ => .error .unsupported
  -- "&self.inner().data" and "self.ptr.as_ref()"
  -- (rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/sync.rs:2121-2130,2445-2452).
  | .arcServiceRef, [(.ref .shared ty, .ptr p)] =>
    match dstTy with
    | .ref .shared (.opaqueHandle l) =>
      match readServiceArc m ty p l with
      | .error k => .error k
      | .ok inner => .ok (.ptr { inner with offsetBytes := 16 }, m)
    | _ => .error .unsupported
  -- "fn default() -> Self { Self }" for the zero-sized marker
  -- (rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/marker.rs:858-863).
  | .defaultVal .unit, [] =>
    if MirTy.beq dstTy .unit then .ok (.unit, m) else .error .unsupported
  | .defaultVal (.int w s), [] =>
    if !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 0⟩, m)
  | .defaultVal .bool, [] =>
    if !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      .ok (.bool false, m)
  | .refIntPartialEq w s isNe,
      [(.ref .shared (.ref .shared (.int lw ls)), .ptr p1),
       (.ref .shared (.ref .shared (.int rw rs)), .ptr p2)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) ||
        !(s == rs) || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadRefIntV2 m w s p1, loadRefIntV2 m w s p2 with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok v1, .ok v2 =>
        match evalBinOp (if isNe then .ne else .eq) v1 v2 with
        | .error k => .error k
        | .ok res => .ok (res, m)
  | .refIntPartialEq .i8 false isNe, [(lhs, .ptr p), (rhs, .ptr q)] =>
    if !isPrefixTempV2 lhs || !isPrefixTempV2 rhs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadPrefixByteV2 m p, loadPrefixByteV2 m q with
      | .error k, _ | _, .error k => .error k
      | .ok x, .ok y =>
        match evalBinOp (if isNe then .ne else .eq) x y with
        | .error k => .error k
        | .ok res => .ok (res, m)
  | .orderingTest relation, [(.ordering, .ordering o)] =>
    if !MirTy.beq dstTy .bool then .error .unsupported
    else match orderingTestValue relation o with
      | .error k => .error k
      | .ok v => .ok (.bool v, m)
  | .orderingEq isNe,
      [(.ref .shared .ordering, .ptr p), (.ref .shared .ordering, .ptr q)] =>
    if !MirTy.beq dstTy .bool then .error .unsupported
    else match orderingRefTag m p, orderingRefTag m q with
      | .error k, _ | _, .error k => .error k
      | .ok a, .ok b => .ok (.bool (if isNe then !Nat.beq a b else Nat.beq a b), m)
  | .byteSliceCmp relation byRef, [lhs, rhs] =>
    match byteCmpSlice m byRef lhs, byteCmpSlice m byRef rhs with
    | .error k, _ | _, .error k => .error k
    | .ok l, .ok r => execByteCmp m relation l r dstTy
  -- "fn as_ref(&self) -> &[T] { &self[..] }" (library/core/src/array/mod.rs:
  -- 206-211, rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1).
  -- "<T as AsRef<U>>::as_ref(*self)" forwards the shared slice
  -- loaded from its slot. For [T] the inner call returns "self".
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/convert/mod.rs:712-720,845-850.
  | .sliceAsRefBytes, [arg] =>
    if !MirTy.beq dstTy (.ref .shared (.slice (.int .i8 false))) then .error .unsupported
    else match byteCmpSlice m true arg with
      | .error k => .error k
      | .ok (p, n) =>
        match refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr p n) with
        | .error k => .error k
        | .ok () => .ok (.slicePtr p n, m)
  | .arrayAsSlice, [(.ref .shared (.array elem n), .ptr p)] =>
    if !MirTy.beq dstTy (.ref .shared (.slice elem)) ||
        !Nat.blt n (Nat.pow 2 tp.ptrBits) then .error .unsupported
    else
      let slice := Val.slicePtr p (UInt64.ofNat n)
      match refValidInMem m .shared (.array elem n) (.ptr p),
          refValidInMem m .shared (.slice elem) slice with
      | .error k, _ | _, .error k => .error k
      | .ok (), .ok () => .ok (slice, m)
  | .refIntOrdCmp w s,
      [(.ref .shared (.int lw ls), .ptr p1),
       (.ref .shared (.int rw rs), .ptr p2)] =>
    if !IntWidth.beq w lw || !IntWidth.beq w rw || !(s == ls) ||
        !(s == rs) || !MirTy.beq dstTy .ordering then
      .error .unsupported
    else
      match loadIntRefV2 m w s p1, loadIntRefV2 m w s p2 with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok v1, .ok v2 =>
        match evalBinOp .cmp v1 v2 with
        | .error k => .error k
        | .ok res => .ok (res, m)
  | .unitPartialEq isNe,
      [(.ref m1 .unit, .ptr p1), (.ref m2 .unit, .ptr p2)] =>
    if !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match refValidInMem m m1 .unit (.ptr p1),
          refValidInMem m m2 .unit (.ptr p2) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok (), .ok () => .ok (.bool (!isNe), m)
  | .scalarClone ty, [(.ref .shared pt, .ptr p)] =>
    let isPrim : Bool :=
      match ty with
      | .bool | .char | .int _ _ => true
      | _ => false
    if !isPrim || !MirTy.beq ty pt || !MirTy.beq dstTy ty then
      .error .unsupported
    else
      match p.allocId with
      | none => .error .undefined
      | some aid =>
        match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok (some v) => .ok (v, m)
        | .ok none => .error .undefined
  | .ptrWriteUnaligned ty, [(.rawPtr argMut argPt, .ptr p), (valTy, v)] =>
    if !Mutability.beq argMut .mut || !MirTy.beq ty argPt ||
        !MirTy.beq ty valTy || !MirTy.beq dstTy .unit || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize ||
        !checkValV2 v ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match encodeValV2 profileV2TargetEndian ty v with
        | .error k => .error k
        | .ok bytes =>
          match p.allocId with
          | none =>
            if Nat.beq lay.size 0 && !Nat.beq p.offsetBytes.toNat 0 then
              .ok (.unit, m)
            else
              .error .undefined
          | some aid =>
            if Nat.beq lay.size 0 then
              match findAllocation aid m.allocations with
              | none => .error .unsupported
              | some a =>
                if !Nat.ble p.offsetBytes.toNat a.bytes.length then
                  .error .unsupported
                else
                  match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 bytes with
                  | .error k => .error k
                  | .ok m' => .ok (.unit, m')
            else
              match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 bytes with
              | .error k => .error k
              | .ok m' => .ok (.unit, m')
  | .ptrCopyNonoverlapping srcMut elem,
      [(.rawPtr sMut sPt, .ptr srcPtr), (.rawPtr dMut dPt, .ptr dstPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq srcMut sMut || !Mutability.beq dMut .mut ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopyNonoverlapping m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrCopyFromNonoverlapping elem,
      [(.rawPtr dMut dPt, .ptr dstPtr), (.rawPtr sMut sPt, .ptr srcPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq dMut .mut || !Mutability.beq sMut .shared ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopyNonoverlapping m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrWrite ty, [(.rawPtr argMut argPt, .ptr p), (valTy, v)] =>
    if !Mutability.beq argMut .mut || !MirTy.beq ty argPt ||
        !MirTy.beq ty valTy || !MirTy.beq dstTy .unit || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize ||
        !checkValV2 v ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match encodeValV2 profileV2TargetEndian ty v with
        | .error k => .error k
        | .ok writeBs =>
          if Nat.beq lay.size 0 then
            match checkZeroByteCopyPtr m true lay.alignLog2 p with
            | .error k => .error k
            | .ok () => .ok (.unit, m)
          else
            match p.allocId with
            | none => .error .undefined
            | some aid =>
              match writeBytes m ⟨aid, p.offsetBytes.toNat⟩ lay.alignLog2 writeBs with
              | .error k => .error k
              | .ok m' => .ok (.unit, m')
  | .ptrCopy srcMut elem,
      [(.rawPtr sMut sPt, .ptr srcPtr), (.rawPtr dMut dPt, .ptr dstPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq srcMut sMut || !Mutability.beq dMut .mut ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopy m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrCopyFrom elem,
      [(.rawPtr dMut dPt, .ptr dstPtr), (.rawPtr sMut sPt, .ptr srcPtr),
       (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq dMut .mut || !Mutability.beq sMut .shared ||
        !MirTy.beq elem sPt || !MirTy.beq elem dPt ||
        !MirTy.beq dstTy .unit || countSv.signed || !countSv.wf ||
        !IntWidth.beq countSv.width .isize then
      .error .unsupported
    else
      execPtrCopy m elem srcPtr dstPtr
        (truncateBits .isize countSv.bits).toNat
  | .ptrSwap ty,
      [(.rawPtr xMut xPt, .ptr xPtr), (.rawPtr yMut yPt, .ptr yPtr)] =>
    if !Mutability.beq xMut .mut || !Mutability.beq yMut .mut ||
        !MirTy.beq ty xPt || !MirTy.beq ty yPt ||
        !MirTy.beq dstTy .unit then
      .error .unsupported
    else
      execPtrSwap m ty xPtr yPtr
  | .unsafeCellNew inner, [(argTy, v)] =>
    if !MirTy.beq inner argTy || !MirTy.beq dstTy (.unsafeCell inner) then
      .error .unsupported
    else
      .ok (v, m)
  | .unsafeCellIntoInner inner, [(.unsafeCell argInner, v)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy inner then
      .error .unsupported
    else
      .ok (v, m)
  | .unsafeCellGet inner, [(.ref .shared (.unsafeCell argInner), .ptr p)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy (.rawPtr .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .shared (.unsafeCell inner) (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .unsafeCellRawGet inner, [(.rawPtr .shared (.unsafeCell argInner), .ptr p)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy (.rawPtr .mut inner) then
      .error .unsupported
    else
      .ok (.ptr p, m)
  | .unsafeCellGetMut inner, [(.ref .mut (.unsafeCell argInner), .ptr p)] =>
    if !MirTy.beq inner argInner || !MirTy.beq dstTy (.ref .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .mut inner (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .atomicNew inner, [(argTy, v)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argTy ||
        !MirTy.beq dstTy (.atomic inner) then
      .error .unsupported
    else
      .ok (v, m)
  | .atomicIntoInner inner, [(.atomic argInner, v)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
        !MirTy.beq dstTy inner then
      .error .unsupported
    else
      .ok (v, m)
  | .atomicAsPtr inner, [(.ref .shared (.atomic argInner), .ptr p)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .shared (.atomic inner) (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .atomicGetMut inner, [(.ref .mut (.atomic argInner), .ptr p)] =>
    if !isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
        !MirTy.beq dstTy (.ref .mut inner) then
      .error .unsupported
    else
      match refValidInMem m .mut inner (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p, m)
  | .spinLoop, [] =>
    if !MirTy.beq dstTy .unit then .error .unsupported else .ok (.unit, m)
  | .resultIsOk okTy errTy, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtResultShapeV2 okTy errTy vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 0), m)
  | .resultIsErr okTy errTy, [(.ref reqMut (.adtEnum l vs), .ptr p)] =>
    if !adtResultShapeV2 okTy errTy vs || !MirTy.beq dstTy .bool then
      .error .unsupported
    else
      match loadAdtRefVariantV2 m reqMut (.adtEnum l vs) p with
      | .error k => .error k
      | .ok i => .ok (.bool (Nat.beq i 1), m)
  | _, _ => .error .unsupported

/-- Decode `core::sync::atomic::Ordering` enum value (`[0, 1, 2, 3, 4]`). -/
noncomputable def decodeAtomicOrdV2 : Val → Except FaultKind AtomicOrdering
  | .enumVal ety idx =>
    if !enumAdmitted ety || !natListBeq ety.discriminants [0, 1, 2, 3, 4] then
      .error .unsupported
    else
      match idx with
      | 0 => .ok .relaxed
      | 1 => .ok .release
      | 2 => .ok .acquire
      | 3 => .ok .acqRel
      | 4 => .ok .seqCst
      | _ => .error .undefined
  | _ => .error .unsupported

/-- Compare two `Atomic<T>` values (`bool`, `int`, or `rawPtr`) bitwise. -/
noncomputable def atomicValsEqual : Val → Val → Option Bool
  | .bool b1, .bool b2 => some (b1 == b2)
  | .scalar s1, .scalar s2 =>
    if IntWidth.beq s1.width s2.width && (s1.signed == s2.signed) then
      some (truncateBits s1.width s1.bits == truncateBits s2.width s2.bits)
    else
      none
  | .ptr p1, .ptr p2 =>
    let allocEq := match p1.allocId, p2.allocId with
      | none, none => true
      | some a1, some a2 => Nat.beq a1 a2
      | _, _ => false
    some (allocEq && p1.offsetBytes == p2.offsetBytes &&
      IntWidth.beq p1.width p2.width)
  | _, _ => none

/-- Primitive integer atomic RMW operation
(`fetch_{add,sub,and,or,xor,max,min}`). -/
inductive AtomicRmwBinOp where
  | add | sub | bitAnd | bitOr | bitXor | max | min

/-- Compute the updated integer scalar for an atomic fetch-RMW operation. -/
noncomputable def evalAtomicRmwIntVal (op : AtomicRmwBinOp) (w : IntWidth)
    (s : Bool) (cur rhs : ScalarVal) : Except FaultKind ScalarVal :=
  match op with
  | .add =>
    match truncateScalar w s (decodeScalar cur + decodeScalar rhs) with
    | .error k => .error k
    | .ok (sv, _) => .ok sv
  | .sub =>
    match truncateScalar w s (decodeScalar cur - decodeScalar rhs) with
    | .error k => .error k
    | .ok (sv, _) => .ok sv
  | .bitAnd => .ok ⟨w, s, truncateBits w (bvAnd cur.bits rhs.bits)⟩
  | .bitOr => .ok ⟨w, s, truncateBits w (bvOr cur.bits rhs.bits)⟩
  | .bitXor => .ok ⟨w, s, truncateBits w (bvXor cur.bits rhs.bits)⟩
  | .max =>
    .ok (if decide (decodeScalar cur < decodeScalar rhs) then rhs else cur)
  | .min =>
    .ok (if decide (decodeScalar rhs < decodeScalar cur) then rhs else cur)

/-- Capture represents a word option directly and a pair option using
rustc's enum and tuple layouts. Keep those encodings distinct. -/
noncomputable def indexOptionInner : MirTy → Option MirTy
  | .option (.int .isize false) => some (.int .isize false)
  | .adtEnum _ [.struct_ _ [], .struct_ _
      [(.struct_ l [.int .isize false, .int .isize false])]] =>
    some (.struct_ l [.int .isize false, .int .isize false])
  | _ => none

/-- Read the active variant before calling a mapper or choosing a fallback. -/
noncomputable def readIndexOption (ty : MirTy) (v : Val) :
    Except FaultKind (MirTy × Option Val) :=
  match indexOptionInner ty with
  | none => .error .unsupported
  | some inner =>
    if !checkValV2 v ty then .error .undefined
    else
      match ty, v with
      | .option _, .optionVal payload => .ok (inner, payload)
      | .adtEnum _ _, .adtVal 0 (.tuple []) => .ok (inner, none)
      | .adtEnum _ _, .adtVal 1 (.tuple [x]) => .ok (inner, some x)
      | _, _ => .error .undefined

/-- "Some(ref x) => Some(x)," "Some(ref mut x) => Some(x)," and
"None => None,"
in library/core/src/option.rs:741-768, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. The input has rustc's
addressable enum layout. The result is an immediate Option. Check
the actual variant before projecting the payload. Only a present
lease yields a reference, to that field in the original allocation. -/
noncomputable def borrowLeaseV2 (m : MemoryState) (access : Mutability)
    (inner ty dstTy : MirTy)
    (p : PtrVal) : CoreCallOutcome :=
  let lease := match inner with
    | .opaqueHandle h => Mutability.beq access .shared && opaqueHandleAdmitted h
    | _ => isLeafCursor inner || isLeafRun inner || isPathPosition inner
  match ty, layoutOfTyV2 inner, p.allocId with
  | .adtEnum l [.struct_ _ [], .struct_ variant [t]], some h, some aid =>
    if !lease || !MirTy.beq t inner ||
        !MirTy.beq dstTy (.option (.ref access inner)) ||
        !natListBeq l.discriminants [0, 1] || Nat.beq (adtTagSpanV2 l).2 0 ||
        (layoutOfTyV2 ty).isNone then .fault .unsupported
    else
      match refValidInMem m access ty (.ptr p) with
      | .error k => .fault k
      | .ok () =>
        match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩, variant.fieldOffsets with
        | .error k, _ => .fault k
        | .ok (some (.adtVal 0 (.tuple []))), [_] => .ok (.optionVal none) m
        | .ok (some (.adtVal 1 (.tuple [_]))), [off] =>
          if !Nat.ble (off + h.size) l.size then .fault .unsupported
          else match ptrAddInMem m 1 p off with
            | .error k => .fault k
            | .ok q =>
              match refValidInMem m access inner (.ptr q) with
              | .error k => .fault k
              | .ok () => .ok (.optionVal (some (.ptr q))) m
        | _, _ => .fault .undefined
  | .adtEnum _ _, some _, none => .fault .undefined
  | _, _, _ => .fault .unsupported

/-- `unwrap_or` and `unwrap_or_default`, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, library/core/src/option.rs:
1035-1043 and 1090-1098, default.rs:169 and tuple.rs:124-128:

> Some(x) => x,
> None => default,
> None => T::default(),
> default_impl! { usize, 0, "Returns the default value of `0`" }
> ($({ let x: $T = Default::default(); x},)+)

A supplied argument has already been evaluated, even for Some. Only the
implicit default case constructs a zero or pair of zeros on None. -/
noncomputable def execOptionFallback (m : MemoryState) (useDefault : Bool)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match args with
  | [] => .fault .unsupported
  | (ty, v) :: rest =>
    match readIndexOption ty v with
    | .error k => .fault k
    | .ok (inner, opt) =>
      if !MirTy.beq inner dstTy then .fault .unsupported
      else
        match useDefault, rest with
        | false, [(t, x)] =>
          if !MirTy.beq t inner then .fault .unsupported
          else if !checkValV2 x t then .fault .undefined
          else .ok (opt.getD x) m
        | true, [] =>
          match opt, inner with
          | some x, _ => .ok x m
          | none, .int .isize false => .ok (iteratorUsize 0) m
          | none, .struct_ _ _ => .ok (.tuple [iteratorUsize 0, iteratorUsize 0]) m
          | _, _ => .fault .unsupported
        | _, _ => .fault .unsupported

/-- The disjoint halves skip the middle word for an odd length.
Perform each swap in order. The borrow model also records the accesses
through the protected slice. rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, library/core/src/slice/mod.rs:979-1020
"let half_len = self.len() / 2;" and
"mem::swap(&mut a[i], &mut b[n - 1 - i]);" -/
noncomputable def reverseWordPairs {α : Type}
    (swap : α → PtrVal → PtrVal → Except FaultKind α)
    (m : MemoryState) (p : PtrVal) (n : Nat) :
    Nat → Nat → α → Except FaultKind α
  | 0, _, s => .ok s
  | k + 1, i, s =>
    match ptrAddInMem m 8 p i, ptrAddInMem m 8 p (n - 1 - i) with
    | .error e, _ | _, .error e => .error e
    | .ok a, .ok b =>
      match swap s a b with
      | .error e => .error e
      | .ok next => reverseWordPairs swap m p n k (i + 1) next

noncomputable def reverseWordPairV2 (m : MemoryState) (a b : PtrVal) :
    Except FaultKind MemoryState :=
  match execMemSwap m (.int .isize false) a b with
  | .error k => .error k
  | .ok (_, next) => .ok next

/-- Execute a `CoreContracts` operation returning `CoreCallOutcome`, so the
safe unconditional panics of `sliceIndexRange`, `sliceIndexRangeFrom`,
`sliceIndexRangeTo`, `sliceSplitAt`, `sliceCopyFromSlice`, `sliceCopyWithin`,
`sliceAsChunks` or `sliceAsChunksMut` with chunk length `0`, `optionUnwrap` on
`None`, `resultUnwrap` on `Err`, and
primitive integer `cmpClamp` when `min > max` return `.panicked`, while
structural and UB errors return `.fault`.
Every other operation lifts `execCoreContractOpInfallible` via
`CoreCallOutcome.ofExcept`.

- `Option::unwrap` follows `library/core/src/option.rs:1010-1015,2251-2253`
  (`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  `match self { Some(val) => val, None => unwrap_failed() }`
- `Result::unwrap` follows `library/core/src/result.rs:1227-1235,1871-1873`
  (same pin). `errTy` must be reference-free plain data
  (`isSupportedV2DataTy`), and `okTy` plain data or a shared array reference
  over sized ref-free elements (`isSharedArrayRefTyV2`, the `Ok` payload of
  a slice-to-array conversion). The moved-out value must pass `checkValV2`
  and `refsValidInMem`, which validates the array reference.
  `unwrap_failed` only formats `error` into the panic message; the capture
  admits an `errTy` only when that `Debug` impl is a `core` derive on plain
  data.

  ```rust
  pub fn unwrap(self) -> T
  where
      E: fmt::Debug,
  {
      match self {
          Ok(t) => t,
          Err(e) => unwrap_failed("called `Result::unwrap()` on an `Err` value", &e),
      }
  }
  ```

  ```rust
  fn unwrap_failed(msg: &str, error: &dyn fmt::Debug) -> ! {
      panic!("{msg}: {error:?}");
  }
  ```
- `<int as Ord>::clamp` follows `library/core/src/cmp.rs:2016-2031,2080`
  (same pin):
  `const_assert!(min <= max, ...); if self < min { min } else if self > max { max } else { self }` -/
noncomputable def execCoreContractOpOutcome (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args with
  -- "Rev { iter }" retains the cursor unchanged, as does the
  -- identity IntoIterator impl. rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/iter/adapters/rev.rs:21.
  | .vecIntoIterRev, _ =>
    match args, dstTy with
    | [(.struct_ l [src, idx], v)], .struct_ _ [dst, _] =>
      let ty := MirTy.struct_ l [src, idx]
      if !(isReversibleCursorV2 ty && isReversibleCursorV2 dstTy && MirTy.beq src dst) then
        .fault .unsupported
      else if !checkValV2 v ty then .fault .undefined
      else .ok v m
    | _, _ => .fault .unsupported
  -- "Chain::new(self, other.into_iter())" consumes both maps.
  -- The second input has the blanket IntoIterator implementation.
  -- Flatten the private state in forward order, preserving both
  -- environments and their tags. Check each operand before joining
  -- so one cannot supply a missing field of the other. See childChainNextV2.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/iter/traits/iterator.rs:510-516.
  | .iterChain, _ =>
    match args, dstTy with
    | [(.struct_ a xs, .tuple left), (.struct_ b ys, .tuple right)], .struct_ _ types =>
      let lhs := MirTy.struct_ a xs
      let rhs := MirTy.struct_ b ys
      let v := Val.tuple (left ++ right)
      if !(isChildMapV2 lhs || isChildChainV2 false lhs) || !isChildMapV2 rhs ||
          !isChildChainV2 (isChildChainV2 false lhs) dstTy ||
          !MirTy.beqList (xs ++ ys) types ||
          !checkValV2List left xs || !checkValV2List right ys then .fault .unsupported
      else if !tryPayloadValidV2 m dstTy v then .fault (valuesFaultV2 [] m [dstTy] [v])
      else .ok v m
    | _, _ => .fault .unsupported
  | .sliceIndexRange reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execSliceSubsliceOutcome m reqMut inMut elem p len startOff.toNat
          endOff.toNat
    | _ => .fault .unsupported
  | .sliceIndexRange reqMut elem,
      [(.ref inMut (.array inElem len), .ptr p),
       (.range (.int .isize false), .range startOff endOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execArraySubsliceOutcome m reqMut inMut elem len p startOff.toNat
          endOff.toNat
    | _ => .fault .unsupported
  | .sliceIndexRangeFrom reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execSliceSubsliceOutcome m reqMut inMut elem p len startOff.toNat
          len.toNat
    | _ => .fault .unsupported
  | .sliceIndexRangeFrom reqMut elem,
      [(.ref inMut (.array inElem len), .ptr p),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execArraySubsliceOutcome m reqMut inMut elem len p startOff.toNat len
    | _ => .fault .unsupported
  -- `RangeTo<usize>` delegates to the same checked range starting at 0.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/slice/index.rs:527-534
  -- > (0..self.end).index(slice)
  -- > (0..self.end).index_mut(slice)
  | .sliceIndexRangeTo reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execSliceSubsliceOutcome m reqMut inMut elem p len 0 endOff.toNat
    | _ => .fault .unsupported
  | .sliceIndexRangeTo reqMut elem,
      [(.ref inMut (.array inElem len), .ptr p),
       (.rangeTo (.int .isize false), .rangeTo endOff)] =>
    match dstTy with
    | .ref outMut (.slice outElem) =>
      if !MirTy.beq elem inElem || !MirTy.beq elem outElem ||
          !Mutability.beq reqMut outMut then
        .fault .unsupported
      else
        execArraySubsliceOutcome m reqMut inMut elem len p 0 endOff.toNat
    | _ => .fault .unsupported
  -- "if let [.., last] = self { Some(last) } else { None }"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/slice/mod.rs:304-306. Reborrow the final slot,
  -- including the optional owned child key. An empty slice is still
  -- required to have valid metadata.
  | .sliceLastMut, [(.ref .mut (.slice e), v)] =>
    match v, layoutOfTyV2 e with
    | .slicePtr p n, some lay =>
      let item := MirTy.ref .mut e
      let wrap := fun result =>
        if MirTy.beq dstTy (.option item) then result else sharedItemOption item dstTy result
      if !isPlanOrChild e then .fault .unsupported
      else match refValidInMem m .mut (.slice e) v with
        | .error k => .fault k
        | .ok () =>
          if Nat.beq n.toNat 0 then wrap (.ok (.optionVal none) m)
          else match ptrAddInMem m lay.size p (n.toNat - 1) with
            | .error k => .fault k
            | .ok q => wrap (.ok (.optionVal (some (.ptr q))) m)
    | _, _ => .fault .unsupported
  | .sliceLastMut, _ => .fault .unsupported
  -- "if let [first, ..] = self { Some(first) } else { None }"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/slice/mod.rs:155-157.
  | .sliceFirstWord, [(.ref .shared (.slice (.int .isize false)), .slicePtr p len)] =>
    let word := MirTy.int .isize false
    let item := MirTy.ref .shared word
    match dstTy with
    | .adtEnum _ _ => sharedItemOption item dstTy
        (execSliceElement m word word p len 0 (.option item))
    | _ => execSliceElement m word word p len 0 dstTy
  | .sliceReverseWord, [(.ref .mut (.slice (.int .isize false)), .slicePtr p len)] =>
    if !MirTy.beq dstTy .unit || !Nat.beq tp.ptrBytes 8 then .fault .unsupported
    else match refValidInMem m .mut (.slice (.int .isize false)) (.slicePtr p len) with
    | .error k => .fault k
    | .ok () =>
      match reverseWordPairs reverseWordPairV2 m p len.toNat (Nat.div len.toNat 2) 0 m with
      | .error k => .fault k
      | .ok next => .ok .unit next
  | .sliceLast elem, [(.ref .shared (.slice inElem), .slicePtr p len)] =>
    let last := len.toNat - 1
    match elem, dstTy with
    | _, .adtEnum _ _ =>
      let item := MirTy.ref .shared elem
      sharedItemOption item dstTy
        (execSliceElement m elem inElem p len last (.option item))
    | _, _ => execSliceElement m elem inElem p len last dstTy
  | .sliceGet elem,
      [(.ref .shared (.slice inElem), .slicePtr p len),
       (.int .isize false, .scalar idx)] =>
    if !checkValV2 (.scalar idx) (.int .isize false) then .fault .unsupported
    else match dstTy with
      | .adtEnum _ _ =>
        let item := MirTy.ref .shared elem
        sharedItemOption item dstTy
          (execSliceElement m elem inElem p len idx.bits.toNat (.option item))
      | _ => execSliceElement m elem inElem p len idx.bits.toNat dstTy
  | .sliceGetRange elem, args => execSliceGetRange m elem args dstTy
  | .sliceCopyFromSlice elem, args => execSliceCopyFromSlice m elem args dstTy
  | .sliceCopyWithin elem, args =>
    match sliceCopyWithinRegion m elem args dstTy with
    | .error k => .fault k
    | .ok none => .panicked
    | .ok (some (src, dst, count)) => CoreCallOutcome.ofExcept (execPtrCopy m elem src dst count)
  | .sliceAsChunksMut elem n, args => execSliceAsChunksMutCall m elem n args dstTy
  | .sliceSplitAt reqMut elem, args =>
    execSliceSplitAtCall m reqMut elem args dstTy
  -- A borrowed range uses its own field and validity checks.
  | .optionBorrow .shared (.range (.int .isize false)), _ =>
    CoreCallOutcome.ofExcept (execCoreContractOpInfallible m op args dstTy)
  | .optionBorrow access inner, [(.ref inMut ty, .ptr p)] =>
    if Mutability.beq access inMut then borrowLeaseV2 m access inner ty dstTy p
    else .fault .unsupported
  -- "Some(x) => x," and "None => default,". Check even the unused
  -- fallback. library/core/src/option.rs:1035-1043 at rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .optionFallback false, [(.option t, .optionVal v), (ty, other)] =>
    if isServiceFieldV2 ty then
      if !MirTy.beq ty t || !MirTy.beq ty dstTy then .fault .unsupported
      else if !refsValidInMem m t other || !refsValidInMem m (.option t) (.optionVal v) then
        .fault (valuesFaultV2 [] m [t, .option t] [other, .optionVal v])
      else .ok (v.getD other) m
    else execOptionFallback m false args dstTy
  | .optionFallback useDefault, args => execOptionFallback m useDefault args dstTy
  | .optionUnwrap inner, [(.option inInner, .optionVal optV)] =>
    if !MirTy.beq inner inInner || !MirTy.beq inner dstTy then
      .fault .unsupported
    else
      match optV with
      | some v =>
        if !refsValidInMem m inner v then
          .fault (refFaultV2 m inner v)
        else
          .ok v m
      | none => .panicked
  | .optionUnwrap inner, [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq inner dstTy ||
        optionTyIsNativeV2 inner then
      .fault .unsupported
    else
      match i, p with
      | 1, .tuple [v] =>
        if !tryPayloadValidV2 m inner v || !checkValV2 v inner then
          .fault (refFaultV2 m inner v)
        else
          .ok v m
      | 0, .tuple [] => .panicked
      | _, _ => .fault .undefined
  | .cmpClamp w s,
      [(.int vw vs, .scalar vSv),
       (.int loW loS, .scalar loSv),
       (.int hiW hiS, .scalar hiSv)] =>
    if !IntWidth.beq w vw || !IntWidth.beq w loW || !IntWidth.beq w hiW ||
        !(s == vs) || !(s == loS) || !(s == hiS) ||
        !MirTy.beq dstTy (.int w s) then
      .fault .unsupported
    else if decide (decodeScalar hiSv < decodeScalar loSv) then
      .panicked
    else if decide (decodeScalar vSv < decodeScalar loSv) then
      .ok (.scalar loSv) m
    else if decide (decodeScalar hiSv < decodeScalar vSv) then
      .ok (.scalar hiSv) m
    else
      .ok (.scalar vSv) m
  | .resultUnwrap okTy errTy, [(.adtEnum _ vs, .adtVal i p)] =>
    if !adtResultShapeV2 okTy errTy vs || !MirTy.beq okTy dstTy ||
        !(isSupportedV2DataTy okTy || isSharedArrayRefTyV2 okTy) ||
        !isSupportedV2DataTy errTy then
      .fault .unsupported
    else
      match i, p with
      | 0, .tuple [v] =>
        if !checkValV2 v okTy || !refsValidInMem m okTy v then
          .fault (valuesFaultV2 [] m [okTy] [v])
        else .ok v m
      | 1, .tuple [e] =>
        if !checkValV2 e errTy then .fault .undefined else .panicked
      | _, _ => .fault .undefined
  | .sliceTake, _ | .sliceIter, _ | .sliceIntoIter, _ | .sliceChunksExact, _ | .sliceWindows, _
  | .sliceEnumerate, _ | .sliceZip, _ | .sliceNext, _ =>
    execSliceIterator m op args dstTy
  | .sliceFirstChunk _ _, _ | .sliceLastChunk _ _, _ | .sliceAsChunks _ _, _ =>
    execSliceChunkCall m op args dstTy
  | .arrayRefTryFromSlice _ _, _ | .arrayTryFromSlice _ _, _ =>
    execSliceToArrayCall m op args dstTy
  | .sliceIndexRange _ _, _ | .sliceIndexRangeFrom _ _, _
  | .sliceIndexRangeTo _ _, _ | .sliceLast _, _ | .sliceGet _, _
  | .optionUnwrap _, _ | .cmpClamp _ _, _ | .resultUnwrap _ _, _ =>
    .fault .unsupported
  | _, _ =>
    CoreCallOutcome.ofExcept (execCoreContractOpInfallible m op args dstTy)

/-- Resolve `(byteSize, alignBytes)` for
`core::mem::size_of_val<T: ?Sized>(val: &T)` and
`core::mem::align_of_val<T: ?Sized>(val: &T)` against memory `m` and vtable
descriptors `vtables` when `tyHasDynV2 ty` holds (`.dynTrait` or a slice/sized
type containing `dynTrait`). Requires a shared `.ref .shared` argument matching
the `core::mem` signatures and refuses forged, dangling, invalid, or
trait-mismatched `&dyn Trait` arguments with `.error .undefined`. -/
noncomputable def sizeAndAlignOfValWithVTables (vtables : List VTableDesc)
    (m : MemoryState) (ty : MirTy) (args : List (MirTy × Val)) :
    Except FaultKind (Nat × Nat) :=
  match args with
  | [(.ref .shared argPt, argVal)] =>
    if !MirTy.beq argPt ty then
      .error .unsupported
    else
      match ty, argVal with
      | .dynTrait tid, .dynPtr p vtId =>
        match refValidInMemWithVTables vtables m .shared (.dynTrait tid)
            (.dynPtr p vtId) with
        | .error k => .error k
        | .ok () =>
          match getElem? vtables vtId with
          | none => .error .undefined
          | some vt =>
            if !Nat.beq vt.traitId tid then
              .error .undefined
            else
              match layoutOfTyV2 vt.concreteTy with
              | none => .error .undefined
              | some lay =>
                if !Nat.beq lay.size vt.size ||
                    !Nat.beq lay.alignLog2 vt.alignLog2 then
                  .error .undefined
                else
                  .ok (vt.size, Nat.pow 2 vt.alignLog2)
      | .slice elem, .slicePtr p len =>
        match refValidInMemWithVTables vtables m .shared (.slice elem)
            (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          match layoutOfTyV2 elem with
          | none => .error .unsupported
          | some lay => .ok (len.toNat * lay.size, Nat.pow 2 lay.alignLog2)
      | _, .ptr p =>
        if isUnsizedTy ty then
          .error .unsupported
        else
          match refValidInMemWithVTables vtables m .shared ty (.ptr p) with
          | .error k => .error k
          | .ok () =>
            match layoutOfTyV2 ty with
            | none => .error .unsupported
            | some lay => .ok (lay.size, Nat.pow 2 lay.alignLog2)
      | _, _ => .error .unsupported
  | _ => .error .unsupported

/-- Vtable-aware Profile v2 `CoreContracts` execution delegating
`.memSizeOfVal`, `.memAlignOfVal`, `.optionUnwrap`, and `.tryBranchOption`
(failing closed when `tyHasDynV2` holds) against `vtables`, and reducing
directly to `execCoreContractOpOutcome` on every other `CoreCallOp`. -/
noncomputable def execCoreContractOpWithVTablesOutcome
    (vtables : List VTableDesc) (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op with
  | .memSizeOfVal ty =>
    if !MirTy.beq dstTy (.int .isize false) then
      .fault .unsupported
    else
      match sizeAndAlignOfValWithVTables vtables m ty args with
      | .error k => .fault k
      | .ok (sz, _) =>
        if !Nat.blt sz isizeMaxBytes then
          .fault .unsupported
        else
          .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 sz)⟩) m
  | .memAlignOfVal ty =>
    if !MirTy.beq dstTy (.int .isize false) then
      .fault .unsupported
    else
      match sizeAndAlignOfValWithVTables vtables m ty args with
      | .error k => .fault k
      | .ok (_, al) =>
        if !Nat.blt al isizeMaxBytes then
          .fault .unsupported
        else
          .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 al)⟩) m
  | .optionUnwrap inner =>
    if !tyHasDynV2 inner then
      execCoreContractOpOutcome m (.optionUnwrap inner) args dstTy
    else
      match args with
      | [(.option inInner, .optionVal optV)] =>
        if !MirTy.beq inner inInner || !MirTy.beq inner dstTy then
          .fault .unsupported
        else
          match optV with
          | some v =>
            if !refsValidInMemWithVTables vtables m inner v then
              .fault (refFaultV2 m inner v vtables)
            else
              .ok v m
          | none => .panicked
      | [(.adtEnum _ vs, .adtVal i p)] =>
        if !adtOptionShapeV2 inner vs || !MirTy.beq inner dstTy ||
            optionTyIsNativeV2 inner then
          .fault .unsupported
        else
          match i, p with
          | 1, .tuple [v] =>
            if !refsValidInMemWithVTables vtables m inner v ||
                !spansPairwiseDisjoint
                  (valueAccessSpansWithVTables vtables m inner v) ||
                !checkValV2 v inner then
              .fault (refFaultV2 m inner v vtables)
            else
              .ok v m
          | 0, .tuple [] => .panicked
          | _, _ => .fault .undefined
      | _ => .fault .unsupported
  | .tryBranchOption inner =>
    if !tyHasDynV2 inner then
      execCoreContractOpOutcome m (.tryBranchOption inner) args dstTy
    else
      .fault .unsupported
  | .tryBranchResult ok err =>
    if !tyHasDynV2 ok && !tyHasDynV2 err then
      execCoreContractOpOutcome m (.tryBranchResult ok err) args dstTy
    else
      .fault .unsupported
  | .fromResidualResult ok err =>
    if !tyHasDynV2 ok && !tyHasDynV2 err then
      execCoreContractOpOutcome m (.fromResidualResult ok err) args dstTy
    else
      .fault .unsupported
  | _ => execCoreContractOpOutcome m op args dstTy

/-- Whether `ty` is a well-formed `Result<(), E>` payload enum whose `Ok`
variant carries `()`, whose `Err` variant carries a 1-aligned zero-sized struct
(`core::fmt::Error`, size 0, alignment 1, zero fields), and whose discriminants
are `[0, 1]`. -/
noncomputable def isFmtResultTyV2 : MirTy → Bool
  | .adtEnum l vs =>
    match vs with
    | [.struct_ _ [.unit], .struct_ _ [.struct_ errL []]] =>
      adtEnumHeadWfV2 l 2 &&
        adtVariantsWfV2 l 0 vs &&
        natListBeq l.discriminants [0, 1] &&
        Nat.beq errL.size 0 &&
        Nat.beq errL.alignLog2 0 &&
        errL.fieldOffsets.isEmpty
    | _ => false
  | _ => false

/-- Validate the evaluated `(&mut Formatter, &str)` arguments and
`Result<(), core::fmt::Error>` destination type of `CoreCallOp.fmtWriteStr`
(`core::fmt::Formatter::write_str`, `library/core/src/fmt/mod.rs:2098-2100`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).

Invalid `&mut Formatter` or `&str` references (null, provenance-free, dead,
out-of-bounds, immutable `&mut Formatter`, or uninitialized `&str` bytes) fault
`.undefined`. Non-UTF-8 `&str` bytes or signature mismatches fail closed with
`.unsupported` (matching `validatePanicAbortArgs`). -/
noncomputable def validateFmtWriteStrArgs (m : MemoryState)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Unit :=
  match args with
  | [(.ref .mut .fmtFormatter, .ptr fmtP),
     (.ref .shared .str, .slicePtr strP strLen)] =>
    if !IntWidth.beq fmtP.width .isize ||
        !IntWidth.beq strP.width .isize ||
        !isFmtResultTyV2 dstTy then
      .error .unsupported
    else
      match refValidInMem m .mut .fmtFormatter (.ptr fmtP) with
      | .error k => .error k
      | .ok () =>
        match refValidInMem m .shared .str (.slicePtr strP strLen) with
        | .error k => .error k
        | .ok () =>
          if !strSliceUtf8InMem m strP strLen then
            .error .unsupported
          else
            .ok ()
  | _ => .error .unsupported

/-- Execute `CoreCallOp.fmtWriteStr` (`core::fmt::Formatter::write_str`) at
demonic choice `c : Choice` (`ValidChoiceV2`):
- `c = 0`: `Ok(())` (`.adtVal 0 (.tuple [.unit])`)
- `c = 1`: `Err(core::fmt::Error)` (`.adtVal 1 (.tuple [.tuple []])`)
- `c = 2`: `.panicked` (modeling a panic inside the underlying
  `<dyn core::fmt::Write>::write_str` implementation, dispatched via
  `evalSingleFrameUnwindPanicV2`)
Any other choice fails closed with `.fault .unsupported`. -/
noncomputable def execFmtWriteStrOutcome (m : MemoryState)
    (args : List (MirTy × Val)) (dstTy : MirTy) (c : Choice) :
    CoreCallOutcome :=
  match validateFmtWriteStrArgs m args dstTy with
  | .error k => .fault k
  | .ok () =>
    if Nat.beq c 0 then
      .ok (.adtVal 0 (.tuple [.unit])) m
    else if Nat.beq c 1 then
      .ok (.adtVal 1 (.tuple [.tuple []])) m
    else if Nat.beq c 2 then
      .panicked
    else
      .fault .unsupported

/-- Whether `<*const T>::align_offset` can return `c` instead of `usize::MAX`
for a pointer `p` to elements of `stride` bytes and the power of two `align`
(`library/core/src/ptr/mod.rs:2246-2441`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "// This branch solves for the following linear congruence equation:
> //
> // ` p + so = 0 mod a `
> //
> // `p` here is the pointer value, `s` - stride of `T`, `o` offset in `T`s, and
> // `a` - the requested alignment."

The result is the least solution, so it is below `a / gcd(a, s)`:

> "// Furthermore, the result produced by this solution is not "minimal", so it
> // is necessary to take the result `o mod lcm(s, a)`. This `lcm(s, a)` is the
> // same as `a'`."

Elements without a size have only the solution `0`, for an address that is a
multiple of `align`.

A pointer without provenance has the address `p.offsetBytes`, which decides the
equation. The address of an allocation is known only modulo its alignment, so
for a pointer with provenance this accepts each `c` that solves the equation
modulo the smaller of the two powers of two. An allocation that the memory does
not have, such as that of a function, has alignment `1`. -/
noncomputable def ptrAlignOffsetFits (m : MemoryState) (p : PtrVal)
    (stride align : Nat) (c : Choice) : Bool :=
  let known :=
    match p.allocId with
    | none => align
    | some aid =>
      match findAllocation aid m.allocations with
      | none => 1
      | some a => Nat.min align (Nat.pow 2 a.alignLog2)
  Nat.blt c (align / Nat.gcd align stride) &&
    Nat.beq ((p.offsetBytes.toNat + c * stride) % known) 0

/-- Execute `CoreCallOp.ptrAlignOffset` (`<*const T>::align_offset` and
`<*mut T>::align_offset`, `library/core/src/ptr/const_ptr.rs:1255-1310`,
`library/core/src/ptr/mut_ptr.rs:1557-1578`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) at the choice `c : Choice`. Every
choice is valid (`choiceAdmittedV2`):

> "Computes the offset that needs to be applied to the pointer in order to make
> it aligned to `align`.
>
> If it is not possible to align the pointer, the implementation returns
> `usize::MAX`.
>
> The offset is expressed in number of `T` elements, and not bytes."

> "The function panics if `align` is not a power-of-two."

A choice that fits (`ptrAlignOffsetFits`) is the result. Any other choice means
that the call returns `usize::MAX`, which the model always permits. So the
results include each one that the function has at some address of the
allocation, but also some that no address gives: two calls with the same pointer
can have different results, and the model does not remember the alignment that a
result implies. This is sound for a claim about every run. No run of a program
with this operation shows that a function has undefined behavior
(`programChoicesExactV2`).

The call reads only the address. So the pointer can be null or dangling, and the
memory does not change. -/
noncomputable def execPtrAlignOffsetOutcome (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (args : List (MirTy × Val))
    (dstTy : MirTy) (c : Choice) : CoreCallOutcome :=
  match args with
  | [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar align)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.int .isize false) || isUnsizedTy pointee ||
        !isSupportedV2PointeeTy pointee || !IntWidth.beq p.width .isize ||
        !IntWidth.beq align.width .isize || align.signed || !align.wf then
      .fault .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .fault .unsupported
      | some lay =>
        let a := align.bits.toNat
        if !Nat.beq (countOnesFrom a (IntWidth.bitWidth .isize)) 1 then
          .panicked
        else if ptrAlignOffsetFits m p lay.size a c then
          .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 c⟩) m
        else
          .ok (.scalar ⟨.isize, false,
            BitVec.ofNat 128 (Nat.pow 2 (IntWidth.bitWidth .isize) - 1)⟩) m
  | _ => .fault .unsupported

/-- Execute an operation with a choice of results (`isChoiceOpV2`) at the
choice `c`. -/
noncomputable def execChoiceOpOutcome (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) (c : Choice) :
    CoreCallOutcome :=
  match op with
  | .fmtWriteStr => execFmtWriteStrOutcome m args dstTy c
  | .ptrAlignOffset reqMut pointee =>
    execPtrAlignOffsetOutcome m reqMut pointee args dstTy c
  | _ => .fault .unsupported

/-- The choices at a call of `op`: `0`, `1` and `2` for
`CoreCallOp.fmtWriteStr`, which stand for `Ok(())`, `Err(core::fmt::Error)` and
a panic, and each number for `CoreCallOp.ptrAlignOffset`. Any other operation
has the one result of the deterministic step. -/
noncomputable def choiceAdmittedV2 : CoreCallOp → Choice → Bool
  | .fmtWriteStr, c => Nat.ble c 2
  | .ptrAlignOffset _ _, _ => true
  | _, c => Nat.beq c 0

/-- Whether `op` has a choice of results. -/
noncomputable def isChoiceOpV2 : CoreCallOp → Bool
  | .fmtWriteStr | .ptrAlignOffset _ _ => true
  | _ => false

end Trusted.MirSemantics

end
