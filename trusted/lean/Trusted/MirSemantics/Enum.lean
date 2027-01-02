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
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [tp : TargetLayoutProfile]

/-!
# Enum Admission and Value Validation (`Trusted.MirSemantics.Enum`)

Fieldless-enum discriminant rules, value well-formedness (`Val.ty?`,
`checkVal`, `checkArgsMatch`), ZST slot initialization (`liveUninitSlot`), and
pure list/string uniqueness helpers for $M_{\text{anneal}}$.
-/

/-- Check that `x` does not occur in `ys`. -/
noncomputable def natNotElem (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => !Nat.beq x y && natNotElem x ys

/-- Check that all elements of a `List Nat` are pairwise distinct. -/
noncomputable def natListPairwiseNe : List Nat → Bool
  | [] => true
  | x :: xs => natNotElem x xs && natListPairwiseNe xs

/-- Pure structural UTF-8 byte equality on `String`, defined over the locked
foundation primitives (`String.toByteArray`, `Array.toList`, and `List.beq`
over `UInt8`) without expanding `foundation-lock.json` to import
`Init.Data.String.Basic` (`String.decEq`). -/
noncomputable def stringBeq (a b : String) : Bool :=
  List.beq a.toByteArray.data.toList b.toByteArray.data.toList

/-- Check whether `s` has no UTF-8 bytes without comparing against `""`. -/
noncomputable def stringIsEmpty (s : String) : Bool :=
  s.toByteArray.data.toList.isEmpty

/-- Three-way comparison outcome for balanced-tree key ordering. -/
inductive ByteCmp where
  | lt
  | eq
  | gt

/-- Compare two `UInt8` bytes without requiring `Decidable` instances outside
the locked foundation imports. -/
noncomputable def byteCmp (x y : UInt8) : ByteCmp :=
  if Nat.blt x.toNat y.toNat then .lt
  else if Nat.blt y.toNat x.toNat then .gt
  else .eq

/-- Lexicographic byte-list comparison (`ByteCmp`). -/
noncomputable def byteListCmp : List UInt8 → List UInt8 → ByteCmp
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match byteCmp x y with
    | .lt => .lt
    | .gt => .gt
    | .eq => byteListCmp xs ys

/-- Compare two byte lists 8 bytes per recursive call so long equal-prefix
identities stay shallow under `maxRecDepth`. -/
noncomputable def byteListCmp8 : List UInt8 → List UInt8 → ByteCmp
  | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: as,
    b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: bs =>
    match byteCmp a1 b1 with
    | .lt => .lt | .gt => .gt | .eq =>
      match byteCmp a2 b2 with
      | .lt => .lt | .gt => .gt | .eq =>
        match byteCmp a3 b3 with
        | .lt => .lt | .gt => .gt | .eq =>
          match byteCmp a4 b4 with
          | .lt => .lt | .gt => .gt | .eq =>
            match byteCmp a5 b5 with
            | .lt => .lt | .gt => .gt | .eq =>
              match byteCmp a6 b6 with
              | .lt => .lt | .gt => .gt | .eq =>
                match byteCmp a7 b7 with
                | .lt => .lt | .gt => .gt | .eq =>
                  match byteCmp a8 b8 with
                  | .lt => .lt | .gt => .gt | .eq => byteListCmp8 as bs
  | xs, ys => byteListCmp xs ys

/-- Deterministic position-weighted byte checksum over `List UInt8` (unrolled
4 bytes per step). Used purely as a fast comparison pre-key in `IdentityKey`;
any checksum collision falls back to exact `byteListCmp8` comparison. -/
noncomputable def byteListTag (w sum : Nat) : List UInt8 → Nat
  | a1 :: a2 :: a3 :: a4 :: rest =>
    byteListTag (w + 4)
      (sum + w * a1.toNat + (w + 1) * a2.toNat +
        (w + 2) * a3.toNat + (w + 3) * a4.toNat)
      rest
  | a1 :: rest => byteListTag (w + 1) (sum + w * a1.toNat) rest
  | [] => sum

/-- Total comparison key pairing a deterministic checksum tag with the exact
UTF-8 byte sequence. For keys built by `identityKey?` (where
`tag = byteListTag 1 0 bytes`), `k1.bytes = k2.bytes ↔ identityKeyCmp k1 k2 =
.eq`. -/
structure IdentityKey where
  tag : Nat
  bytes : List UInt8

/-- Strict total order comparison over `IdentityKey`: compares `tag` first in
$O(1)$ (`Nat.blt`) and falls back to exact `byteListCmp8` when tags match. -/
noncomputable def identityKeyCmp (a b : IdentityKey) : ByteCmp :=
  if Nat.blt a.tag b.tag then .lt
  else if Nat.blt b.tag a.tag then .gt
  else byteListCmp8 a.bytes b.bytes

/-- Build the canonical `IdentityKey` for a non-empty `identity` string
(`none` on empty string). -/
noncomputable def identityKey? (identity : String) : Option IdentityKey :=
  match identity.toByteArray.data.toList with
  | [] => none
  | bs => some ⟨byteListTag 1 0 bs, bs⟩

/-- Red-Black tree node color for balanced $O(N \log N)$ identity indexing and
uniqueness checking. -/
inductive IdentityRbColor where
  | red
  | black

/-- Balanced Red-Black tree keyed by non-empty `IdentityKey`s with payload
type `α` for $O(\log N)$ uniqueness checking and lookup. -/
inductive IdentityRbTree (α : Type) where
  | empty
  | node :
      IdentityRbColor → IdentityRbTree α → IdentityKey → α →
        IdentityRbTree α → IdentityRbTree α

/-- Okasaki Red-Black rebalance step preserving in-order key sequence. -/
noncomputable def identityRbBalance {α : Type} :
    IdentityRbColor → IdentityRbTree α → IdentityKey → α →
      IdentityRbTree α → IdentityRbTree α
  | .black, .node .red (.node .red a x xv b) y yv c, z, zv, d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, .node .red a x xv (.node .red b y yv c), z, zv, d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, a, x, xv, .node .red (.node .red b y yv c) z zv d =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | .black, a, x, xv, .node .red b y yv (.node .red c z zv d) =>
    .node .red (.node .black a x xv b) y yv (.node .black c z zv d)
  | c, a, x, xv, b => .node c a x xv b

/-- Insert `(k, v)` into `t`, returning `none` if an equal key is already
present. -/
noncomputable def identityRbInsertAux {α : Type} (k : IdentityKey) (v : α) :
    IdentityRbTree α → Option (IdentityRbTree α)
  | .empty => some (.node .red .empty k v .empty)
  | .node c l x xv r =>
    match identityKeyCmp k x with
    | .lt =>
      match identityRbInsertAux k v l with
      | none => none
      | some l' => some (identityRbBalance c l' x xv r)
    | .eq => none
    | .gt =>
      match identityRbInsertAux k v r with
      | none => none
      | some r' => some (identityRbBalance c l x xv r')

/-- Balanced insert returning `none` on collision and recoloring the root
black. -/
noncomputable def identityRbInsert {α : Type} (k : IdentityKey) (v : α)
    (t : IdentityRbTree α) : Option (IdentityRbTree α) :=
  match identityRbInsertAux k v t with
  | none => none
  | some .empty => some .empty
  | some (.node _ l x xv r) => some (.node .black l x xv r)

/-- Insert `(identity, v)` into `t`, returning `none` if `identity` is empty
or already present in `t`. -/
noncomputable def identityRbInsertByKey {α : Type} (identity : String)
    (v : α) (t : IdentityRbTree α) : Option (IdentityRbTree α) :=
  match identityKey? identity with
  | none => none
  | some k => identityRbInsert k v t

/-- Bind helper over `Option (IdentityRbTree α)` for chaining insertions. -/
noncomputable def identityRbInsertByKeyOpt {α : Type} (identity : String)
    (v : α) : Option (IdentityRbTree α) → Option (IdentityRbTree α)
  | none => none
  | some t => identityRbInsertByKey identity v t

/-- Single-pass balanced-tree builder unrolled 4 entries per recursive step so
crates with hundreds of items remain well within Lean's default
`maxRecDepth`, returning `none` if any `keyOf item` is empty or duplicated. -/
noncomputable def identityRbBuildAux {α β : Type} (keyOf : β → String)
    (valOf : β → α) : List β → IdentityRbTree α → Option (IdentityRbTree α)
  | [], t => some t
  | [x1], t => identityRbInsertByKey (keyOf x1) (valOf x1) t
  | [x1, x2], t =>
    identityRbInsertByKeyOpt (keyOf x2) (valOf x2)
      (identityRbInsertByKey (keyOf x1) (valOf x1) t)
  | [x1, x2, x3], t =>
    identityRbInsertByKeyOpt (keyOf x3) (valOf x3)
      (identityRbInsertByKeyOpt (keyOf x2) (valOf x2)
        (identityRbInsertByKey (keyOf x1) (valOf x1) t))
  | x1 :: x2 :: x3 :: x4 :: rest, t =>
    match identityRbInsertByKeyOpt (keyOf x4) (valOf x4)
        (identityRbInsertByKeyOpt (keyOf x3) (valOf x3)
          (identityRbInsertByKeyOpt (keyOf x2) (valOf x2)
            (identityRbInsertByKey (keyOf x1) (valOf x1) t))) with
    | none => none
    | some t' => identityRbBuildAux keyOf valOf rest t'

/-- Look up `k` inside an `IdentityRbTree α`. -/
noncomputable def identityRbLookupAux {α : Type} (k : IdentityKey) :
    IdentityRbTree α → Option α
  | .empty => none
  | .node _ l x v r =>
    match identityKeyCmp k x with
    | .lt => identityRbLookupAux k l
    | .eq => some v
    | .gt => identityRbLookupAux k r

/-- Look up the unique payload for `identity` in `t` in $O(\log N)$
comparisons. -/
noncomputable def identityRbLookup {α : Type} (t : IdentityRbTree α)
    (identity : String) : Option α :=
  match identityKey? identity with
  | none => none
  | some k => identityRbLookupAux k t

/-- Single-pass balanced-tree uniqueness check over `Body` identities. -/
noncomputable def bodiesHaveUniqueIdentitiesAux (bs : List Body)
    (t : IdentityRbTree Unit) : Bool :=
  (identityRbBuildAux
    (fun (b : Body) => b.identity) (fun _ => ()) bs t).isSome

/-- Extend or truncate an in-memory scalar enum tag `tagBits` of primitive
representation `(tagW, tagS)` to the enum's discriminant bit width `discrW`,
matching `read_discriminant` (`int_to_int_or_float`) in
`compiler/rustc_const_eval/src/interpret/discriminant.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.Discriminant.readDiscriminant`
(`vendor/lean-miri/Miri/Interpreter/Discriminant.lean`):

> "let discr_val = self.int_to_int_or_float(&tag_val, discr_layout).unwrap();
> let discr_bits = discr_val.to_scalar().to_bits(discr_layout.size)?;" -/
noncomputable def tagBitsToDiscrBits (tagW : IntWidth) (tagS : Bool)
    (discrW : IntWidth) (tagBits : BitVec 128) : BitVec 128 :=
  let extended :=
    if tagS then
      bvOfInt 128 (signExtendBits tagW tagBits)
    else
      truncateBits tagW tagBits
  truncateBits discrW extended

/-- Check that a fieldless enum descriptor `ety : EnumTy` is statically
well-formed:
1. `ety.discriminants` is non-empty and has fewer than $2^{32}$ variants,
   matching `lean-miri`'s `< 2^32` variant-index bound (used on `Niche`
   paths in `vendor/lean-miri/Miri/Interpreter/Discriminant.lean`). In `rustc`,
   `rustc_abi::VariantIdx` (`rustc_index::newtype_index!` in
   `compiler/rustc_abi/src/layout.rs`, with default `max` value `0xFFFF_FF00`
   supplied by `compiler/rustc_index_macros/src/newtype.rs:98`,
   `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) caps variant
   indices at `0xFFFF_FF00`; the small extra admitted range
   `[0xFFFF_FF01, 2^32)` cannot occur in real `rustc` MIR:

   > "rustc_index::newtype_index! {
   >     ...
   >     pub struct VariantIdx {
   >         /// Equivalent to `VariantIdx(0)`.
   >         const FIRST_VARIANT = 0;
   >     }
   > }"

2. Every entry `d ∈ ety.discriminants` fits unsigned in `ety.discrWidth`
   (`d < Nat.pow 2 ety.discrWidth.bitWidth`, matching `Discr.val` in
   `compiler/rustc_middle/src/ty/util.rs`).
3. All entries in `ety.discriminants` are pairwise distinct, matching the Rust
   Reference (`src/items/enumerations.md`, `rust-lang/reference`
   `a286e1ecb8ce193d50056e4bb042eea9b23876ef`):

   > "It is an error when two variants share the same discriminant."

4. `ety.tagRepr` accurately encodes every declared discriminant:
   - `.zeroSized` requires exactly 1 variant (`Variants::Single { index: 0 }`);
   - `.scalar tagW tagS` requires that truncating each `d` to `tagW` and
     re-extending via `tagBitsToDiscrBits tagW tagS ety.discrWidth` recovers
     `d` losslessly (`TagEncoding::Direct` in `tag_for_variant` /
     `read_discriminant`). -/
noncomputable def enumAdmitted (ety : EnumTy) : Bool :=
  !ety.discriminants.isEmpty &&
    Nat.blt ety.discriminants.length (Nat.pow 2 32) &&
    ety.discriminants.all
      (fun d => Nat.blt d (Nat.pow 2 ety.discrWidth.bitWidth)) &&
    natListPairwiseNe ety.discriminants &&
    match ety.tagRepr with
    | .zeroSized => Nat.beq ety.discriminants.length 1
    | .scalar tagW tagS =>
      ety.discriminants.all (fun d =>
        let dBits := BitVec.ofNat 128 d
        tagBitsToDiscrBits tagW tagS ety.discrWidth
          (truncateBits tagW dBits) == dBits)

/-- Check whether `ety` is an admitted 0-byte ZST 1-variant fieldless enum
(`Variants::Single { index: 0 }`). -/
noncomputable def isZstEnumTy (ety : EnumTy) : Bool :=
  match ety.tagRepr with
  | .zeroSized => enumAdmitted ety
  | .scalar _ _ => false

/-- Linear search from `idx` for the unique variant index whose declared
discriminant bit pattern equals `discrBits`. -/
noncomputable def findDiscrVariantAux (idx : Nat) (discrBits : BitVec 128) :
    List Nat → Option Nat
  | [] => none
  | d :: ds =>
    if BitVec.ofNat 128 d == discrBits then
      some idx
    else
      findDiscrVariantAux (idx + 1) discrBits ds

/-- Resolve a `discrWidth`-truncated discriminant bit pattern `discrBits` to its
0-based declaration variant index in `ds`, matching
`adt.discriminants(*self.tcx).find(|(_, var)| var.val == discr_bits)` in
`read_discriminant` (`compiler/rustc_const_eval/src/interpret/discriminant.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def findDiscrVariant? (discrBits : BitVec 128)
    (ds : List Nat) : Option Nat :=
  findDiscrVariantAux 0 discrBits ds

/-- Whether `n` is a Unicode scalar value, the values of Rust's `char`
(`src/types/char.md`, `rust-lang/reference`
`a286e1ecb8ce193d50056e4bb042eea9b23876ef`):

> "A value of type `char` is represented as a 32-bit unsigned word in the
> 0x0000 to 0xD7FF or 0xE000 to 0x10FFFF range. It is immediate [undefined
> behavior] to create a `char` that falls outside this range."

This is the check `Miri.Memory.ScalarInt.toChar`
(`vendor/lean-miri/Miri/Memory/ScalarInt.lean`) applies. -/
noncomputable def isUnicodeScalar (n : Nat) : Bool :=
  Nat.ble n 0x10ffff && !(Nat.ble 0xd800 n && Nat.ble n 0xdfff)

/-- The `i8` tag bit pattern of a `core::cmp::Ordering` value: `255` (`-1_i8`)
for `Less`, `0` for `Equal`, and `1` for `Greater`
(`library/core/src/cmp.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "// It has no special behavior, but does require that the three variants
> // `Less`/`Equal`/`Greater` remain `-1_i8`/`0_i8`/`+1_i8` respectively." -/
noncomputable def orderingTagBits : OrderingVal → Nat
  | .less => 255
  | .equal => 0
  | .greater => 1

/-- The `core::cmp::Ordering` value whose `i8` tag bit pattern is `bits`
(`orderingTagBits`), or `none` for any other bit pattern (an invalid tag). -/
noncomputable def orderingOfTagBits (bits : Nat) : Option OrderingVal :=
  if Nat.beq bits 255 then
    some .less
  else if Nat.beq bits 0 then
    some .equal
  else if Nat.beq bits 1 then
    some .greater
  else
    none

/-- Whether `ty` is the `(T, bool)` result type `.tuple [.int w s, .bool]` of
`BinOp::{Add,Sub,Mul}WithOverflow` on an integer `T`
(`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Like `Add`, but returns `(T, bool)` of both the wrapped result
> and a bool indicating whether it overflowed."

These are the only tuple types that $M_{\text{anneal}}$ executes. -/
noncomputable def isOverflowPairTy : MirTy → Bool
  | .tuple [.int _ _, .bool] => true
  | _ => false

namespace Val

/-- Intrinsic type and well-formedness of a runtime value `Val`: returns
`some ty` iff `v` is a well-formed scalar, boolean, `char`, `Ordering`, unit,
fieldless enum, or overflow-pair value of type `ty`. An overflow pair
`.tuple [.scalar sv, .bool b]` has type `.tuple [.int sv.width sv.signed,
.bool]` (`isOverflowPairTy`); every other tuple has no type. -/
noncomputable def ty? : Val → Option MirTy
  | .scalar sv => if sv.wf then some (.int sv.width sv.signed) else none
  | .bool _ => some .bool
  | .char _ => some .char
  | .ordering _ => some .ordering
  | .unit => some .unit
  | .enumVal ety v =>
    if enumAdmitted ety && Nat.blt v ety.discriminants.length then
      some (.enum ety)
    else
      none
  | .tuple [.scalar sv, .bool _] =>
    if sv.wf then some (.tuple [.int sv.width sv.signed, .bool]) else none
  | _ => none

end Val

/-- Check that runtime value `v` has a well-formed intrinsic type equal to
`ty`. -/
noncomputable def checkVal (v : Val) (ty : MirTy) : Bool :=
  match v.ty? with
  | some vTy => MirTy.beq vTy ty
  | none => false

/-- Check that argument list `vs` matches parameter type list `tys` in length
and element types. -/
noncomputable def checkArgsMatch : List Val → List MirTy → Bool
  | [], [] => true
  | v :: vs, ty :: tys => checkVal v ty && checkArgsMatch vs tys
  | _, _ => false

/-- Check whether `ty` belongs to the supported local-variable type fragment
(`.bool`, `.int`, `.char`, `.ordering`, `.unit`, uninhabited `.never`,
admitted fieldless `.enum`, or an overflow pair `.tuple [.int w s, .bool]`).
The fragment is wider than the name suggests; downstream proof modules refer
to the predicate by this name. -/
noncomputable def isSupportedScalarOrUnitTy : MirTy → Bool
  | .bool | .int _ _ | .char | .ordering | .unit | .never => true
  | .enum ety => enumAdmitted ety
  | .tuple fs => isOverflowPairTy (.tuple fs)
  | _ => false

/-- Initial state of a newly live local slot of type `ty`:
In `rustc_const_eval`
(`compiler/rustc_const_eval/src/interpret/discriminant.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and `lean-miri`
(`Miri/Interpreter/Immediate.lean`, `OperandMachine.lean`, and
`Discriminant.lean`), an inhabited 0-byte ZST (`MirTy.unit` or an admitted
`.zeroSized` 1-variant fieldless enum `Variants::Single { index: 0 }`) requires
zero initialized bytes in memory:

> "Variants::Single { index } => {
>     if op.layout().is_uninhabited() {
>         ...
>         throw_ub!(UninhabitedEnumVariantRead(Some(index)));
>     }
>     ...
>     return interp_ok(index);
> }"

Accordingly, live `.unit` locals start inhabited by `Val.unit` and live
`.zeroSized` fieldless enum locals start inhabited by `Val.enumVal ety 0` (and
`Operand.move` preserves their inhabited ZST value). All other local types
start uninitialized (`.immediate none`). -/
noncomputable def liveUninitSlot : MirTy → LocalSlot
  | .unit => .immediate (some .unit)
  | .enum ety =>
    if isZstEnumTy ety then .immediate (some (.enumVal ety 0))
    else .immediate none
  | _ => .immediate none

/-- Check whether `ty : MirTy` has a primitive-readable
`BackendRepr.Scalar (.Initialized ..)` or `BackendRepr.ScalarPair` layout in
`Miri.Interpreter.MemoryOperand.readImmediate`
(`Miri/Interpreter/MemoryOperand.lean`): `bool`, integers, `char`, and
overflow pairs. Fieldless enums and `Ordering` are not, because their layouts
in $M_{\text{ref}}$ mark the tag scalar `.Union` (see
`Trusted.Correspondence.refEnumLayoutData`). -/
noncomputable def isPrimitiveReadableTy : MirTy → Bool
  | .bool | .int _ _ | .char => true
  | .tuple fs => isOverflowPairTy (.tuple fs)
  | _ => false

/-- Check whether `ty` is an integer-like cast source (an integer, `bool`, or
`char`), the source types that `CastKind::IntToInt` admits in
`compiler/rustc_const_eval/src/interpret/cast.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.Cast.cast`:

> "match sourceKind with
> | .integer _ | .boolean | .character => pure ()
> | _ => invalid \"IntToInt/IntToFloat source type is not integer-like\""
> (`vendor/lean-miri/Miri/Interpreter/Cast.lean`) -/
noncomputable def isIntLikeTy : MirTy → Bool
  | .bool | .int _ _ | .char => true
  | _ => false

/-! ## Profile v2 Value and Type Predicates -/

/- Profile v2 static local and pointee type admission and runtime value checks.
-/

/-- A handle is a sized, fieldless view of a nonempty allocation slot.
The adapter checks rustc's layout. As with struct layouts, bound the shift
before computing the alignment. -/
noncomputable def opaqueHandleAdmitted (l : StructLayout) : Bool :=
  l.fieldOffsets.isEmpty && Nat.blt 0 l.size &&
  Nat.blt l.size tp.objSizeBound && Nat.ble l.alignLog2 29 &&
  Nat.beq (Nat.mod l.size (Nat.pow 2 l.alignLog2)) 0

/-- Return `true` when `MirTy.simd elem lanes alignLog2` has a valid packed
fixed-width SIMD layout with zero trailing padding: `1 ≤ lanes ≤ 32768`
(`rustc` `MAX_SIMD_LANES`), byte size below `tp.objSizeBound`
(`TargetDataLayout::obj_size_bound`), alignment at least the lane's
alignment and at most `2^29` (`rustc_abi::Align::MAX`), and byte size a
multiple of alignment. -/
noncomputable def simdAdmitted (elem : SimdElemTy)
    (lanes alignLog2 : Nat) : Bool :=
  let size := lanes * elem.byteSize
  Nat.blt 0 lanes &&
    Nat.ble lanes 32768 &&
    Nat.blt size tp.objSizeBound &&
    Nat.ble elem.alignLog2 alignLog2 &&
    Nat.ble alignLog2 29 &&
    Nat.beq (Nat.mod size (Nat.pow 2 alignLog2)) 0

/-- Validate a single SIMD lane value `v` against `elem : SimdElemTy`. -/
noncomputable def checkSimdLaneVal : SimdElemTy → Val → Bool
  | .int w s, .scalar sv => checkVal (.scalar sv) (.int w s)
  | .float w, .scalar sv => checkVal (.scalar sv) (.int w.bitsWidth false)
  | _, _ => false

mutual
  /-- Whether `ty` contains a `MirTy.fnPtr` anywhere in its runtime value
  representation (so its encoded bytes may carry reserved symbolic provenance
  `some 0` or data provenance under `tbValBytesProvOk`). -/
  noncomputable def tyHasFnPtrV2 : MirTy → Bool
    | .fnPtr _ => true
    | .array e _ | .option e | .recAdt _ e | .unsafeCell e => tyHasFnPtrV2 e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasFnPtrV2 fs
    | _ => false

  noncomputable def tyListHasFnPtrV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasFnPtrV2 t || tyListHasFnPtrV2 ts
end

/-- Return `true` when `ty` is a provenance-free atomic scalar element (`bool`
or primitive integer). -/
noncomputable def isAtomicDataElemTyV2 : MirTy → Bool
  | .bool | .int _ _ => true
  | _ => false

mutual
  /-- Return `true` when `ty` is a fixed-size data type (without nested
  references or raw pointers) whose memory layout and byte representation are
  modeled in Profile v2: Profile v1 scalar types other than overflow pairs,
  admitted fieldless enums, admitted packed SIMD vectors, fixed-size arrays,
  structs, and payload enums whose fields/variants are all data types. (A
  struct or payload enum must also have a valid layout, `layoutOfTyV2`, before
  any memory access at its type.)

  A union must not have a field containing a function pointer
  (`tyListHasFnPtrV2`). Writing a reified function pointer (reserved symbolic
  provenance `some 0`, offset `callee + 1`) into one field and reading another
  field as an integer would observe the symbolic body index rather than the
  address Miri reports. -/
  noncomputable def isSupportedV2DataTy : MirTy → Bool
    | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _ => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .array elem _ => isSupportedV2DataTy elem
    | .struct_ _ fs => isSupportedV2DataTyList fs
    | .union_ _ fs =>
      !fs.isEmpty && isSupportedV2DataTyList fs && !tyListHasFnPtrV2 fs
    | .adtEnum _ vs => isSupportedV2DataTyList vs
    | .unsafeCell inner => isSupportedV2DataTy inner
    | .atomic inner => isAtomicDataElemTyV2 inner
    | ty => !isOverflowPairTy ty && isSupportedScalarOrUnitTy ty

  noncomputable def isSupportedV2DataTyList : List MirTy → Bool
    | [] => true
    | t :: ts => isSupportedV2DataTy t && isSupportedV2DataTyList ts
end

/-- Return `true` when `ty` belongs to the Profile v2 structural `PartialEq`
fragment (`bool`, integers, `char`, `()`, `Ordering`, and fixed-size arrays
thereof), excluding user-defined `enum`s whose `PartialEq` impl may be
non-structural (`library/core/src/marker.rs` and `library/core/src/cmp.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "StructuralPartialEq for
>     usize, u8, u16, u32, u64, u128,
>     isize, i8, i16, i32, i64, i128,
>     bool,
>     char,
>     ...
>     (),
>     {T, const N: usize} [T; N],"
> "#[derive_const(Clone, Eq, PartialOrd, Ord, PartialEq)]
> ...
> pub enum Ordering {" -/
noncomputable def isArrayEqElemSupported : MirTy → Bool
  | .bool | .int _ _ | .char | .unit | .ordering => true
  | .array elem _ => isArrayEqElemSupported elem
  | _ => false

/-- Return `true` when `inner` uses `rustc` `TagEncoding::Direct` with fixed
layout (scalar integers and raw pointers; no niche packing inside
`Option<inner>`, and no `#[repr(Rust)]` tuple or range reordering). -/
noncomputable def isNicheFreeOptionPayloadV2 : MirTy → Bool
  | .int _ _ | .rawPtr _ _ => true
  | _ => false

/-- Capture checks the null data-pointer niche on these two shared
references. Only the ordinary profile stores this shortened encoding.
Tree Borrows keeps rustc's full enum layout and its payload facts. -/
noncomputable def isSharedNicheV2 : MirTy → Bool
  | .ref .shared (.int .isize false)
  | .ref .shared (.slice (.int .i8 false)) => true
  | _ => false

noncomputable def isSharedOptionV2 : MirTy → Bool
  | .option inner => isSharedNicheV2 inner
  | _ => false

/-- Payloads with a dedicated representation, including the iterator
pairs below. Only selected payloads have a memory layout. Keep
`isImmediateOptionPayloadV2` out of layout and iterator checks. -/
noncomputable def isOptionPayloadSupportedV2 (inner : MirTy) : Bool :=
  match inner with
  | .unit | .bool => true
  | .ref _ (.ref _ _) => false
  | .ref _ .fmtFormatter => false
  | .ref _ _ => true
  -- Enumerate and Zip payloads are immediate-only. isSizedNoRefV2Ty
  -- excludes them from the addressable Option layout. An enumerated
  -- ChunksExact yields whole chunks, (usize, &[T]).
  | .tuple [.int .isize false, .ref .shared (.slice e)]
  | .tuple [.int .isize false, .ref _ e] => isArrayEqElemSupported e
  | .tuple [.ref _ e, .ref _ f] => isArrayEqElemSupported e && isArrayEqElemSupported f
  | .tuple [.tuple [.ref _ e, .ref _ f], .ref _ g] =>
    isArrayEqElemSupported e && isArrayEqElemSupported f && isArrayEqElemSupported g
  | _ => isNicheFreeOptionPayloadV2 inner

/-- Return `true` when an `Option<&pt>` may be stored in memory, with `None` in
the reference's null niche (`layoutOfTyV2`, `encodeOptionRefV2`). An
`Option<&&T>` or `Option<&dyn Trait>` has no modeled layout. -/
noncomputable def isOptionRefPointeeV2 : MirTy → Bool
  | .ref _ _ | .fmtFormatter | .dynTrait _ => false
  | _ => true

/-- The owners of the ids of struct types. Capture gives a type a number of 32
bits, the digest of its name, and adds the first id of the range of its owner.
So a rule of the model for the types of one owner does not hold for a type of
another one, whatever their names are (`canary_structIdRanges_exact`).
`StructIdRange` in `trusted/rustc-capture/src/ir/struct_ids.rs` is the same
table, and `StructTy::lean_data_id` in `types.rs` next to it picks the owner.

Only the rules for the cursors that no other model than Tree Borrows has ask for
no more than an id that is not `plain`, and for the fields of the cursor
(`isPairCursorTb`, `isCowCursorTb`, `isIndexMapTb`, `isByteIterTb`,
`isByteZipTb`, `isPrefixCursorTb`). No type of another owner has the fields of a
cursor or of an iterator state: a `String` has only a `Vec`, an `Arc<[u8]>` only
a raw pointer, unread storage nothing, a vector view a reference to such storage
next to a `Vec`, and an `Enumerate` an iterator before its count. That follows
from how capture makes these types. `lean_data_id` does not check it: it goes by
the name that capture gives a type, and has a range for every one.

- `plain`: structs, tuples, and closures without rules of their own.
- `iteratorState`: the private states of iterators (`isIteratorStateV2`, and
  `isPrivateIteratorTy` under Tree Borrows).
- `ownedBytes`: `String` and `Arc<[u8]>`, which have the first two ids of the
  range (`isOwnedStringV2`, `byteArcSlotTb`).
- `unreadStorage`: a stand-in for a field that no step reads, and `vectorView`:
  a struct whose other fields have one, both under Tree Borrows only
  (`isVectorViewTb`).
- `enumerate`: an `Enumerate` that the library's own methods run on
  (`isEnumerateV2`).
- `serviceArc`: a page-store handle with a checked payload layout.
- `storedPair`: byte-slice pairs, distinct from private zip cursors. -/
inductive StructIdRangeV2 where
  | plain
  | iteratorState
  | ownedBytes
  | unreadStorage
  | vectorView
  | enumerate
  | serviceArc
  | storedPair

/-- The first id of a range. -/
noncomputable def StructIdRangeV2.start : StructIdRangeV2 → Nat
  | .plain => 0
  | .iteratorState => 4294967296
  | .ownedBytes => 8589934592
  | .unreadStorage => 12884901888
  | .vectorView => 17179869184
  | .enumerate => 21474836480
  | .serviceArc => 25769803776
  | .storedPair => 30064771072

/-- Return `true` when `id` is one of the `2^32` ids of the range `r`. -/
noncomputable def StructIdRangeV2.has (r : StructIdRangeV2) (id : Nat) : Bool :=
  Nat.ble r.start id && Nat.blt id (r.start + 4294967296)

/-- A stored pair can have the same fields as a zip cursor. Test
the entire range instead of only its lower bound. -/
noncomputable def sliceIteratorIdV2 (id : Nat) : Bool :=
  StructIdRangeV2.iteratorState.has id

noncomputable def isPathElement : MirTy → Bool
  | .struct_ l [.opaqueHandle h, .int .isize false] =>
    Nat.ble l.id 4294967295 && opaqueHandleAdmitted h
  | _ => false

/-- Private Zip of shared path slices. Capture checks the two
iterator offsets and the specialization's index and length. -/
noncomputable def isPathZip : MirTy → Bool
  | .struct_ l (.ref m (.slice e) :: .ref n (.slice f) :: .int w s :: rest) =>
    sliceIteratorIdV2 l.id &&
      match m, n, w, s, rest, l with
      | .shared, .shared, .isize, false, [.int .isize false],
          ⟨_, 48, 3, [0, 16, 32, 40]⟩ => isPathElement e && MirTy.beq e f
      | _, _, _, _, _, _ => false
  | _ => false

/-- Capture uses the namespace `StructIdRangeV2.iteratorState` for private
slice iterator cursors. Ordinary structs with identical fields must never
acquire iterator operations or be subject to cursor restrictions. The states
with a usize are, in order, Enumerate of Iter or IterMut (slice, count),
ChunksExact (slice, width, marker), and Enumerate of ChunksExact (slice,
width, count). Windows keeps a nonzero width, distinguishing its
overlapping slices from the (slice, count) state of Enumerate. A path zip
retains two indices next to its shared slices. A local, or a
reference in one, has only states whose slices have elements that a slice
reference may have (`isIteratorTyV2`, `isRefDataTyV2`). -/
noncomputable def isSliceIteratorState : MirTy → Bool
  | .struct_ l [.ref _ (.slice _)]
  | .struct_ l [.ref .shared (.slice (.int .isize false)), .nonZero .isize false]
  | .struct_ l [.ref _ (.slice _), .int .isize false]
  | .struct_ l [.ref .shared (.slice _), .int .isize false, .unit]
  | .struct_ l [.ref .shared (.slice _), .int .isize false, .int .isize false]
  | .struct_ l [.ref _ (.slice _), .ref _ (.slice _)]
  | .struct_ l [.ref _ (.slice _), .ref _ (.slice _), .ref _ (.slice _)] =>
    StructIdRangeV2.iteratorState.has l.id
  | t => isPathZip t

/-- The slice iterator states that every model of Profile v2 has: those over
scalars, arrays of them, and `Range<usize>`. The sequential model has the
others, too (`isSliceIteratorState`). -/
noncomputable def isScalarIteratorState : MirTy → Bool
  | .struct_ l [.ref .shared (.slice (.range (.int .isize false)))]
  | .struct_ l [.ref .shared (.slice (.int .isize false)), .nonZero .isize false] =>
    StructIdRangeV2.iteratorState.has l.id
  | .struct_ l [.ref _ (.slice e)]
  | .struct_ l [.ref _ (.slice e), .int .isize false]
  | .struct_ l [.ref .shared (.slice e), .int .isize false, .unit]
  | .struct_ l [.ref .shared (.slice e), .int .isize false, .int .isize false] =>
    StructIdRangeV2.iteratorState.has l.id && isArrayEqElemSupported e
  | .struct_ l [.ref _ (.slice e), .ref _ (.slice f)] =>
    StructIdRangeV2.iteratorState.has l.id && isArrayEqElemSupported e && isArrayEqElemSupported f
  | .struct_ l [.ref _ (.slice e), .ref _ (.slice f), .ref _ (.slice g)] =>
    StructIdRangeV2.iteratorState.has l.id && isArrayEqElemSupported e &&
      isArrayEqElemSupported f && isArrayEqElemSupported g
  | _ => false

/-- The item type of `ty` and the length of its array if it is the private state
of a `core::array::IntoIter`, whose id is in the same range as that of a slice
iterator. The fields are the indices of the next item and of the end of the
items, and the array. The array keeps an item that has been returned, and
nothing drops the others. So the items are plain data. -/
noncomputable def arrayIterItemsV2 : MirTy → Option (MirTy × Nat)
  | .struct_ l [.int .isize false, .int .isize false, .array elem n] =>
    if StructIdRangeV2.iteratorState.has l.id && isSupportedV2DataTy elem then some (elem, n)
    else none
  | _ => none

/-- The item type of `ty` if it is the private state of an
`alloc::vec::IntoIter`, whose id is in the same range as that of a slice
iterator. The fields are the `Vec` that it was made from, whose length is the
end of the items, the index of the next item, and a marker for the item type.

The element type of the `Vec` is padding of the size and alignment of an item,
because the buffer keeps the bytes of an item that has moved out of it. So the
state by itself claims no item. An item is checked when it moves out
(`Trusted.MirSemantics.vecIterNextValue`), and the items that are left have
their drop glue run before the buffer is freed (`dropGlueV2`). -/
noncomputable def vecIterItemV2 : MirTy → Option MirTy
  | .struct_ l [.vec (.struct_ _ []), .int .isize false, .array elem 0] =>
    if StructIdRangeV2.iteratorState.has l.id then some elem else none
  | _ => none

/-- The item type of `ty` if it is the private state of an
`alloc::vec::Drain`. The fields are the `Vec` that it drains, which holds the
elements before the items, the indices of the next item and of the end of the
items, and the number of elements after that. As for a `vec::IntoIter`, the
state claims none of the items, nor of the elements after them. -/
noncomputable def drainItemV2 : MirTy → Option MirTy
  | .struct_ l [.ref .mut (.vec elem), .int .isize false, .int .isize false,
      .int .isize false] =>
    if StructIdRangeV2.iteratorState.has l.id then some elem else none
  | _ => none

/-- IntoIter and Map with a function item. As with isOwnedKeyCursor,
the position is always the start of the buffer at this boundary.
Only the consuming collect operation can advance this iterator. -/
noncomputable def isFrameCursor : MirTy → Bool
  | .struct_ l (.vec e :: rest) =>
    isPathElement e && (match rest, l with
      | [], ⟨_, 32, 3, [0]⟩ | [.fnDef _], ⟨_, 32, 3, [0, 24]⟩ => true
      | _, _ => false) && sliceIteratorIdV2 l.id
  | _ => false

/-- Return `true` when `ty` is the private state of an iterator that moves its
items out of an array (`arrayIterItemsV2`, but for items of any type) or the
buffer of a `Vec` (`vecIterItemV2`, `drainItemV2`, or a path buffer with the
layout recognized by `isFrameCursor`). -/
noncomputable def isOwningIteratorV2 : MirTy → Bool
  | .struct_ l [.int .isize false, .int .isize false, .array _ _] =>
    StructIdRangeV2.iteratorState.has l.id
  | ty => (vecIterItemV2 ty).isSome || (drainItemV2 ty).isSome || isFrameCursor ty

/-- Return `true` when `ty` is an `Enumerate` that the library's own methods
run on (`library/core/src/iter/adapters/enumerate.rs:18-21`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub struct Enumerate<I> {
>     iter: I,
>     count: usize,
> }"

Capture marks one by its id (`StructIdRangeV2.enumerate`). An `Enumerate` over a
slice iterator or a `ChunksExact` has a private state instead
(`isSliceIteratorState`). -/
noncomputable def isEnumerateV2 : MirTy → Bool
  | .struct_ l [_, .int .isize false] => StructIdRangeV2.enumerate.has l.id
  | _ => false

/-- Return `true` when `ty` is an `Enumerate` (`isEnumerateV2`), or the private
state of one or of a `ChunksExact`, which has a number next to the slice that is
left. A value of the type can have any number, but the library makes no state
with a width of 0, nor one whose count the items that are left take beyond
`usize::MAX` (`Trusted.MirSemantics.makeSliceIterator`,
`Trusted.MirSemantics.sliceIteratorStep`). -/
noncomputable def isCountingIteratorV2 (ty : MirTy) : Bool :=
  isEnumerateV2 ty ||
    isSliceIteratorState ty &&
      match ty with
      | .struct_ _ [_, .int _ _] | .struct_ _ [_, .int _ _, _] => true
      | _ => false

/-- Return `true` when `ty` is the private state of a slice iterator
(`isSliceIteratorState`) or of an iterator that owns its items
(`isOwningIteratorV2`). Its logical fields, such as the slice that is left,
stand for the pointers that the library keeps, so only the contracts of the
iterator's operations may use them. -/
noncomputable def isIteratorStateV2 (ty : MirTy) : Bool :=
  isSliceIteratorState ty || isOwningIteratorV2 ty

/-- Special mutable iterator receivers, including the private adapter
states. The plain half-open usize range also has an owned representation
for borrowed range lists and ExactSizeIterator::len. `isIteratorTyV2` adds the
iterators that only the sequential model has. -/
noncomputable def isIteratorReceiverV2 : MirTy → Bool
  | .range (.int .isize false)
  | .struct_ _ [.range (.int .isize false)] => true
  | ty => isScalarIteratorState ty

mutual
  /-- Two levels of references include a shared niche inside an
  addressable Option. Keep these slots internal, even when wrapped.
  The signature check in `bodyHasNestedRefSignatureV2` permits only
  the specific shared slots whose provenance the entry, ownership
  and return rules follow. -/
  noncomputable def tyHasNestedRefV2 : MirTy → Bool
    | .ref _ (.ref _ _) | .ref _ (.option (.ref _ _)) => true
    | .ref .mut pt => isScalarIteratorState pt
    | .tuple fs | .struct_ _ fs | .adtEnum _ fs => tyListHasNestedRefV2 fs
    | .array elem _ => tyHasNestedRefV2 elem
    | .option inner | .unsafeCell inner => tyHasNestedRefV2 inner
    | _ => false

  noncomputable def tyListHasNestedRefV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasNestedRefV2 t || tyListHasNestedRefV2 ts
end

/-- Return `true` when `ty` is a sized Profile v2 pointee or slice-element type
containing no nested references or raw pointers and having a fixed, guaranteed
ABI representation across `rustc` field optimizations, so flat 1-level
`refValidInMem` and `refsStayInCallerMem` remain sound without modeling
`#[repr(Rust)]` field permutation or recursive pointer chasing.

All tuples (`OverflowPair` and general `.tuple`) and `Range`/`RangeTo`/
`RangeFrom` return `false` here. The separately layout-checked
`Range<usize>` case is admitted through `isOwnedDataTyV2`.
`rustc` lays out tuples and `#[repr(Rust)]` structs
via `univariant` (`compiler/rustc_ty_utils/src/layout.rs:571-575` and
`compiler/rustc_abi/src/layout.rs:1111-1120`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), which reorders fields:

> "ty::Tuple(tys) => {
>     ...
>     univariant(tys, kind)?
> }"
> "let optimize_field_order = !repr.inhibit_struct_field_reordering();
> ...
> if optimize_field_order && fields.len() > 1 {"

`library/core/src/ops/range.rs:82,197,281` declares `Range`, `RangeFrom`,
and `RangeTo` without `#[repr(C)]`, so their in-memory layout is also governed
by `univariant`. `.option inner` additionally requires
`isOptionPayloadSupportedV2 inner` so unmodeled nested options such as
`&Option<Option<u8>>` fail closed. Structs also return `false` here: their
layout comes from `rustc` (`Trusted.MirAst.StructLayout`), and
`isSupportedV2PointeeTy` admits them through `isSupportedV2DataTy`. -/
noncomputable def isSizedNoRefV2Ty : MirTy → Bool
  | .bool | .int _ _ | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _
  | .char | .ordering | .unit | .never => true
  | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
  | .enum ety => enumAdmitted ety
  | .option inner => isSizedNoRefV2Ty inner && isOptionPayloadSupportedV2 inner
  | .tuple _ | .array _ _ | .vec _ | .box _ | .ref _ _ | .rawPtr _ _ | .slice _
  | .unsupported
  | .str
  | .rangeTo _
  | .rangeFrom _
  | .range _
  | .struct_ _ _
  | .recAdt _ _
  | .recSelf _
  | .adtEnum _ _
  | .dynTrait _
  | .dynMetadata _
  | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
  | .union_ _ _
  | .unsafeCell _
  | .atomic _ => false

mutual
  /-- Return `true` when `ty` is structurally inhabited in Rust (has at least
  one valid runtime value):
  - `.never`, `.unsupported`, and unsized `.slice` and `.str` have no value
    (`false`);
  - `.enum ety`: inhabited iff `enumAdmitted ety` (which requires
    `!ety.discriminants.isEmpty`);
  - `.array elem n`: `[T; 0]` is inhabited by `Val.array []` even when `T` is
    uninhabited (`[!; 0]`), whereas `[T; n + 1]` requires
    `isInhabitedV2Ty elem`;
  - `.tuple fs` and `.struct_ _ fs`: inhabited iff every field type is
    inhabited, and `.recAdt _ defn` iff `defn` is (its back edges `.recSelf`
    count as inhabited);
  - `.adtEnum _ vs`: inhabited iff some variant's payload struct is, as
    `rustc` treats an enum;
  - `.option _`: always inhabited by `None` (`Val.optionVal none`);
  - `.ref _ (.slice _)`, `.ref _ .str`, and `.ref _ (.dynTrait _)`: treated as
    inhabited wide references, whereas a thin reference `.ref _ pt` requires
    `isInhabitedV2Ty pt`;
  - `.vec _`: always inhabited by an empty `Vec`; `.box (.slice _)` by an
    empty boxed slice, whereas `.box pt` requires `isInhabitedV2Ty pt`;
  - primitives (`.bool`, `.int`, `.char`, `.ordering`, `.unit`), `.rawPtr`, and
    `Range`/`RangeTo`/`RangeFrom` over `usize` are inhabited. -/
  noncomputable def isInhabitedV2Ty : MirTy → Bool
    | .opaqueBoxedError | .opaquePanicLocation => true
    | .opaqueHandle l => opaqueHandleAdmitted l
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _
    | .char | .ordering | .unit | .dynMetadata _ => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .never | .slice _ | .str | .fmtFormatter | .dynTrait _ | .unsupported => false
    | .enum ety => enumAdmitted ety
    | .array elem n => Nat.beq n 0 || isInhabitedV2Ty elem
    | .tuple fs => isInhabitedV2TyList fs
    | .struct_ _ fs => isInhabitedV2TyList fs
    | .union_ _ fs => isInhabitedV2TyAny fs
    | .adtEnum _ vs => isInhabitedV2TyAny vs
    | .recAdt _ defn => isInhabitedV2Ty defn
    | .unsafeCell inner | .atomic inner => isInhabitedV2Ty inner
    -- A back edge is the pointee of a `Box` or `Vec` (`recTyWfV2`), which
    -- `rustc` treats as inhabited whatever the pointee.
    | .recSelf _ => true
    | .option _ => true
    | .ref _ (.slice _) | .ref _ .str | .ref _ (.dynTrait _) => true
    | .ref .mut .fmtFormatter => true
    | .ref .shared .fmtFormatter => false
    | .ref _ pt => isInhabitedV2Ty pt
    | .rawPtr _ _ => true
    | .vec _ => true
    | .box (.slice _) => true
    | .box pt => isInhabitedV2Ty pt
    | .rangeTo (.int .isize false) | .rangeFrom (.int .isize false)
    | .range (.int .isize false) => true
    | .rangeTo _ | .rangeFrom _ | .range _ => false

  noncomputable def isInhabitedV2TyList : List MirTy → Bool
    | [] => true
    | t :: ts => isInhabitedV2Ty t && isInhabitedV2TyList ts

  noncomputable def isInhabitedV2TyAny : List MirTy → Bool
    | [] => false
    | t :: ts => isInhabitedV2Ty t || isInhabitedV2TyAny ts
end

/-- Return `true` when `ty` is an admitted atomic element type (`bool`,
primitive integer, or raw pointer to a sized-no-ref or Profile v2 data
pointee). -/
noncomputable def isAtomicElemTyV2 : MirTy → Bool
  | .bool | .int _ _ => true
  | .rawPtr _ pt => isSizedNoRefV2Ty pt || isSupportedV2DataTy pt
  | _ => false

/-- Profile v2 sized pointee admission for thin references and raw pointers:
the union of the ref-free sized types handled by the core contracts
(`isSizedNoRefV2Ty`) and the fixed-size array data types
(`isSupportedV2DataTy`). -/
noncomputable def isSupportedV2PointeeTy : MirTy → Bool
  | .atomic inner => isAtomicElemTyV2 inner
  | pt => isSizedNoRefV2Ty pt || isSupportedV2DataTy pt

/-- Owned `Vec`/`Box` heap-handle types, which `&Vec<T>` / `&Box<T>`
references point to (their element admission is checked by
`isSupportedV2LocalTy`). -/
noncomputable def isHeapHandleTyV2 : MirTy → Bool
  | .vec _ | .box _ => true
  | _ => false

mutual
  /-- Return `true` when `ty` is owned Profile v2 data: a data type
  (`isSupportedV2DataTy`), a `Vec<T>`, `Box<T>`, or `Box<[T]>` handle whose
  element `T` is owned data, an `Option` of such a handle (encoded through
  the handle's niche, `encodeValV2`) or of plain sized data
  (`isSizedNoRefV2Ty`), a struct or payload enum (`.adtEnum`) whose fields
  are all owned data, or a self-recursive struct (`.recAdt`) whose
  definition is owned data, where the struct's back edges
  `Box<Self>`/`Vec<Self>` count as owned.
  Owned data has no references or raw pointers, so its only indirections are
  the heap buffers its handles own. Validating it (`ownedValidInMem`) recurses
  on the type, except that a self-recursive struct's unbounded chain of
  buffers is walked with fuel (`recOwnedValidV2`).

  Owned data that contains a handle is never `isSupportedV2DataTy`: it may
  sit in a local, behind a reference, in a heap buffer, or in a fixed-size
  array of owned data, but behind a raw pointer only in a slice whose length
  that pointer serves to read (`tyHasHandleSlicePtrV2`). So in Profile v2, the
  model's byte encoding of a handle (`encodeValV2`) is never observable by
  reinterpreting bytes. In Profile v3, a raw pointer to a neighboring field can
  reach a `Vec` (`bodyMixesHeapHandleAndRawPtrTb`), whose encoding is the layout
  that capture checks. -/
  noncomputable def isOwnedDataTyV2 : MirTy → Bool
    | .opaqueBoxedError | .opaquePanicLocation => true
    | .opaqueHandle l => opaqueHandleAdmitted l
    -- "pub start: Idx," and "pub end: Idx," are both owned. Capture
    -- checks the two usize offsets against the layout in layoutOfTyV2.
    -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
    -- library/core/src/ops/range.rs:77-89.
    | .range (.int .isize false) => true
    -- A back edge of a self-recursive struct: its pointee is the enclosing
    -- binder, which is owned data when its definition is (`recTyWfV2` binds
    -- every `.recSelf` at admission).
    | .vec (.recSelf _) | .box (.recSelf _) => true
    | .vec e => isOwnedDataTyV2 e
    | .box (.slice e) => isOwnedDataTyV2 e
    | .box p => isOwnedDataTyV2 p
    | .struct_ _ fs => isOwnedDataTyListV2 fs
    -- An array is owned data when its element is, such as `[Type; 10]`,
    -- whose elements own `Box`es.
    | .array elem _ => isOwnedDataTyV2 elem
    -- `Option` of a handle uses the handle's niche; `Option` of plain sized
    -- data has its `rustc` layout (`isSizedNoRefV2Ty`, `layoutOfTyV2`).
    | .option inner =>
      isHeapHandleTyV2 inner && isOwnedDataTyV2 inner ||
        isSizedNoRefV2Ty (.option inner)
    | .recAdt _ defn => isOwnedDataTyV2 defn
    -- A payload enum is owned data when every variant's payload struct is.
    | .adtEnum _ vs => isOwnedDataTyListV2 vs
    | .unsafeCell inner => isOwnedDataTyV2 inner
    | ty => isSupportedV2DataTy ty

  noncomputable def isOwnedDataTyListV2 : List MirTy → Bool
    | [] => true
    | t :: ts => isOwnedDataTyV2 t && isOwnedDataTyListV2 ts
end

/-- A leaf stores a pair of shared byte slices at the compiler's tuple
offsets. The sequential target has 64-bit pointers. Reserve the id
interval [7 * 2^32, 8 * 2^32) solely for these stored pairs. Ordinary
structs and Tree Borrows tuples keep their original framing rules.
As with isByteViewV2, either order of the fields in memory is possible. -/
noncomputable def isBytePairV2 : MirTy → Bool
  | .struct_ ⟨id, 32, 3, offsets⟩ [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))] =>
    StructIdRangeV2.storedPair.has id &&
      (offsets == [0, 16] || offsets == [16, 0])
  | _ => false

mutual
  /-- A stored element may reach further allocations through a vector,
  box, service handle or byte pair. A pair borrows both buffers. Keeping
  it out of the heap-free fragment ensures that validating the enclosing
  vector also checks its initialized elements and their loans. -/
  noncomputable def tyHasHeapHandleV2 : MirTy → Bool
    | .opaqueBoxedError | .opaqueHandle _ => true
    | .vec _ | .box _ => true
    | .array elem _ | .option elem | .unsafeCell elem => tyHasHeapHandleV2 elem
    | .struct_ l fs =>
      isBytePairV2 (.struct_ l fs) || tyListHasHeapHandleV2 fs
    | .tuple fs | .union_ _ fs | .adtEnum _ fs => tyListHasHeapHandleV2 fs
    | .recAdt _ defn => tyHasHeapHandleV2 defn
    | _ => false

  noncomputable def tyListHasHeapHandleV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasHeapHandleV2 t || tyListHasHeapHandleV2 ts
end

/-- Return `true` when `ty` is owned data (`isOwnedDataTyV2`) that owns no heap
buffer. So a copy of its bytes does not give a buffer a second owner. This
includes `Option` of plain sized data, for which `isSupportedV2DataTy` has no
case. -/
noncomputable def isCopiedDataTyV2 (ty : MirTy) : Bool :=
  isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

/-- Return `true` when `pt` may be the pointee of the inner reference of an
intra-body `&&T` local: a sized type with no reference or raw pointer at its
top, so the local is exactly two references deep, that `isSupportedV2LocalTy`
admits behind a 1-level reference. -/
noncomputable def isNestedRefInnerPointeeV2 : MirTy → Bool
  | .range _ | .slice _ | .ref _ _ | .rawPtr _ _ => false
  | .vec elem => isOwnedDataTyV2 elem
  | .box (.slice elem) => isOwnedDataTyV2 elem
  | .box pt => isOwnedDataTyV2 pt
  | pt => isSupportedV2PointeeTy pt || isOwnedDataTyV2 pt

/-- Return `true` when `ty` may be a field of a payload enum with reference
fields (`isRefEnumTyV2`): a shared reference `&T` to a pointee that an
admitted 1-level reference may have (`isNestedRefInnerPointeeV2`), or owned
data that owns no heap buffer. -/
noncomputable def isRefEnumFieldTyV2 : MirTy → Bool
  | .ref .shared pt => isNestedRefInnerPointeeV2 pt
  | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

mutual
  /-- Every variant in `vs` is a payload struct whose fields all satisfy
  `isRefEnumFieldTyV2`. -/
  noncomputable def isRefEnumVariantsV2 : List MirTy → Bool
    | [] => true
    | .struct_ _ fs :: vs => isRefEnumFieldsV2 fs && isRefEnumVariantsV2 vs
    | _ :: _ => false

  noncomputable def isRefEnumFieldsV2 : List MirTy → Bool
    | [] => true
    | f :: fs => isRefEnumFieldTyV2 f && isRefEnumFieldsV2 fs
end

/-- Whether some field in `fs` is a reference. -/
noncomputable def fieldsHaveRefV2 : List MirTy → Bool
  | [] => false
  | .ref _ _ :: _ => true
  | _ :: fs => fieldsHaveRefV2 fs

/-- Whether some payload struct in `vs` has a reference field. -/
noncomputable def variantsHaveRefFieldV2 : List MirTy → Bool
  | [] => false
  | .struct_ _ fs :: vs => fieldsHaveRefV2 fs || variantsHaveRefFieldV2 vs
  | _ :: vs => variantsHaveRefFieldV2 vs

/-- Read the inner type of `Bound<T>`. "Included", "Excluded" and
"Unbounded" have logical discriminants 0, 1 and 2. The two data variants
use the same T and the empty variant has no field. Tag encoding and
field offsets remain part of the captured layout, including niche layouts.
library/core/src/ops/range.rs:692-702, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def boundPayload : MirTy → Option MirTy
  | .adtEnum l [.struct_ _ [a], .struct_ _ [b], .struct_ _ []] =>
    match l.discriminants with
    | [0, 1, 2] => if MirTy.beq a b then some a else none
    | _ => none
  | _ => none

noncomputable def isBorrowedKey : MirTy → Bool
  | .ref .shared (.slice (.int .i8 false))
  | .ref .shared (.vec (.int .i8 false)) => true
  | _ => false

/-- The keys of the reflexive Borrow and half-open RangeBounds contracts.
Capture checks both implementations and the exact callback signature. -/
def isBoundKeyRef : MirTy → Bool
  | .ref .shared (.int .i64 false)
  | .ref .shared (.ref .shared (.slice (.int .i8 false))) => true
  | _ => false

noncomputable def isBoundInput : MirTy → Bool
  | .int .isize false | .vec (.int .i8 false) => true
  | x => isBorrowedKey x

/-- A shared reference to this Bound reaches the key through the slot.
Borrowing the payload again produces a two-level shared reference. -/
noncomputable def isBorrowedBound (ty : MirTy) : Bool :=
  match boundPayload ty with
  | some t => isBorrowedKey t
  | none => false

/-- Keep these keys outside the general reference-field grammar. A cursor
has two separate unbounded positions (start and end) and two keyed ones
(before and after). A Bound has just one unbounded endpoint. -/
noncomputable def isBorrowedRangeEnum : MirTy → Bool
  | .adtEnum _ [.struct_ _ [], .struct_ _ [],
      .struct_ _ [.ref .shared (.slice (.int .i8 false))],
      .struct_ _ [.ref .shared (.slice (.int .i8 false))]] => true
  | t =>
    match boundPayload t with
    | some (.ref .shared e) => isBorrowedKey e || isBorrowedKey (.ref .shared e)
    | _ => false

/-- Admit one-level reference enums such as `Result<&T, E>` and the
borrowed range variants above. Only a shared borrow of a key Bound may
itself point at one of the range enums. Memory checks also traverse its
active payload. None of these enums own their payload buffers. Only the
sequential model follows the references of such an enum that is a struct field
or a pointee, and those of other payload enums (`isRefHolderTyV2`). -/
noncomputable def isRefEnumTyV2 : MirTy → Bool
  -- `?` on a checked byte subslice branches on a borrowed Continue or
  -- Break(None). No other wide reference payloads enter this grammar.
  -- "Some(v) => ControlFlow::Continue(v)," in library/core/src/option.rs:2781,
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .adtEnum _ [.struct_ _ [.ref .shared (.slice (.int .i8 false))],
      .struct_ _ [.adtEnum _ [.struct_ _ [], .struct_ _ [.never]]]] => true
  | .adtEnum l vs =>
    (isRefEnumVariantsV2 vs && variantsHaveRefFieldV2 vs) ||
      isBorrowedRangeEnum (.adtEnum l vs)
  | _ => false

/-- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/borrow.rs:169-180: "pub enum Cow<'a, B: ?Sized + 'a>"
with "&'a B" and "<B as ToOwned>::Owned". Capture authenticates the
sysroot definition and resolves the owned projection at B = [u8].
The two payloads retain their compiler-supplied variant layouts. -/
noncomputable def isByteCow : MirTy → Bool
  | .adtEnum _ [.struct_ _ [.ref .shared (.slice (.int .i8 false))],
      .struct_ _ [.vec (.int .i8 false)]] => true
  | _ => false

/-- Integer-only records in a branch's child vector. No field can
contain borrowed data, provenance, an owned buffer or an UnsafeCell.
The second layer accounts for the page number paired with a checksum. -/
noncomputable def isIntegerRecordTb : MirTy → Bool
  | .struct_ _ fs => !fs.isEmpty && fs.all fun f =>
    match f with
    | .int _ _ => true
    | .struct_ _ xs => !xs.isEmpty && xs.all fun x =>
      match x with
      | .int _ _ => true
      | _ => false
    | _ => false
  | _ => false

/-- Pair of ranges with rustc-checked word order and no padding. -/
noncomputable def isRangePairV2 : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0, 16]⟩ [.range (.int .isize false),
      .range (.int .isize false)] => Nat.ble id 4294967295
  | _ => false

/-- The first three words of this private header encode capacity,
pointer and head. Unused slots can be uninitialized, including the
entire prefix before the head. See readDequeV2. -/
noncomputable def dequeSlotV2 : MirTy → Option MirTy
  | .struct_ ⟨8589934594, 32, 3, [0, 24]⟩ [.vec slot, .int .isize false] =>
    match slot with
    | .union_ ⟨_, 32, 3, [0, 0]⟩ [.unit, .array (.int .isize false) 4] => some slot
    | _ => none
  | _ => none

/-- IntoIter may keep the original bytes of consumed records because
they are private and need no drop glue. The captured instance must
use Global. See nextRecordV2 for the corresponding Rust code. -/
noncomputable def isStorageRecord : MirTy → Bool
  | .range (.int .isize false) => true
  | t => isIntegerRecordTb t || isRangePairV2 t

/-- A positioned leaf owns a page and its current and final indices. -/
noncomputable def isLeafCursor : MirTy → Bool
  | .struct_ l [.opaqueHandle h, .int .isize false, .int .isize false] =>
    Nat.ble l.id 4294967295 && opaqueHandleAdmitted h
  | _ => false

/-- The editable position contains the path and a pinned leaf. Neither
can contain any additional references to the transaction. -/
noncomputable def isPathPosition : MirTy → Bool
  | .struct_ _ [.vec e, leaf] => isPathElement e && isLeafCursor leaf
  | _ => false

/-- A queue of index pairs and its byte buffer. -/
noncomputable def isBatchBuffer : MirTy → Bool
  | .struct_ l [ring, .vec (.int .i8 false)] =>
    Nat.ble l.id 4294967295 && (dequeSlotV2 ring).isSome
  | _ => false

noncomputable def isLeafRun : MirTy → Bool
  | .struct_ _ [root, .enum e, .range (.int .isize false), entries, .int .i64 false] =>
    isStorageRecord root && enumAdmitted e && isBatchBuffer entries
  | _ => false

noncomputable def isPendingInsert : MirTy → Bool
  | .box (.struct_ _ [.enum e, .option (.vec (.int .i8 false)),
      .option (.vec (.int .i8 false)), entries, .int .i64 false]) =>
    enumAdmitted e && isBatchBuffer entries
  | _ => false

/-- A mutable cursor owns all of its pending work. In particular it
cannot hold loans into its own path across a change to the path. -/
noncomputable def isEditState (ty : MirTy) : Bool :=
  match ty with
  | .struct_ _ [.adtEnum _ [.struct_ _ [], .struct_ _ [pos]], .vec (.int .isize false),
      .bool, .bool, .adtEnum _ [.struct_ _ [], .struct_ _ [run]], .option pending] =>
    isPathPosition pos && isLeafRun run && isPendingInsert pending && isOwnedDataTyV2 ty
  | _ => false

/-- The gap cursor owns its path, optional positioned leaf and resolver.
Its last two fields are PhantomData. They occupy no memory. -/
noncomputable def isReadCursor : MirTy → Bool
  | .struct_ _ [root, .vec e, .adtEnum _ [.struct_ _ [], .struct_ _ [leaf]],
      .opaqueHandle h, .enum hint, .bool, .unit, .unit] =>
    isStorageRecord root && isPathElement e && isLeafCursor leaf &&
      opaqueHandleAdmitted h && enumAdmitted hint
  | _ => false

noncomputable def cursorOptionTargetV2 : MirTy → Option MirTy
  | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared t]] =>
    if isReadCursor t then some t else none
  | _ => none

noncomputable def isCursorOption (ty : MirTy) : Bool :=
  (cursorOptionTargetV2 ty).isSome

noncomputable def isCursorPosition (t : MirTy) : Bool :=
  match t with
  | .adtEnum _ [_, _, _, _] => isBorrowedRangeEnum t
  | _ => false

/-- Only the active key behind a shared slot is accessible. -/
noncomputable def isKeyEnumReceiverV2 (ty : MirTy) : Bool :=
  isByteCow ty || isBorrowedBound ty || isCursorPosition ty

mutual
  noncomputable def tyHasPtrOrRefLeafV2 : MirTy → Bool
    | .ref _ _ | .rawPtr _ _ | .dynTrait _ | .dynMetadata _ => true
    | .array elem _ => tyHasPtrOrRefLeafV2 elem
    | .option elem | .rangeTo elem | .rangeFrom elem | .range elem =>
      tyHasPtrOrRefLeafV2 elem
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasPtrOrRefLeafV2 fs
    | .recAdt _ defn => tyHasPtrOrRefLeafV2 defn
    | .unsafeCell elem | .atomic elem => tyHasPtrOrRefLeafV2 elem
    | _ => false

  noncomputable def tyListHasPtrOrRefLeafV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasPtrOrRefLeafV2 t || tyListHasPtrOrRefLeafV2 ts
end

mutual
  /-- Return `true` when a place of type `ty` holds a reference, or owns a
  buffer that does. Only the shape of `ty` decides, so the answer does not
  depend on the data layout, and it is `true` also for a type that is not
  admitted, such as `[&T]`. It is `true` for every place with references that
  the checks of a reference to the place follow (`isRefHolderTyV2`), and for the
  state of a slice iterator (`isSliceIteratorState`). -/
  noncomputable def tyHasRefLeafV2 : MirTy → Bool
    | .ref _ _ => true
    | .slice t | .array t _ | .vec t | .box t | .option t | .rangeTo t
    | .rangeFrom t | .range t | .recAdt _ t | .unsafeCell t | .atomic t =>
      tyHasRefLeafV2 t
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasRefLeafV2 fs
    | _ => false

  noncomputable def tyListHasRefLeafV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasRefLeafV2 t || tyListHasRefLeafV2 ts
end

mutual
  /-- Return `true` when a value of type `ty` leads to a place that holds
  references (`tyHasRefLeafV2`), through a reference or through the buffer of a
  `Box` or `Vec`. Such a stored reference need not be valid for Rust to copy the
  value, and no fault says that it has to be (`refsFaultV2`). -/
  noncomputable def tyLeadsToRefsV2 : MirTy → Bool
    | .ref _ t | .box t | .vec t => tyHasRefLeafV2 t
    | .array t _ | .option t | .unsafeCell t | .recAdt _ t => tyLeadsToRefsV2 t
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListLeadsToRefsV2 fs
    | _ => false

  noncomputable def tyListLeadsToRefsV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyLeadsToRefsV2 t || tyListLeadsToRefsV2 ts
end

mutual
  /-- Return `true` when `ty` is *reference data*: every component of a value
  of type `ty` is a reference, an `Option` of one, or owned data that owns no
  heap buffer. A reference may point to a pointee that an admitted 1-level
  reference may have, or to reference data in turn, so a type nests references
  to any depth but never holds a raw pointer, a trait object, or a `Vec` or
  `Box` handle next to a reference. Every model has rules of its own for a
  reference to a `Bound` of a byte key (`isKeyEnumReceiverV2`), which is none.

  The iterator adapters of `core` are such structs. For example, `Map<I, F>`
  holds a slice iterator (`isSliceIteratorState`) or a range and a closure. -/
  noncomputable def isRefDataTyV2 : MirTy → Bool
    | .ref _ (.slice elem) => isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem
    | .ref _ .str => true
    | .ref _ .fmtFormatter => false
    | .ref _ pt =>
      isNestedRefInnerPointeeV2 pt || isRefDataTyV2 pt && !isBorrowedBound pt
    | .option (.ref m pt) => isOptionRefPointeeV2 pt && isRefDataTyV2 (.ref m pt)
    | .struct_ _ fs | .adtEnum _ fs => isRefDataTyListV2 fs
    | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

  noncomputable def isRefDataTyListV2 : List MirTy → Bool
    | [] => true
    | t :: ts => isRefDataTyV2 t && isRefDataTyListV2 ts
end

/-- Return `true` when a place of type `ty` holds references that the checks of
a reference to the place must follow: `ty` is reference data
(`isRefDataTyV2`) with at least one reference. `refValidInMem` validates the
stored references, and `valueAccessSpans` and `followedRootsV2` collect what
they reach, by recursion on the type through memory.

A slice iterator by itself (`isSliceIteratorState`) is not such a place,
because the contracts of its operations check the slices in it. A payload enum
is checked through its active variant. -/
noncomputable def isRefHolderTyV2 : MirTy → Bool
  | .ref m pt => isRefDataTyV2 (.ref m pt)
  | .option (.ref m pt) => isRefDataTyV2 (.option (.ref m pt))
  | .struct_ l fs =>
    tyListHasPtrOrRefLeafV2 fs && !isSliceIteratorState (.struct_ l fs) &&
      isRefDataTyListV2 fs
  | .adtEnum l vs =>
    !isOwnedDataTyV2 (.adtEnum l vs) && !isBorrowedBound (.adtEnum l vs) &&
      isRefDataTyListV2 vs
  | _ => false

/-- Return `true` when a place of type `ty` holds references: `isRefHolderTyV2`,
or the state of a slice iterator. -/
noncomputable def isRefPlaceTyV2 (ty : MirTy) : Bool :=
  isRefHolderTyV2 ty || isSliceIteratorState ty

mutual
  /-- `ty`, with an ordinary struct of the same fields (`isRefHolderTyV2`) in
  place of each iterator that is behind a reference. The id of a struct says
  whether it is the state of one (`StructIdRangeV2.iteratorState`). The
  recursion takes every part of a value whose references `refsValidInMem`
  checks. -/
  noncomputable def openIteratorRefsV2 : MirTy → MirTy
    | .ref m (.struct_ l fs) =>
      .ref m (.struct_
        (if StructIdRangeV2.iteratorState.has l.id then { l with id := 0 } else l)
        (openIteratorRefsListV2 fs))
    | .ref m pt => .ref m (openIteratorRefsV2 pt)
    | .option t => .option (openIteratorRefsV2 t)
    | .array t n => .array (openIteratorRefsV2 t) n
    | .unsafeCell t => .unsafeCell (openIteratorRefsV2 t)
    | .tuple fs => .tuple (openIteratorRefsListV2 fs)
    | .struct_ l fs => .struct_ l (openIteratorRefsListV2 fs)
    | .adtEnum l vs => .adtEnum l (openIteratorRefsListV2 vs)
    | ty => ty

  noncomputable def openIteratorRefsListV2 : List MirTy → List MirTy
    | [] => []
    | t :: ts => openIteratorRefsV2 t :: openIteratorRefsListV2 ts
end

mutual
  /-- Return `true` when `ty` holds, by value, a reference to a place that
  holds references (`tyHasRefLeafV2`), such as `&&T`, `&StructWithRef`, or a
  struct with such a field. The nested references in an enum that every model
  has (`isRefEnumTyV2`) do not count: they are shared ones, to a key of the
  caller (`isBorrowedRangeEnum`). A shared reference to such an enum does not
  count either (`isKeyEnumReceiverV2`): every model has its own check of the key
  behind it (`readByteKeyEnumV2`), and returns one. -/
  noncomputable def tyHasRefToHolderV2 : MirTy → Bool
    | .ref m pt =>
      tyHasRefLeafV2 pt &&
        !(Mutability.beq m .shared && isKeyEnumReceiverV2 pt)
    | .option t | .array t _ | .unsafeCell t => tyHasRefToHolderV2 t
    | .tuple fs | .struct_ _ fs => tyListHasRefToHolderV2 fs
    | .adtEnum l vs =>
      !isRefEnumTyV2 (.adtEnum l vs) && tyListHasRefToHolderV2 vs
    | _ => false

  noncomputable def tyListHasRefToHolderV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasRefToHolderV2 t || tyListHasRefToHolderV2 ts
end

mutual
  /-- Return `true` when a function with a parameter of type `ty` can store a
  reference in caller memory: `ty` holds a mutable reference to a place that
  holds references (`tyHasRefLeafV2`). One behind a shared reference counts, as
  in `& &mut &T`. Rust lets nobody write there, and capture refuses a body that
  does (`check_nested_mut_ref_copies`), but the steps of the model would. This
  looks inside each payload enum, also one that every model has
  (`isRefEnumTyV2`). That only adds to what a claim has to show. -/
  noncomputable def tyStoresRefsV2 : MirTy → Bool
    | .ref .mut pt => tyHasRefLeafV2 pt
    | .ref .shared pt => tyStoresRefsV2 pt
    | .option t | .array t _ | .unsafeCell t => tyStoresRefsV2 t
    | .tuple fs | .struct_ _ fs | .adtEnum _ fs => tyListStoresRefsV2 fs
    | _ => false

  noncomputable def tyListStoresRefsV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyStoresRefsV2 t || tyListStoresRefsV2 ts
end

mutual
  /-- Return `true` when `ty` may be a field of a non-recursive `Freeze`
  struct carrying borrowed references or raw pointers
  (`isPtrOrRefStructTyV2`):
  - 1-level shared/mutable thin, slice, or `str` references (`&str`,
    `&mut str`), excluding two-level `&&T` / `& &mut T` and `&*const T`;
  - 1-level `*const`/`*mut` raw pointers to `isSupportedV2PointeeTy`,
    sized-no-ref slices `[T]`, or `str`;
  - nested non-recursive `isPtrOrRefStructTyV2` structs (or fixed-size
    arrays thereof);
  - heap-handle-free owned data
    (`isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty`). -/
  noncomputable def isPtrOrRefStructFieldTyV2 : MirTy → Bool
    | .ref _ (.slice elemTy) => isSizedNoRefV2Ty elemTy || isOwnedDataTyV2 elemTy
    | .ref _ .str => true
    | .ref _ .fmtFormatter => false
    | .ref _ pointee => isNestedRefInnerPointeeV2 pointee
    | .rawPtr _ (.slice elemTy) => isSizedNoRefV2Ty elemTy
    | .rawPtr _ .str => true
    | .rawPtr _ pointee => isSupportedV2PointeeTy pointee
    | .struct_ _ fs => isPtrOrRefStructFieldsV2 fs
    | .array (.struct_ _ fs) _ => isPtrOrRefStructFieldsV2 fs
    | .unsafeCell inner => isPtrOrRefStructFieldTyV2 inner
    | .atomic inner => isAtomicElemTyV2 inner
    | otherTy => isOwnedDataTyV2 otherTy && !tyHasHeapHandleV2 otherTy

  noncomputable def isPtrOrRefStructFieldsV2 : List MirTy → Bool
    | [] => true
    | f :: fs => isPtrOrRefStructFieldTyV2 f && isPtrOrRefStructFieldsV2 fs
end

/-- Return `true` when `ty` is a non-recursive struct that carries at least one
`.ref` or `.rawPtr` field (directly or in a nested struct/array) and whose
fields all satisfy `isPtrOrRefStructFieldsV2`, or are all reference data
(`isRefDataTyV2`). Such a struct may appear as a local, argument, return value,
fixed-array element, or tuple element, and, when it holds no raw pointer, behind
a reference (`isRefHolderTyV2`). -/
noncomputable def isPtrOrRefStructTyV2 : MirTy → Bool
  | .struct_ _ fs =>
    (isPtrOrRefStructFieldsV2 fs || isRefDataTyListV2 fs) &&
      tyListHasPtrOrRefLeafV2 fs
  | _ => false

/-- Return `true` when `ty` is an iterator that a local may refer to although it
is neither owned data nor a place that holds references (`isRefHolderTyV2`): a
`Range<usize>`, which only the methods of iterators take behind a shared
reference, or the state of a slice iterator, whose slices have elements that a
slice reference may have. -/
noncomputable def isIteratorTyV2 : MirTy → Bool
  | .range (.int .isize false) => true
  | ty => isSliceIteratorState ty && isPtrOrRefStructTyV2 ty

mutual
  /-- Return `true` when only the sequential Profile v2 model follows the
  references in `ty`:
  - `ty` holds a reference to a place that holds references, other than the
    intra-body `&&T` with a flat `T`;
  - a struct in it has references and a field that `isPtrOrRefStructFieldTyV2`
    refuses, such as an `Option<&T>` or a `&&T`;
  - a payload enum in it holds other references than `isRefEnumTyV2` admits;
  - it holds a reference to an iterator (`isIteratorTyV2`) other than the `&mut`
    that `Iterator::next` of every model takes (`isIteratorReceiverV2`).

  Every model has the payload enums with references that a local may hold
  (`isRefEnumTyV2`, `isByteCow`), and a reference to a `Bound` or a `Cow` that
  is a key (`isKeyEnumReceiverV2`).
  Tree Borrows (`isSupportedTbLocalTy`) has its own rules for such places, and
  the concurrent model has none (`bodyCallConcurrentAdmittedV2`). -/
  noncomputable def tyNeedsRefHolderV2 : MirTy → Bool
    | .ref .shared (.ref _ pt) | .ref .shared pt =>
      isRefHolderTyV2 pt || isIteratorTyV2 pt
    | .ref _ pt =>
      isRefHolderTyV2 pt || isIteratorTyV2 pt && !isIteratorReceiverV2 pt
    | .option t | .array t _ | .unsafeCell t => tyNeedsRefHolderV2 t
    | .struct_ _ fs =>
      tyListHasPtrOrRefLeafV2 fs && !isPtrOrRefStructFieldsV2 fs
    | .tuple fs => tyListNeedsRefHolderV2 fs
    | .adtEnum l vs =>
      isRefHolderTyV2 (.adtEnum l vs) && !isRefEnumTyV2 (.adtEnum l vs)
    | _ => false

  noncomputable def tyListNeedsRefHolderV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyNeedsRefHolderV2 t || tyListNeedsRefHolderV2 ts
end

/-- Return `true` when `ty` is an `Option` of a reference, as it is or in an
`UnsafeCell`. Only the sequential Profile v2 model has one in memory
(`layoutOfOptionRefV2`). Capture for Tree Borrows lowers it to a payload enum,
and the concurrent model keeps it in its local. It is reducible, so that a
`match` on it is no step of a proof about another type. -/
@[reducible] noncomputable def isOptionOfRefV2 : MirTy → Bool
  | .option (.ref _ _) => true
  | .unsafeCell t => isOptionOfRefV2 t
  | _ => false

mutual
  /-- Return `true` when the layout of `ty` depends on that of an `Option` of a
  reference (`layoutOfOptionRefV2`), because `ty` is one or has one inside it.
  Such a type has no layout in the other models. -/
  noncomputable def layoutNeedsOptionOfRefV2 : MirTy → Bool
    | .option (.ref _ _) => true
    | .array t _ | .unsafeCell t | .atomic t | .recAdt _ t =>
      layoutNeedsOptionOfRefV2 t
    | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      layoutListNeedsOptionOfRefV2 fs
    | _ => false

  noncomputable def layoutListNeedsOptionOfRefV2 : List MirTy → Bool
    | [] => false
    | t :: ts => layoutNeedsOptionOfRefV2 t || layoutListNeedsOptionOfRefV2 ts
end

/-- Return `true` when only the sequential Profile v2 model gives values of type
`ty` a size: the other models have no such value in memory
(`layoutNeedsOptionOfRefV2`, `tyNeedsRefHolderV2`). -/
noncomputable def sizeOnlySequentialV2 (ty : MirTy) : Bool :=
  layoutNeedsOptionOfRefV2 ty || tyNeedsRefHolderV2 ty

/-- Return `true` when only the sequential Profile v2 model checks a value of
type `ty` by the references behind it (`tyNeedsRefHolderV2`). Of a reference to
the state of a slice iterator over scalars, even a shared one, every model
checks only the place that it points to. -/
noncomputable def refOnlySequentialV2 (ty : MirTy) : Bool :=
  tyNeedsRefHolderV2 ty &&
    match ty with
    | .ref .shared pt => tyNeedsRefHolderV2 (.ref .mut pt)
    | _ => true

mutual
  /-- Return `true` when only the sequential Profile v2 model can find a value
  of type `ty` valid (`refsValidInMem`), because the value holds a reference to
  a place whose references only that model follows (`refOnlySequentialV2`). The
  steps that ask this do not look into a payload enum, of which Tree Borrows
  shows the sequential model another type (`hideUnfollowedRefsTb`). -/
  noncomputable def valueOnlySequentialV2 : MirTy → Bool
    | .ref m pt => refOnlySequentialV2 (.ref m pt)
    | .option t | .array t _ | .unsafeCell t => valueOnlySequentialV2 t
    | .tuple fs | .struct_ _ fs => valueListOnlySequentialV2 fs
    | _ => false

  noncomputable def valueListOnlySequentialV2 : List MirTy → Bool
    | [] => false
    | t :: ts => valueOnlySequentialV2 t || valueListOnlySequentialV2 ts
end

mutual
  /-- Return `true` when `ty` may own a nested heap buffer two or more handles
  deep (`Vec<Vec<T>>`, `Box<Box<T>>`, `Box<StructWithVec>`, or a self-recursive
  `.recAdt`) or reach an owned heap buffer through a reference (`&Vec<T>`,
  `&mut Vec<T>`, `&Box<T>`, `&mut Box<T>`, `&[Vec<T>]`, `&mut [Vec<T>]`, or a
  reference to a struct/enum containing a handle), whose inner buffer spans live
  in `MemoryState`. Also take this path for a shared key slot whose inner
  slice or vector is accessible only through the stored reference, and for a
  reference to any other place whose references the checks follow
  (`isRefHolderTyV2`). -/
  noncomputable def tyHasNestedHeapHandleV2 : MirTy → Bool
    | .vec elem => tyHasHeapHandleV2 elem
    | .box (.slice elem) => tyHasHeapHandleV2 elem
    | .box pt => tyHasHeapHandleV2 pt
    | .ref _ (.slice elem) => tyHasHeapHandleV2 elem
    | .ref _ pt =>
      isBorrowedKey pt || isRefHolderTyV2 pt || isBorrowedBound pt ||
        isCursorPosition pt || isCursorOption pt || tyHasHeapHandleV2 pt
    | .array elem _ | .option elem | .unsafeCell elem =>
      tyHasNestedHeapHandleV2 elem
    | .tuple fs | .struct_ _ fs | .adtEnum _ fs =>
      tyListHasNestedHeapHandleV2 fs
    | .union_ _ fs => tyListHasNestedHeapHandleV2 fs
    | .recAdt _ defn => tyHasHeapHandleV2 defn
    | _ => false

  noncomputable def tyListHasNestedHeapHandleV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasNestedHeapHandleV2 t || tyListHasNestedHeapHandleV2 ts
end

/-- Additional immediate payloads for an `Option` local. The constructors
`None,` and `Some(#[stable(feature = "rust1", since = "1.0.0")] T),`
carry the discriminant and at most one value
(rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/option.rs:594-606). No layout follows from this predicate.
Capture lowers tuples of owned fields to structs with checked offsets,
except for the checked arithmetic pair. -/
noncomputable def isImmediateOptionPayloadV2 (ty : MirTy) : Bool :=
  match ty with
  | .rangeTo _ | .rangeFrom _ | .ref .mut .fmtFormatter => true
  | .ref .shared (.ref _ pt) => !isRefHolderTyV2 pt
  | .tuple fs => isOverflowPairTy ty || !isOwnedDataTyListV2 fs
  | .struct_ _ _ | .adtEnum _ _ | .array _ _ | .option _ => !isOwnedDataTyV2 ty
  | _ => false

mutual
  /-- The external identities of a boxed error and a shared panic
  location can travel in an immediate aggregate. Neither has a byte
  codec in `encodeValV2` or `decodeValV2`. Refuse any type requiring
  such a slot, including a buffer or a recursive binder describing
  heap copies. This is a restriction of the model, not Rust validity. -/
  noncomputable def opaqueErrorStorageOkV2 (stored : Bool) : MirTy → Bool
    | .opaqueBoxedError | .opaquePanicLocation => !stored
    | .ref _ p | .rawPtr _ p | .box p | .vec p | .slice p | .recAdt _ p =>
      opaqueErrorStorageOkV2 true p
    | .array p _ | .option p | .unsafeCell p => opaqueErrorStorageOkV2 stored p
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      opaqueErrorStorageListOkV2 stored fs
    | _ => true

  noncomputable def opaqueErrorStorageListOkV2 (stored : Bool) : List MirTy → Bool
    | [] => true
    | t :: ts => opaqueErrorStorageOkV2 stored t && opaqueErrorStorageListOkV2 stored ts
end

/-- A checked storage failure can occur behind a shared reference in
an inspection callback. The opaque error and panic location must stay
inactive there. The byte codec refuses either active variant. -/
noncomputable def isStorageFailure (ty : MirTy) : Bool :=
  match ty with
  | .adtEnum _ errs =>
    isOwnedDataTyV2 ty && opaqueErrorStorageOkV2 false ty &&
      errs.any (fun t => match t with
        | .struct_ _ [.opaqueBoxedError] => true
        | _ => false) &&
      errs.any (fun t => match t with
        | .struct_ _ [.opaquePanicLocation] => true
        | _ => false)
  | _ => false

noncomputable def isStatusRef : MirTy → Bool
  | .ref .shared (.adtEnum _ [.struct_ _ [ok], .struct_ _ [err]]) =>
    let inner := match ok with
      | .bool | .unit => true
      | .adtEnum _ [.struct_ _ [], .struct_ _ [leaf]] => isLeafCursor leaf
      | _ => false
    inner && isStorageFailure err
  | _ => false

noncomputable def isFailureRef : MirTy → Bool
  | .ref .shared err => isStorageFailure err
  | _ => false

/-- Drop-free callbacks for fetching a page and seeking from the
root. The first holds one or two shared loans. The second splits the
cursor into disjoint slots and reads the requested position. -/
noncomputable def isFetchEnv : MirTy → Bool
  | .struct_ _ [.ref .shared (.opaqueHandle h)] => opaqueHandleAdmitted h
  | .struct_ _ [.ref .shared (.opaqueHandle h), .ref .shared (.enum e)] =>
    opaqueHandleAdmitted h && enumAdmitted e
  | _ => false

noncomputable def isSeekEnv : MirTy → Bool
  | .struct_ _ [.ref .shared root, .ref .mut (.vec e),
      .ref .mut (.adtEnum _ [.struct_ _ [], .struct_ _ [leaf]]),
      .ref .mut (.opaqueHandle h), .ref .mut (.enum hint), .ref .shared pos] =>
    isStorageRecord root && isPathElement e && isLeafCursor leaf &&
      opaqueHandleAdmitted h && enumAdmitted hint && isCursorPosition pos
  | _ => false

mutual
  /-- Return `true` when `ty` is a valid Profile v2 sized local type
  (scalars, booleans, `char`, `Ordering`, `()`, `!`, admitted fieldless enums,
  owned-data structs, non-recursive `Freeze` structs carrying 1-level
  reference or raw-pointer fields (`isPtrOrRefStructTyV2`), payload enums of
  owned data or of data with references (`isRefHolderTyV2`), fixed-size arrays
  `[T; N]` of data types, owned-data types, or `isPtrOrRefStructTyV2` structs,
  tuples, supported `Option`, `Range`/`RangeTo`/`RangeFrom` over `usize`,
  shared and mutable `&str`/`&mut str`, flat non-nested pointers or references
  to ref-free sized, fixed-array, or slice pointees, references to iterators
  (`isIteratorTyV2`), and references to places
  that hold references (`isRefHolderTyV2`), nested to any depth: `&&T`,
  `& &mut T`, `&&[T]`, `&mut &T`, `&mut &mut T`, `&StructWithRef`, and
  `&mut Option<&T>`). A two-level shared reference is how `<&T as PartialEq>`
  temporaries, slice/byteorder loops, and match-guard bindings view a
  reference; `&self` and `&mut self` of a struct with reference fields, and a
  closure called through a reference to its captures, use the others. Structs
  matching `isPtrOrRefStructTyV2` are admitted as locals, arguments, returns,
  fixed-array and tuple elements, immediate Option payloads, and, without raw
  pointers, behind a reference. They stay excluded behind raw pointers and
  inside `Vec`/`Box`. The `bodyMixesRefsAndRawPtrsV2` guard still forbids
  mixing references and raw pointers. Other nested references/pointers
  (`&&[&T]`, `*mut &T`, `&[&T]`, `[&T; N]`, `&[StructWithRef]`) are rejected.
  An immediate Option can carry a reference slot, but it cannot make that slot
  addressable through the Option. `BodyStaticAdmittedV2` separately rejects a
  return type that holds a reference to a place holding references
  (`tyHasRefToHolderV2`), because the return checks `refsStayInCallerMem` and
  `hasEscapingRodataPtr` look only at the references in the returned value.
  References to `Vec` and `Box` handles and owned data
  (`isOwnedDataTyV2`) containing them, are admitted but raw pointers to them
  are not: Rust leaves the layout of `Vec` unspecified, so the model's byte
  encoding of a handle (`encodeValV2`) must not be observable by
  reinterpreting its bytes. The one exception is a `*const [T]`, which a body
  may use only to read the length of a slice (`tyHasHandleSlicePtrV2`).

  Overflow-pair pointees and array elements (`&(T, bool)`, `*const (T, bool)`,
  `[(T, bool); N]`, and `Vec`, `Box`, and slice elements) are rejected too.
  The Rust Reference (`src/type-layout.md:94,184`, `rust-lang/reference`
  `ad35aca481751a06afeb23820a672b0f3b11a476`) leaves a tuple's field order
  and size unspecified:

  > "Tuples are laid out according to the [`Rust` representation][`Rust`]."
  > ...
  > "There are no other guarantees of data layout made by this
  > representation."

  `overflowPairLayout` fixes one layout that capture never checks against
  `rustc`, so an overflow pair must stay a non-addressable local. Taking its
  address (`Rvalue.ref`, `Rvalue.addressOf`) or casting to a pointer to it
  (`CastKind.ptrToPtr`) needs a local of a rejected pointer type. -/
  noncomputable def isSupportedV2LocalTy (ty : MirTy) : Bool :=
    opaqueErrorStorageOkV2 false ty &&
    match ty with
    | .opaqueBoxedError | .opaquePanicLocation => true
    | .opaqueHandle l => opaqueHandleAdmitted l
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .fnDef _ | .fnPtr _
    | .char | .ordering | .unit | .never => true
    | .simd elem lanes alignLog2 => simdAdmitted elem lanes alignLog2
    | .enum ety => enumAdmitted ety
    | .array elem _ =>
      isSupportedV2DataTy elem || isOwnedDataTyV2 elem ||
        isPtrOrRefStructTyV2 elem
    | .tuple fs => isSupportedV2LocalTyList fs
    | .vec elem => isOwnedDataTyV2 elem
    | .box (.slice elem) => isOwnedDataTyV2 elem
    | .box pt => isOwnedDataTyV2 pt
    | .ref _ (.slice elem) => isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem
    | .rawPtr _ (.slice elem) => isSupportedV2PointeeTy elem ||
        -- Only to read the length of a slice, as `rustc` does for the bounds
        -- check on a `&mut [T]` (`tyHasHandleSlicePtrV2`).
        isOwnedDataTyV2 elem && tyHasHeapHandleV2 elem
    | .ref _ .str => true
    | .ref _ (.dynTrait _) => true
    | .rawPtr _ (.dynTrait _) => true
    | .dynMetadata _ => true
    | .ref .mut .fmtFormatter => true
    | .ref _ (.vec elem) => isOwnedDataTyV2 elem
    | .ref _ (.box (.slice elem)) => isOwnedDataTyV2 elem
    | .ref _ (.box pt) => isOwnedDataTyV2 pt
    -- The outer shared reference points at a slot holding the inner one,
    -- which must itself be an admitted reference (thin, slice, or `&str` /
    -- `&mut str`). A `& &mut T`, `& &mut [T]`, or `& &mut str` is the view a
    -- match guard on `&mut self` has of a mutable reference binding; capture
    -- admits only reads through it and through the `&mut` reference copied
    -- out of it.
    | .ref .shared (.ref _ (.slice elem)) =>
      isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem
    | .ref .shared (.ref _ .str) => true
    | .ref .shared (.ref _ pt) =>
      isNestedRefInnerPointeeV2 pt || isRefHolderTyV2 pt || isIteratorTyV2 pt
    | .ref .mut pt =>
      isFetchEnv pt || isSeekEnv pt ||
        isIteratorReceiverV2 pt || isSupportedV2PointeeTy pt || isOwnedDataTyV2 pt ||
          isRefHolderTyV2 pt || isIteratorTyV2 pt
    | .ref .shared pt =>
      isFetchEnv pt || isKeyEnumReceiverV2 pt || isCursorOption pt ||
        isSupportedV2PointeeTy pt || isOwnedDataTyV2 pt ||
        isRefHolderTyV2 pt || isIteratorTyV2 pt
    -- A raw `*const str` / `*mut str` is a wide `(ptr, byte_len)` pointer
    -- with no validity invariant on its target: unlike `&str` / `&mut str`,
    -- neither dereferenceability nor initialization is required, so both
    -- mutabilities are admitted.
    | .rawPtr _ .str => true
    | .rawPtr _ pt => isSupportedV2PointeeTy pt
    | .rangeTo (.int .isize false) | .rangeFrom (.int .isize false) => true
    | .range (.int .isize false) => true
    | .option inner =>
      isSupportedV2LocalTy inner &&
        (isOptionPayloadSupportedV2 inner || isImmediateOptionPayloadV2 inner) ||
        isOwnedDataTyV2 (.option inner)
    | .struct_ l fs =>
      isOwnedDataTyV2 (.struct_ l fs) || isPtrOrRefStructTyV2 (.struct_ l fs) ||
        isIteratorReceiverV2 (.struct_ l fs) || isSeekEnv (.struct_ l fs)
    | .union_ l fs => isSupportedV2DataTy (.union_ l fs)
    | .recAdt id defn => isOwnedDataTyV2 (.recAdt id defn)
    | .adtEnum l vs =>
      isOwnedDataTyV2 (.adtEnum l vs) || isRefEnumTyV2 (.adtEnum l vs) ||
        isByteCow (.adtEnum l vs) || isRefHolderTyV2 (.adtEnum l vs)
    | .unsafeCell inner => isSupportedV2LocalTy inner
    | .atomic inner => isAtomicElemTyV2 inner
    | _ => false

  noncomputable def isSupportedV2LocalTyList : List MirTy → Bool
    | [] => true
    | t :: ts => isSupportedV2LocalTy t && isSupportedV2LocalTyList ts
end

/-- One byte slice and plain counters. The slice is first in declaration
order only. The byte decoder follows the captured offsets. See
`rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`,
`src/type-layout.md:184`: "There are no other guarantees of data layout made
by this representation." Exclude the reserved private layout ids. -/
noncomputable def isByteViewV2 : MirTy → Bool
  | .struct_ l (.ref _ (.slice (.int .i8 false)) :: fields) =>
    Nat.ble l.id 4294967295 && fields.all (fun field =>
      match field with
      | .int .isize false | .option (.int .isize false) => true
      | _ => false)
  | _ => false

/-- The input of a capture-free byte predicate. As in `prefixPairTb`,
the pair is a stack value with the captured tuple offsets. -/
noncomputable def isPrefixPairV2 : MirTy → Bool
  | .struct_ ⟨id, 16, 3, offsets⟩ [.ref .shared (.int .i8 false),
      .ref .shared (.int .i8 false)] =>
    Nat.ble id 4294967295 && (offsets == [0, 8] || offsets == [8, 0])
  | _ => false

noncomputable def isPrefixTempV2 : MirTy → Bool
  | .ref .shared (.ref .shared (.ref .shared (.int .i8 false))) => true
  | _ => false

noncomputable def isPrefixLocalV2 : MirTy → Bool
  | .ref .shared pair =>
    isPrefixPairV2 pair || isPrefixTempV2 (.ref .shared pair)
  | _ => false

/-- Only the two arguments of a static callback. No other argument
can access the two borrowed bytes. The environment has size zero and
the extra level of borrowing in PartialEq is local to the predicate. -/
noncomputable def prefixLocalsV2 (count : Nat) : List MirTy → Bool
  | .bool :: .ref _ (.struct_ ⟨_, 0, 0, []⟩ []) :: .ref .shared pair :: rest =>
    Nat.beq count 2 && isPrefixPairV2 pair &&
      rest.all (fun t => isSupportedV2LocalTy t || isPrefixTempV2 t)
  | _ => false

/-- A byte Cow can either own or borrow its key. A byte pair borrows
both slices. Neither is an owned or heap-free element. -/
noncomputable def isBorrowingVectorV2 : MirTy → Bool
  | .vec elem => tyHasHeapHandleV2 elem && (isByteCow elem || isBytePairV2 elem)
  | _ => false

noncomputable def isVectorElementV2 (elem : MirTy) : Bool :=
  isOwnedDataTyV2 elem || isBorrowingVectorV2 (.vec elem)

/-- A shared handle for a size query or a byte reader. The pointer
remains a loan on the entire handle. See serviceLoanV2. -/
noncomputable def isServiceFieldV2 : MirTy → Bool
  | .ref .shared (.opaqueHandle l) => opaqueHandleAdmitted l
  | _ => false

noncomputable def isServiceQueryV2 : MirTy → Bool
  | .struct_ _ fields =>
    Nat.beq (fields.filter isServiceFieldV2).length 1 &&
      Nat.ble (fields.filter isBorrowingVectorV2).length 1 &&
      fields.all (fun f => isServiceFieldV2 f || isBorrowingVectorV2 f || isOwnedDataTyV2 f)
  | _ => false

noncomputable def isServiceRefV2 : MirTy → Bool
  | .ref .shared pt => isServiceQueryV2 pt
  | _ => false

/-- A receiver may hold one vector of keys or pairs alongside ordinary
owned fields. Require a single such vector so the reference walk below
always sees every active borrow. -/
noncomputable def isBorrowingBufferV2 : MirTy → Bool
  | .struct_ _ fields =>
    Nat.beq (fields.filter isBorrowingVectorV2).length 1 &&
      fields.all (fun f => isBorrowingVectorV2 f || isOwnedDataTyV2 f)
  | t => isBorrowingVectorV2 t

/-- A shared entry can expose either slice. Both are read-only
and must be checked even if the selected method uses just one. -/
noncomputable def isEntryViewV2 : MirTy → Bool
  | .struct_ ⟨id, 32, 3, offsets⟩ [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))] =>
    Nat.ble id 4294967295 && (offsets == [0, 16] || offsets == [16, 0])
  | _ => false

/-- One private NonNull slot points at the beginning of the complete
ArcInner allocation. Capture checks the repr(C) offsets, Global, and
eight-byte alignment of the service. The reserved identity stores the
service id. The raw pointer records the extent, including both counts.
"ptr: NonNull<ArcInner<T>>", "strong: Atomic<usize>", "weak: Atomic<usize>"
and "data: T" (rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/sync.rs:269-276,387-397). -/
noncomputable def arcServiceLayout : MirTy → Option StructLayout
  | .struct_ ⟨id, 8, 3, [0]⟩ [.rawPtr .shared (.array (.int .i8 false) n)] =>
    if Nat.beq tp.ptrBytes 8 && StructIdRangeV2.serviceArc.has id &&
        Nat.blt 16 n && Nat.blt n tp.objSizeBound && Nat.beq (Nat.mod n 8) 0 then
      some ⟨id - StructIdRangeV2.serviceArc.start, n - 16, 3, []⟩
    else none
  | _ => none

noncomputable def isServiceArcRef : MirTy → Bool
  | .ref .shared pt => (arcServiceLayout pt).isSome
  | _ => false

/-- Four live loans and three zero-sized marker fields. A cursor
additionally owns its position and pending work. The root and each
element of the release list are plain data. -/
noncomputable def isTxnRecord : MirTy → Bool
  | .struct_ _ (.ref .mut root :: alloc :: .ref .mut (.vec elem) :: tracker :: rest) =>
    isSupportedV2DataTy root && !tyHasHeapHandleV2 root &&
      isServiceFieldV2 alloc && isSupportedV2DataTy elem &&
      !tyHasHeapHandleV2 elem && isServiceArcRef tracker &&
      match rest with
      | [.unit, .unit, .struct_ ⟨_, 0, 0, [0]⟩ [.unit]] => true
      | [state, .unit, .unit, .struct_ ⟨_, 0, 0, [0]⟩ [.unit]] => isEditState state
      | _ => false
  | _ => false

noncomputable def isEditReceiver (ty : MirTy) : Bool :=
  match ty with
  | .ref _ pt =>
    match pt with
    | .struct_ _ [_, _, _, _, _, _, _, _] => isTxnRecord pt
    | _ => false
  | _ => false

noncomputable def isEditLoan (t : MirTy) : Bool :=
  match t with
  | .ref .mut _ => isEditReceiver t
  | _ => false

/-- A consumed callback environment contains one exclusive reborrow.
No other field can have a destructor or borrow the cursor. -/
noncomputable def isEditEnv : MirTy → Bool
  | .struct_ ⟨id, 8, 3, [0]⟩ [t] => Nat.ble id 4294967295 && isEditLoan t
  | _ => false

noncomputable def isRunEnv : MirTy → Bool
  | .struct_ l [.ref .shared page, .ref .shared (.int .isize false),
      .ref .shared (.enum e)] =>
    Nat.ble l.id 4294967295 && isStorageRecord page && enumAdmitted e
  | _ => false

noncomputable def isGapEnv : MirTy → Bool
  | .struct_ ⟨id, 8, 3, [0]⟩ [.ref .shared (.int .isize false)] =>
    Nat.ble id 4294967295
  | _ => false

mutual
  /-- Return `true` when `ty` is `.unsafeCell`, `.atomic`, or contains one
  anywhere in its sub-structure. Reference validation skips decoding and
  initialization checks inside `.unsafeCell`/`.atomic` subtrees so shared
  interior-mutable memory stays opaque behind `&T`/`&[T]`. -/
  noncomputable def tyContainsUnsafeCellOrAtomic : MirTy → Bool
    | .unsafeCell _ | .atomic _ => true
    | .tuple fs | .struct_ _ fs | .union_ _ fs =>
      tyListContainsUnsafeCellOrAtomic fs
    | .adtEnum _ vs => tyListContainsUnsafeCellOrAtomic vs
    | .array elem _ | .slice elem | .option elem | .box elem | .vec elem =>
      tyContainsUnsafeCellOrAtomic elem
    | .recAdt _ defn => tyContainsUnsafeCellOrAtomic defn
    | _ => false

  noncomputable def tyListContainsUnsafeCellOrAtomic : List MirTy → Bool
    | [] => false
    | t :: ts =>
      tyContainsUnsafeCellOrAtomic t || tyListContainsUnsafeCellOrAtomic ts
end

/-- The allocator and owner are opaque services. The root and the
release list's elements exclude interior mutability. Such fields would
select opaque reference validation before checking the Arc counters.
A queue managed by external
contracts moves as a token. For concrete Arc fields use the same
layout and slot checks as transaction loans.
Only a reference to the whole record can cross the boundary. -/
noncomputable def isTableOwner : MirTy → Bool
  | .struct_ _ [.opaqueHandle a, .opaqueHandle b, root, queue,
      .vec elem, tracker, .unit, .unit] =>
    opaqueHandleAdmitted a && opaqueHandleAdmitted b &&
      isSupportedV2DataTy root && !tyHasHeapHandleV2 root &&
      !tyContainsUnsafeCellOrAtomic root && !tyContainsUnsafeCellOrAtomic elem &&
      ((arcServiceLayout queue).isSome || match queue with
        | .opaqueHandle ⟨_, 8, 3, []⟩ => true
        | _ => false) && isSupportedV2DataTy elem &&
      !tyHasHeapHandleV2 elem && (arcServiceLayout tracker).isSome
  | _ => false

noncomputable def isTableRef : MirTy → Bool
  | .ref _ pt => isTableOwner pt
  | _ => false

noncomputable def isTxnRef : MirTy → Bool
  | .ref _ pt => isTxnRecord pt || isTableOwner pt
  | _ => false

noncomputable def isTxnQuery : MirTy → Bool
  | .ref .shared pt => isTxnRecord pt
  | _ => false

/-- A pair of shared byte slices carries two independent borrow tags.
Ids above the 32-bit type namespace are reserved for private layouts. -/
noncomputable def isBytePairTb : MirTy → Bool
  | .struct_ l [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))] => Nat.ble l.id 4294967295
  | _ => false

noncomputable def isEntryVectorLoan : MirTy → Bool
  | .ref .shared (.vec e) => isBytePairV2 e || isBytePairTb e
  | _ => false

/-- A replacement-page constructor captures two shared services,
two optional widths and the vector of borrowed pairs. The only raw
slot is inside the checked Arc. No code sees the allocator's state. -/
noncomputable def isLeafFactory : MirTy → Bool
  | .struct_ ⟨id, 40, 3, [0, 8, 16, 24, 32]⟩ [alloc, tracker,
      .ref .shared (.option (.int .isize false)),
      .ref .shared (.option (.int .isize false)), entries] =>
    Nat.ble id 4294967295 && isServiceFieldV2 alloc && isServiceArcRef tracker &&
      isEntryVectorLoan entries
  | _ => false

noncomputable def isLeafFactoryRef : MirTy → Bool
  | .ref .shared t => isLeafFactory t
  | _ => false

-- Storage errors may reside in an immediate Result even when part of
-- their representation cannot be stored. Restrict inspection references
-- to checked cursor signatures. They are never ordinary storage types.
noncomputable def isTxnLocal (t : MirTy) : Bool :=
  isStatusRef t || isFailureRef t ||
  isTxnRef t || isTxnRecord t || isEditEnv t || isServiceArcRef t ||
    isLeafFactory t || isLeafFactoryRef t

/-- A builder has two shared services and one vector of pairs or keys.
All remaining fields are owned. A borrowing vector has an independent
loan for each borrowed element of its initialized prefix. -/
noncomputable def isServiceBufferV2 : MirTy → Bool
  | .struct_ l fields =>
    let data := fields.take (fields.length - 2)
    Nat.ble l.id 4294967295 && Nat.ble 2 fields.length &&
      (fields.drop data.length).all isServiceFieldV2 &&
      Nat.beq (data.filter isBorrowingVectorV2).length 1 &&
      data.all (fun t => isOwnedDataTyV2 t || isBorrowingVectorV2 t)
  | _ => false

noncomputable def isRecordIntoIter : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec e, .int .isize false] =>
    sliceIteratorIdV2 id && isStorageRecord e
  | _ => false

/-- A replacement leaf transfers its page number and owned upper key.
The iterator keeps the original Vec until all keys have been moved.
As in isOwnedKeyCursor the private position begins at zero. -/
noncomputable def isPageBoundV2 : MirTy → Bool
  | .struct_ ⟨id, 40, 3, [0, 16]⟩ [page, .vec (.int .i8 false)] =>
    Nat.ble id 4294967295 && isIntegerRecordTb page
  | _ => false

noncomputable def isBoundCursorV2 : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0]⟩ [.vec e]
  | .struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec e, .struct_ ⟨_, 0, 0, []⟩ []] =>
    sliceIteratorIdV2 id && isPageBoundV2 e
  | _ => false

/-- Only the two options compared to decide whether a replacement
still uses the same separator. Neither owns the bytes it exposes. -/
noncomputable def isBoundComparison : MirTy → Bool
  | .tuple [a, b] => MirTy.beq a b && match a with
    | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared (.slice (.int .i8 false))]] => true
    | _ => false
  | _ => false

/-- Unlike an owning iterator, a shared one may also read a Vec of
bytes or a child record with an optional owned upper bound. -/
noncomputable def isSharedRecord : MirTy → Bool
  | .vec (.int .i8 false) => true
  | .struct_ _ [page, .int .i128 false, .option (.vec (.int .i8 false))] =>
    isStorageRecord page
  | t => isStorageRecord t || isPageBoundV2 t

/-- Children own their optional upper bound. A path element owns a
page lease and the index of the child chosen during descent. -/
noncomputable def isSplicedChild : MirTy → Bool
  | .struct_ l [page, .int .i128 false, .option (.vec (.int .i8 false))] =>
    Nat.ble l.id 4294967295 && isStorageRecord page
  | _ => false

/-- Both directions use a private half-open interval. The vector
retains its capacity and current upper bound. The second field
stores the lower bound. Drop frees a drained buffer. Nonempty
intervals need the external destructor. See exhaustedPathV2. -/
noncomputable def isPathCursor : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec e, .int .isize false] =>
    sliceIteratorIdV2 id && isPathElement e
  | _ => false

noncomputable def isReversibleCursorV2 (ty : MirTy) : Bool :=
  isPathCursor ty || (isRecordIntoIter ty && match ty with
    | .struct_ _ [.vec e, _] => isRangePairV2 e
    | _ => false)

/-- An entry guard owns one of several nominal leases or a byte
vector. Every remaining field must be owned data. Expect moves the
active payload together with its tag. -/
noncomputable def isLeaseGuardV2 (ty : MirTy) : Bool :=
  match ty with
  | .struct_ _ [.adtEnum _ [.struct_ _ [.opaqueHandle _],
      .struct_ _ [.opaqueHandle _], .struct_ _ [.vec (.int .i8 false)],
      .struct_ _ [.opaqueHandle _]], .int .isize false, .int .isize false,
      .adtEnum _ _, .unit] => isOwnedDataTyV2 ty
  | _ => false

noncomputable def isPlanOrChild (t : MirTy) : Bool :=
  MirTy.beq t (.range (.int .isize false)) || isSplicedChild t

noncomputable def isSharedRecordCursor : MirTy → Bool
  | .struct_ ⟨id, 24, 3, [0, 16]⟩
      [.ref .shared (.slice (.range (.int .isize false))), .int .isize false] =>
    sliceIteratorIdV2 id
  | .struct_ ⟨id, 16, 3, [0]⟩ [.ref .shared (.slice e)] =>
    sliceIteratorIdV2 id && (isSharedRecord e || isPathElement e)
  | _ => false

noncomputable def isRecordCursorLocal : MirTy → Bool
  -- The plan reference and its argument tuple for a closure call.
  | .ref .shared (.range (.int .isize false))
  | .ref .shared (.ref .mut (.range (.int .isize false)))
  | .tuple [.ref .shared (.range (.int .isize false))] => true
  -- Enumerate yields a plan item and wraps it in Option.
  | .tuple [.int .isize false, .ref .shared (.range (.int .isize false))]
  | .option (.tuple [.int .isize false, .ref .shared (.range (.int .isize false))]) =>
    true
  | .ref .mut t => isSharedRecordCursor t || isRecordIntoIter t || isPathCursor t
  | t => isSharedRecordCursor t || isRecordIntoIter t || isPathCursor t || isFrameCursor t

/-- A split returns the two page leases and their separating key.
The page type must agree, including its nominal id. Result and the
ControlFlow produced by `?` put the triple in variant zero. -/
noncomputable def isSplitTupleV2 : MirTy → Bool
  | .struct_ l [.opaqueHandle a, key, .opaqueHandle b] =>
    Nat.ble l.id 4294967295 && MirTy.beq (.opaqueHandle a) (.opaqueHandle b) &&
      opaqueHandleAdmitted a && isByteCow key
  | _ => false

noncomputable def isSplitResultV2 : MirTy → Bool
  | .adtEnum _ [.struct_ _ [ok], .struct_ _ [err]] =>
    isSplitTupleV2 ok && isOwnedDataTyV2 err
  | _ => false

/-- Iter stores the remaining slice. Take also stores the limit.
Map adds a zero-sized mapper. A pair mapper traverses the selected
prefix, a Cow mapper traverses a bounded iterator. See the source for
Take in sliceNextValue and for Map in isIndexMapTb. -/
noncomputable def isBufferCursorWith (pair : MirTy → Bool) : MirTy → Bool
  | .struct_ ⟨id, 16, 3, [0]⟩ [.ref .shared (.slice e)]
  | .struct_ ⟨id, 24, 3, [0, 16]⟩ [.ref .shared (.slice e), .int .isize false] =>
    sliceIteratorIdV2 id && (isByteCow e || pair e)
  | .struct_ ⟨id, 24, 3, [0, 16, 24]⟩ [.ref .shared (.slice e), .int .isize false,
      .struct_ ⟨_, 0, 0, []⟩ []] =>
    sliceIteratorIdV2 id && isByteCow e
  | .struct_ ⟨id, 16, 3, [0, 16]⟩ [.ref .shared (.slice e),
      .struct_ ⟨_, 0, 0, []⟩ []] =>
    sliceIteratorIdV2 id && pair e
  | _ => false

noncomputable def isBufferCursorV2 := isBufferCursorWith isBytePairV2

noncomputable def isSplitLoanV2 : MirTy → Bool
  | .ref .shared (.slice e) => isBytePairV2 e || isByteCow e
  | .ref .shared e | .option (.ref .shared e) => isBytePairV2 e
  | .ref .mut c => isBufferCursorV2 c
  | c => isBufferCursorV2 c

/-- The iterator over Copy pairs owns its Vec and a private position.
The position represents the distance from buf to ptr in elements.
"IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:3959-3973. -/
noncomputable def isPairCursorV2 : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec elem, .int .isize false] =>
    sliceIteratorIdV2 id && isBytePairV2 elem
  | _ => false

/-- The shared predicate borrows a flag, a page, an index and two byte
slices. No field grants write access. The owning callback instead moves
just a range together with a shared page loan, so the false arm of
`bool::then` has no destructor to run. Capture checks the closure kind.
"if self { Some(f()) } else { None }"
(library/core/src/bool.rs:65-67, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1). -/
noncomputable def isSharedQueryEnv : MirTy → Bool
  | .struct_ l [.ref .shared .bool, .ref .shared (.opaqueHandle _),
      .ref .shared (.int .isize false), .ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))] => Nat.ble l.id 4294967295
  | _ => false

noncomputable def isQueryRef : MirTy → Bool
  | .ref .shared t => isSharedQueryEnv t
  | _ => false

noncomputable def isGuardEnv : MirTy → Bool
  | .struct_ l [.ref .shared (.opaqueHandle _), .range (.int .isize false)]
  | .struct_ l [.range (.int .isize false), .ref .shared (.opaqueHandle _)] =>
    Nat.ble l.id 4294967295
  | _ => false

noncomputable def pageSpaceQuery : List MirTy → Bool
  | [t] => isQueryRef t
  | .ref .shared (.opaqueHandle _) :: .int .isize false ::
    .option (.int .isize false) :: .option (.int .isize false) ::
    .ref .shared (.slice (.int .i8 false)) :: more =>
    match more with
    | [] | [.ref .shared (.slice (.int .i8 false))] => true
    | _ => false
  | _ => false

/-- Admit a metadata-only local in the presence of a borrowed page.
bodyMixesRefsAndRawPtrsV2 checks every use of this temporary. -/
noncomputable def isRangeMetadataV2 : MirTy → Bool
  | .rawPtr .shared (.slice (.range (.int .isize false))) => true
  | _ => false

/-- A removal plan pairs indexes with key and value spans. Its four
counters are data. All three slices are separate shared loans. -/
noncomputable def isRemovalPlanV2 : MirTy → Bool
  | .struct_ l [.ref .shared (.slice (.int .isize false)),
      .ref .shared (.slice (.range (.int .isize false))),
      .ref .shared (.slice (.range (.int .isize false))),
      .int .isize false, .int .isize false, .int .isize false, .int .isize false] =>
    Nat.ble l.id 4294967295
  | _ => false

/-- An accessor borrows a single service and holds the key count
and an optional fixed width. Capture requires an explicit external
declaration for the service. Ordinary field operations cannot read
its contents. -/
noncomputable def isReaderRefV2 : MirTy → Bool
  | .ref .shared (.struct_ _ [service, .int .isize false,
      .option (.int .isize false)]) => isServiceFieldV2 service
  | _ => false

/-- The only upvar is a shared, frozen branch accessor. -/
noncomputable def isBranchEnvV2 : MirTy → Bool
  | .struct_ ⟨id, 8, 3, [0]⟩ [view] => Nat.ble id 4294967295 && isReaderRefV2 view
  | _ => false

noncomputable def isBranchCallbackV2 : MirTy → Bool
  | .ref _ t => isBranchEnvV2 t
  | _ => false

/-- Map of an integer range by a shared closure, or a map of the
replacement slice by an empty closure. Each returns the same child
description. See childChainNextV2 for the pinned adapter. -/
noncomputable def isChildMapV2 : MirTy → Bool
  | .struct_ ⟨id, 24, 3, [0, 16]⟩ [.range (.int .isize false), .ref .shared env] =>
    sliceIteratorIdV2 id && isBranchEnvV2 env
  | .struct_ ⟨id, 16, 3, [0, 16]⟩ [.ref .shared (.slice e),
      .struct_ ⟨_, 0, 0, []⟩ []] =>
    sliceIteratorIdV2 id && isPageBoundV2 e
  | _ => false

/-- The second chain appends a range of the same type as the first.
The logical fields occupy 64 bytes. The receiver loan spans the full
72-byte rustc layout, including space for the outer option tag. -/
noncomputable def isChildChainV2 (complete : Bool) : MirTy → Bool
  | .struct_ l (.range (.int .isize false) :: .ref .shared env ::
      .ref .shared (.slice e) :: .struct_ ⟨_, 0, 0, []⟩ [] :: tail) =>
    sliceIteratorIdV2 l.id && Nat.beq l.alignLog2 3 &&
      isBranchEnvV2 env && isPageBoundV2 e &&
      if complete then
        Nat.beq l.size 72 && l.fieldOffsets == [0, 16, 24, 40, 40, 56] &&
          MirTy.beqList tail [.range (.int .isize false), .ref .shared env]
      else Nat.beq l.size 40 && l.fieldOffsets == [0, 16, 24, 40] && tail.isEmpty
  | _ => false

noncomputable def isChildCursorV2 : MirTy → Bool
  | .ref .mut t => isChildChainV2 true t
  | t => isChildMapV2 t || isChildChainV2 false t || isChildChainV2 true t

/-- The optional slice is an immediate Option in Profile v2 and
a layout-carrying enum under Tree Borrows. -/
noncomputable def isChildViewV2 : MirTy → Bool
  | .tuple [page, .int .i128 false, key] =>
    isIntegerRecordTb page && match key with
      | .option (.ref .shared (.slice (.int .i8 false)))
      | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared (.slice (.int .i8 false))]] => true
      | _ => false
  | _ => false

noncomputable def isChildOptionV2 : MirTy → Bool
  | .option t => isChildViewV2 t
  | _ => false

/-- The standard Map stores "Map { iter, f }". Its logical fields
are private to the local that will be moved to the consumer.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/adapters/map.rs:66-71. -/
noncomputable def isRangeMapV2 : MirTy → Bool
  | .struct_ ⟨id, 24, 3, [0, 16]⟩ [.range (.int .isize false), env] =>
    sliceIteratorIdV2 id && isBranchEnvV2 env
  | _ => false

/-- The immutable entry mapper borrows the owner of both the ring
and the byte vector. This is a thin reference to the complete buffer. -/
noncomputable def isEntryMapperEnv : MirTy → Bool
  | .struct_ ⟨id, 8, 3, [0]⟩ [.ref .shared
      (.struct_ ⟨_, 56, 3, [0, 32]⟩ [ring, .vec (.int .i8 false)])] =>
    Nat.ble id 4294967295 && (dequeSlotV2 ring).isSome
  | _ => false

/-- "i1: slice::Iter<'a, T>," and "i2: slice::Iter<'a, T>," at
library/alloc/src/collections/vec_deque/iter.rs:13-21. Both iterators
have a single element type. The second one carries the wrapped suffix.
Map appends its private closure field. See isRangeMapV2 for the pin. -/
noncomputable def isRingCursorV2 : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0, 16]⟩ [.ref .shared (.slice e), .ref .shared (.slice f)] =>
    sliceIteratorIdV2 id && isRangePairV2 e && MirTy.beq e f
  | _ => false

noncomputable def isEntryMapV2 : MirTy → Bool
  | .struct_ ⟨id, 40, 3, [0, 16, 32]⟩ [.ref .shared (.slice e), .ref .shared (.slice f), env] =>
    sliceIteratorIdV2 id && isRangePairV2 e && MirTy.beq e f && isEntryMapperEnv env
  | _ => false

noncomputable def isEntryBufferRef : MirTy → Bool
  | .ref .shared (.struct_ ⟨_, 56, 3, [0, 32]⟩ [ring, .vec (.int .i8 false)]) =>
    (dequeSlotV2 ring).isSome
  | _ => false

noncomputable def isPairMapV2 : MirTy → Bool
  | .struct_ ⟨id, 16, 3, [0, 16]⟩ [.ref .shared (.slice e),
      .struct_ ⟨_, 0, 0, []⟩ []] =>
    sliceIteratorIdV2 id && (isBytePairV2 e || isBytePairTb e)
  | _ => false

noncomputable def isBufferViewV2 (pt : MirTy) : Bool :=
  isSharedOptionV2 pt || isRemovalPlanV2 pt || isSharedQueryEnv pt || isBranchEnvV2 pt ||
  isLeafFactory pt || isEntryMapperEnv pt ||
  isBorrowingBufferV2 pt || isServiceQueryV2 pt || isEntryViewV2 pt ||
    isServiceBufferV2 pt || isPairCursorV2 pt ||
    isTxnRecord pt || isTableOwner pt || (arcServiceLayout pt).isSome ||
    isSeekEnv pt || isFetchEnv pt

/-- A reader with a shared byte slice is a shared view only. In
particular a user record with a single such field cannot stand in
for a mutable iterator receiver. A writer borrows a mutable slice. -/
noncomputable def isByteViewRefV2 : MirTy → Bool
  | .ref .mut (.struct_ _ (.ref .shared (.slice (.int .i8 false)) :: _)) => false
  | .ref mu pt => isByteViewV2 pt || isBorrowingBufferV2 pt ||
      isServiceRefV2 (.ref mu pt) || isServiceBufferV2 pt || isBranchEnvV2 pt ||
      (Mutability.beq mu .shared &&
        (isEntryViewV2 pt || isRemovalPlanV2 pt || isSharedQueryEnv pt)) ||
      isTxnRef (.ref mu pt) || isServiceArcRef (.ref mu pt) ||
      isFetchEnv pt || (Mutability.beq mu .mut && isSeekEnv pt)
  | _ => false

/-- A slice mapper stores a single shared borrow of a byte view. Both
the view and its slice must be shared. No mapper can capture a writer. -/
noncomputable def isReadViewV2 : MirTy → Bool
  | .struct_ l (.ref .shared pt :: rest) =>
    isByteViewV2 (.struct_ l (.ref .shared pt :: rest))
  | _ => false

noncomputable def isIndexEnvV2 : MirTy → Bool
  | .struct_ ⟨id, 8, 3, [0]⟩ [.ref .shared view] =>
    Nat.ble id 4294967295 && isReadViewV2 view
  | _ => false

/-- The logical Map state stores the unconsumed indices and the closure.
Only the adapter reads it. See isIndexMapTb for the pinned fields. -/
noncomputable def isIndexCursorV2 : MirTy → Bool
  | .struct_ ⟨id, 24, 3, [0, 16]⟩ [.ref .shared (.slice (.int .isize false)), env] =>
    sliceIteratorIdV2 id && isIndexEnvV2 env
  | _ => false

noncomputable def isIndexLocalV2 : MirTy → Bool
  | .ref .mut env => isIndexEnvV2 env
  | t => isIndexEnvV2 t || isIndexCursorV2 t

noncomputable def isMapLocalV2 (t : MirTy) : Bool :=
  isSupportedV2LocalTy t ||
    match t with
    | .ref .shared view => isReadViewV2 view
    | _ => false

/-- A Map cursor stays private to its caller, which takes just the
shared byte view and shared indices. The callback receives a mutable
environment and a shared reference to one index. -/
noncomputable def indexLocalsV2 (count : Nat) : List MirTy → Bool
  | ret :: .ref .shared view :: .ref .shared (.slice (.int .isize false)) :: rest =>
    Nat.beq count 2 && isSupportedV2DataTy ret && isReadViewV2 view &&
      rest.all (fun t => isMapLocalV2 t || isIndexCursorV2 t || isIndexEnvV2 t)
  | .int .isize false :: .ref .mut env :: .ref .shared (.int .isize false) :: rest =>
    Nat.beq count 2 && isIndexEnvV2 env &&
      rest.all isMapLocalV2
  | _ => false

/-- Two owners, an optional cached lease and plain metadata. Nested
key arguments remain shared throughout the lookup. The entry checks
validate both the key slot and its referent. -/
noncomputable def isCachedReaderV2 : MirTy → Bool
  | .ref .shared (.struct_ _ (.opaqueHandle a :: .opaqueHandle b ::
      .adtEnum _ [.struct_ _ [], .struct_ _ [.opaqueHandle page]] :: rest)) =>
    opaqueHandleAdmitted a && opaqueHandleAdmitted b && opaqueHandleAdmitted page &&
      rest.all isSupportedV2DataTy
  | _ => false

/-- The callback takes its immutable environment by value. Its first
borrow names a read-only byte view and its second names a lease. -/
noncomputable def isLeaseMapper : MirTy → Bool
  | .struct_ ⟨id, 16, 3, [0, 8]⟩ [.ref .shared view, lease] =>
    Nat.ble id 4294967295 && isReadViewV2 view && isServiceFieldV2 lease
  | _ => false

/-- A lookup lends its two references only to the index callback.
Neither call can export borrows. The callback moves an owned guard
into Some. See selectLeaseMap and CallVia.optionMap. -/
noncomputable def leaseLookupLocals (count : Nat) : List MirTy → Bool
  | ret :: first :: rest =>
    match count, rest with
    | 2, .int .isize false :: temps =>
      isLeaseMapper first && isLeaseGuardV2 ret && temps.all isMapLocalV2
    | 3, lease :: .ref .shared (.slice (.int .i8 false)) :: temps =>
      isCachedReaderV2 first && isServiceFieldV2 lease && isOwnedDataTyV2 ret &&
        temps.all (fun t => isMapLocalV2 t || isReaderRefV2 t || isLeaseMapper t)
    | _, _ => false
  | _ => false

/-- Queries may also receive a position. Forwarding both child and
key writes borrows one mutable key builder and the shared accessor.
Only the service contract can supply a byte slice for a handle. -/
noncomputable def readerLocalsV2 (count : Nat) : List MirTy → Bool
  | ret :: first :: rest =>
    let ordinary := fun t => isSupportedV2LocalTy t || isReaderRefV2 t
    let scan := match count, first, rest with
      | 1, .ref .mut (.struct_ _ [.vec e, .option (.int .isize false),
          .opaqueHandle h, .enum hint]), _ =>
        isStorageRecord e && opaqueHandleAdmitted h && enumAdmitted hint
      | 3, .ref .mut (.struct_ _ [.opaqueHandle a, root, .opaqueHandle q,
          .option (.int .isize false), .option (.int .isize false)]),
          key :: .ref .shared (.opaqueHandle idx) :: _ =>
        opaqueHandleAdmitted a && opaqueHandleAdmitted q && opaqueHandleAdmitted idx &&
          isSupportedV2DataTy root && isStorageRecord key
      | 3, .ref .shared frame, d :: .option (.int .isize false) :: _ =>
        isPathElement frame && isSupportedV2DataTy d
      | 4, .opaqueHandle h, pos :: .ref .mut (.vec e) :: .ref .mut fetch :: _ =>
        opaqueHandleAdmitted h && isCursorPosition pos && isPathElement e && isFetchEnv fetch
      | _, _, _ => false
    if scan then isOwnedDataTyV2 ret && rest.all (fun t =>
      ordinary t || isCursorPosition t || isMapLocalV2 t ||
      match first, t with
      | .ref .mut (.struct_ _ [.opaqueHandle _, _, .opaqueHandle _, _, _]),
        .ref .mut (.struct_ l [.ref .mut (.slice (.int .i8 false))]) =>
        Nat.ble l.id 4294967295
      | _, _ => false)
    -- Endpoint lookups pass an owned lease and the current depth.
    else if Nat.beq count 3 && isCachedReaderV2 first then
      match rest with
      | .opaqueHandle l :: .int .isize false :: temps =>
        opaqueHandleAdmitted l && isOwnedDataTyV2 ret &&
          temps.all (fun t => isMapLocalV2 t || isReaderRefV2 t)
      | _ => false
    else if isBranchCallbackV2 first then
      Nat.beq count 2 && (isSplicedChild ret || isStorageRecord ret || isChildViewV2 ret) &&
        (match rest with | .int .isize false :: _ => true | _ => false) &&
        rest.all (fun t => ordinary t || match t with
          | .ref .shared (.slice (.int .i8 false))
          | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared (.slice (.int .i8 false))]] =>
            true
          | _ => false)
    else if isReaderRefV2 first then
      (Nat.beq count 1 || (Nat.beq count 2 && match rest with
        | .int .isize false :: _ | .ref .shared (.slice (.int .i8 false)) :: _ => true
        | t :: _ => isCursorPosition t
        | _ => false)) && isSupportedV2LocalTy ret && rest.all ordinary
    else match ret, first, rest with
      | .unit, .ref .mut (.struct_ l fields), view :: temps =>
        Nat.beq count 2 && isReaderRefV2 view &&
          (isBorrowingBufferV2 (.struct_ l fields) ||
            isServiceBufferV2 (.struct_ l fields)) &&
          fields.any (fun t => match t with
            | .vec elem => isByteCow elem
            | _ => false) &&
          temps.all (fun t => ordinary t || MirTy.beq t first)
      | _, _, _ => false
  | _ => false

/-- Sizing reads a shared builder. Planning can additionally read an
accessor and a shared slice of positions. The latter two have the same
types as the corresponding inputs to the index mapper. -/
noncomputable def serviceLocalsV2 (count : Nat) : List MirTy → Bool
  | ret :: first :: rest =>
    (isServiceRefV2 first || isTxnQuery first) && isSupportedV2DataTy ret &&
      ((Nat.beq count 1 && MirTy.beq ret .bool && rest.all (fun t =>
        isSupportedV2LocalTy t || match t with
        | .ref .shared (.vec elem) => isBorrowingVectorV2 (.vec elem)
        | _ => false)) ||
       (Nat.beq count 3 && indexLocalsV2 2 (ret :: rest) && rest.all isMapLocalV2))
  | _ => false

/-- A callback after a successful seek returns the guard pair or a
storage failure. Failure inspection instead consumes just a shared
reference to the error, returning unit. -/
noncomputable def isEditResult : MirTy → Bool
  | .adtEnum _ [.struct_ _ [.adtEnum _ [.struct_ _ [], .struct_ _ [.struct_ _ [k, v]]]],
      .struct_ _ [err]] => isLeaseGuardV2 k && isLeaseGuardV2 v && isStorageFailure err
  | _ => false

noncomputable def editLocalV2 (buffer : MirTy → Bool) (t : MirTy) : Bool :=
  isSupportedV2LocalTy t || isByteViewRefV2 t ||
    (isTxnLocal t && !isFailureRef t) || buffer t ||
    isReaderRefV2 t || isCursorPosition t || isRecordCursorLocal t ||
    isPairCursorV2 t || isBoundCursorV2 t || isRingCursorV2 t || isEntryMapV2 t ||
    isFetchEnv t || isSeekEnv t || match t with
    | .ref .mut cur => isPairCursorV2 cur
    | .ref .shared (.adtEnum _ [.struct_ _ [],
        .struct_ _ [.ref .shared (.int .isize false)]])
    | .ref .shared (.option (.ref .shared (.int .isize false))) => true
    | _ => false

/-- The constructor takes the four loans verbatim. A receiver can
forward them or read a size for planning. No borrow escapes. -/
noncomputable def transactionLocalsWith (buffer : MirTy → Bool) (count : Nat) : List MirTy → Bool
  | ret :: first :: rest =>
    -- A table method may have the same number of temporaries. Only a
    -- read cursor inspecting its status uses this special signature.
    let inspection := match first, rest with
      | .ref .mut cursor, [arg, .unit, .bool, .ref .shared status] =>
        isReadCursor cursor && isStatusRef (.ref .shared status) &&
          Nat.beq count 2 && MirTy.beq arg status && MirTy.beq ret arg
      | _, _ => false
    if inspection then true
    else if isEditEnv first then
      match rest with
      | arg :: temps =>
        Nat.beq count 2 &&
          ((MirTy.beq arg .unit && isEditResult ret) ||
            (MirTy.beq ret .unit && isFailureRef arg)) &&
          temps.all (fun t => isSupportedV2LocalTy t || isEditLoan t)
      | _ => false
    else if isEditReceiver first then
      Nat.blt 0 count && (isOwnedDataTyV2 ret || match ret with
        | .ref .shared e => isPathElement e
        | _ => Nat.beq count 1 && isTxnRecord ret && !isEditReceiver (.ref .mut ret)) &&
      (rest.take (count - 1)).all (fun t => isSupportedV2LocalTy t &&
        (isOwnedDataTyV2 t || isCursorPosition t || match t with
          | .ref .shared (.slice (.int .isize false))
          | .ref .shared (.slice (.int .i8 false)) => true
          | _ => false)) &&
      (rest.drop (count - 1)).all (editLocalV2 buffer)
    else if isTxnRecord ret then
      match ret with
      | .struct_ _ fields =>
        (Nat.beq count 4 || (Nat.beq count 5 && Nat.beq fields.length 8)) &&
          MirTy.beqList (fields.take count) ((first :: rest).take count) &&
          (rest.drop (count - 1)).all (fun t => isSupportedV2LocalTy t ||
            MirTy.beqList [t] ((fields.drop 3).take 1))
      | _ => false
    else if isLeafFactoryRef first then
      Nat.beq count 2 && buffer ret &&
        (match rest with | .ref .shared (.range (.int .isize false)) :: _ => true | _ => false) &&
        rest.all (fun t => isSupportedV2LocalTy t || isServiceArcRef t ||
          isEntryVectorLoan t || isSplitLoanV2 t || buffer t || match t with
          | .ref .shared (.slice e) => isBytePairTb e
          | .ref _ pt => buffer pt || isBytePairTb pt || isBufferCursorWith isBytePairTb pt
          | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared e]] => isBytePairTb e
          | _ => isBufferCursorWith isBytePairTb t)
    else if isTxnQuery first && !(Nat.beq count 2 && rest.any isLeafFactory &&
        (rest.take 1).all isEntryBufferRef) then
      Nat.beq count 3 && serviceLocalsV2 count (ret :: first :: rest)
    else Nat.blt 0 count && isTxnRef first && isOwnedDataTyV2 ret &&
      (rest.take (count - 1)).all (fun t =>
        match t with
        | .ref .shared (.slice (.int .isize false))
        | .ref .shared (.slice (.int .i8 false)) => true
        | .ref .shared (.ref .shared (.slice (.int .i8 false))) => true
        | .ref .shared (.opaqueHandle l) => opaqueHandleAdmitted l
        | .ref .shared (.slice e) => isSplicedChild e
        | .ref .shared pt => isEntryBufferRef t || isReadViewV2 pt || isSupportedV2DataTy pt
        | _ => isOwnedDataTyV2 t) &&
      (rest.drop (count - 1)).all (fun t =>
        isSupportedV2LocalTy t || isServiceArcRef t || MirTy.beq t first ||
        (isTableRef first && (isTxnRecord t || isTxnRef t || isEditEnv t)) ||
        isByteViewRefV2 t || buffer t || isSplitTupleV2 t || isSplitResultV2 t ||
        isLeafFactory t || isLeafFactoryRef t || isEntryVectorLoan t || isEntryMapV2 t ||
        isSplitLoanV2 t || isBufferCursorWith isBytePairTb t ||
        (match t with
        | .vec e | .ref .shared (.slice e) | .ref .shared e => isBytePairV2 e || isBytePairTb e
        | _ => false) ||
        isBranchEnvV2 t || isBranchCallbackV2 t || isRangeMapV2 t ||
        isBoundCursorV2 t || isBoundComparison t ||
        isChildCursorV2 t || isChildOptionV2 t || isChildViewV2 t ||
        isRecordCursorLocal t || isQueryRef t || isSharedQueryEnv t || isGuardEnv t ||
        match t with
        | .ref .shared (.adtEnum _ [.struct_ _ [],
            .struct_ _ [.ref .shared (.slice (.int .i8 false))]]) => true
        | .ref _ pt => buffer pt
        | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared (.slice (.int .i8 false))]] =>
          true
        | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .shared e]] => isSharedRecord e
        | .adtEnum _ [.struct_ _ [], .struct_ _ [.ref .mut e]] => isPlanOrChild e
        | .adtEnum _ [.struct_ _ [], .struct_ _ [entry]] => isEntryViewV2 entry
        | _ => false)
  | _ => false

noncomputable def transactionLocals := transactionLocalsWith isServiceBufferV2

/-- A writer can forward a single reborrow to another method with
the same receiver layout. The caller supplies a read-only source
and an optional position, a list of positions, or a shared enum
of owned removal data. All other inputs stay in the usual fragment. -/
noncomputable def forwardingInputsV2 : MirTy → List MirTy → Bool
  | .unit, [.ref .mut (.struct_ l fields), .adtEnum k vs] =>
    (isBorrowingBufferV2 (.struct_ l fields) ||
        isServiceBufferV2 (.struct_ l fields)) &&
      isByteCow (.adtEnum k vs) &&
      fields.any (fun t => MirTy.beq t (.vec (.adtEnum k vs)))
  | .unit, [.ref .mut (.struct_ l fields), .ref .shared (.vec (.int .i8 false))] =>
    (isBorrowingBufferV2 (.struct_ l fields) ||
        isServiceBufferV2 (.struct_ l fields)) &&
      fields.any (fun t => match t with
        | .vec elem => isByteCow elem
        | _ => false)
  | .unit, [.ref .mut (.struct_ _ [ring, .vec (.int .i8 false)]),
      .ref .shared view, .ref .shared (.slice (.int .isize false)), .bool] =>
    (dequeSlotV2 ring).isSome && isReadViewV2 view
  | .unit, [.ref .mut (.struct_ l fields), .ref .shared view, last] =>
    (isBorrowingBufferV2 (.struct_ l fields) ||
            isServiceBufferV2 (.struct_ l fields)) &&
      fields.any (fun t => match t with
        | .vec elem => isBytePairV2 elem
        | _ => false) &&
      isReadViewV2 view &&
      (match last with
      | .ref .shared (.slice (.int .isize false))
      | .option (.int .isize false) => true
      | .ref .shared (.adtEnum e fs) => isOwnedDataTyV2 (.adtEnum e fs)
      | _ => false)
  | _, _ => false

/-- An unread shared service pointer names a real, nonempty referent
with the captured size and alignment in the reserved extent namespace.
The constructor and consuming projection use the same representation. -/
noncomputable def isBufferServiceV2 : MirTy → Bool
  | .ref .shared (.struct_ ⟨id, size, _, []⟩ []) =>
    Nat.ble 12884901888 id && Nat.blt id 17179869184 && Nat.blt 0 size
  | _ => false

/-- A constructor returns an owner with two shared, unobserved
service pointers. Only the temporary vectors it allocates may have
borrowing elements. They are never constructor parameters. -/
noncomputable def freshBufferLocalsV2 (count : Nat) : List MirTy → Bool
  | .struct_ l fields :: x :: y :: rest =>
    let borrowed := fun t => match t with
      | MirTy.vec e => isBytePairV2 e || isByteCow e
      | _ => false
    let data := fields.take (fields.length - 2)
    (Nat.beq count 4 || Nat.beq count 5) &&
      ((isBufferServiceV2 x && isBufferServiceV2 y) ||
        isServiceBufferV2 (.struct_ l fields)) &&
      MirTy.beqList (fields.drop data.length) [x, y] &&
      Nat.beq (data.filter borrowed).length 1 &&
      data.all (fun t => borrowed t || isOwnedDataTyV2 t) &&
      (match rest.take (count - 2) with
       | [.int .isize false, .option (.int .isize false)]
       | [.int .isize false, .option (.int .isize false),
          .option (.int .isize false)] => true
       | _ => false) &&
      (rest.drop (count - 2)).all (fun t => borrowed t || isSupportedV2LocalTy t)
  | _ => false

/-- Vec::into_iter leaves the pointer at the start and the capacity
unchanged. Map stores the iterator and the zero-sized function item.
Neither may advance before collection. The logical vector and function
item determine the state, not the bytes of the private cursor.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:3959-3973
"IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }"
library/core/src/iter/adapters/map.rs:61-65 "pub(crate) iter: I". -/
noncomputable def isOwnedKeyCursor : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0]⟩ [.vec e]
  | .struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec e, .fnDef _] =>
    sliceIteratorIdV2 id && isByteCow e &&
      match e with
      | .adtEnum l _ => Nat.beq l.size 24 && Nat.beq l.alignLog2 3
      | _ => false
  | _ => false

/-- The only input is a buffer owner. The body can take out its
child vector and its keys. Field views have two unobserved slots.
A full builder carries two validated service loans instead. -/
noncomputable def takeBufferLocalsV2 (count : Nat) : List MirTy → Bool
  | .struct_ _ [out, .vec (.vec (.int .i8 false))] ::
      .struct_ _ (child :: .vec key :: rest) :: temps =>
    Nat.beq count 1 && isByteCow key && isOwnedDataTyV2 out && MirTy.beq out child &&
      Nat.ble 2 rest.length &&
      (rest.take (rest.length - 2)).all (fun t =>
        isOwnedDataTyV2 t && !tyHasHeapHandleV2 t) &&
      ((rest.drop (rest.length - 2)).all isBufferServiceV2 ||
        (rest.drop (rest.length - 2)).all isServiceFieldV2) &&
      temps.all (fun t => isSupportedV2LocalTy t || isOwnedKeyCursor t ||
        MirTy.beq t (.vec key))
  | _ => false

/-- A consuming builder has a single owner argument. Its locals may
borrow that owner or transfer a vector into a private cursor. No cursor
or borrowing vector can cross the function boundary. -/
noncomputable def buildBufferLocalsV2 (count : Nat) : List MirTy → Bool
  | ret :: owner :: rest =>
    (Nat.beq count 1 ||
      (Nat.beq count 2 && match rest with
        | .int .isize false :: _ => true
        | _ => false)) &&
      (isOwnedDataTyV2 ret || isSplitResultV2 ret) &&
      isServiceBufferV2 owner &&
      rest.all (fun t => isSupportedV2LocalTy t || isByteViewRefV2 t ||
        MirTy.beq t owner || isSplitLoanV2 t || isSplitTupleV2 t || isSplitResultV2 t ||
        isBorrowingVectorV2 t || isPairCursorV2 t || match t with
        | .ref .mut cursor => isPairCursorV2 cursor
        | .ref .shared pt => MirTy.beq pt owner
        | _ => false)
  | _ => false

/-- Only a closed pair-to-usize mapper crosses the range planner's
argument boundary. Its first argument has one direct specialization. -/
noncomputable def isPlannerBody (count : Nat) : List MirTy → Bool
  | .vec (.range (.int .isize false)) :: it :: .option (.int .isize false) ::
      .option (.int .isize false) :: .int .isize false :: rest =>
    Nat.beq count 4 && isPairMapV2 it &&
      rest.all (fun t => isSupportedV2LocalTy t || MirTy.beq t it || MirTy.beq t (.ref .mut it))
  | _ => false

/-- The only mutable parameter is the closure's local environment.
Its entry buffer and both range fields are borrowed immutably.
The returned slices point into the byte buffer. -/
noncomputable def entryMapperLocalsV2 (count : Nat) : List MirTy → Bool
  | .tuple [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))] ::
      .ref .mut env :: .ref .shared item :: temps =>
    Nat.beq count 2 && isEntryMapperEnv env && isRangePairV2 item &&
      temps.all isSupportedV2LocalTy
  | _ => false

/-- A pair mapper takes an empty receiver and a shared element. Its
integer result carries no loan out of the caller's frame. -/
noncomputable def pairMapperLocalsV2 (count : Nat) : List MirTy → Bool
  | .int .isize false :: .ref _ (.struct_ ⟨_, 0, 0, []⟩ []) ::
      .ref .shared item :: temps =>
    Nat.beq count 2 && isBytePairV2 item && temps.all isSupportedV2LocalTy
  | _ => false

/-- Sequential borrows only. A vector of keys or pairs may pass from a
record into a temporary. Only a constructor can return such a buffer.
Other arguments cannot hide a further reference to the backing storage
behind a dynamic receiver. -/
noncomputable def byteViewLocalsV2 (count : Nat) : List MirTy → Bool
  | ret :: rest =>
    if rest.any isLeaseMapper then leaseLookupLocals count (ret :: rest)
    else if (ret :: rest).any isTxnLocal then transactionLocals count (ret :: rest)
    else if rest.any isServiceRefV2 then
      serviceLocalsV2 count (ret :: rest) || readerLocalsV2 count (ret :: rest)
    else isPlannerBody count (ret :: rest) || freshBufferLocalsV2 count (ret :: rest) ||
      takeBufferLocalsV2 count (ret :: rest) ||
      buildBufferLocalsV2 count (ret :: rest) ||
      pairMapperLocalsV2 count (ret :: rest) || entryMapperLocalsV2 count (ret :: rest) ||
      indexLocalsV2 count (ret :: rest) ||
      (isSupportedV2LocalTy ret &&
       rest.all (fun t => isSupportedV2LocalTy t || isByteViewRefV2 t || isRangeMetadataV2 t) &&
       (rest.any isByteViewRefV2 || !rest.any isRangeMetadataV2) &&
       ((MirTy.beq ret .bool && pageSpaceQuery (rest.take count)) ||
        forwardingInputsV2 ret (rest.take count) ||
         (match ret, rest.take count with
          -- Check the two loans of a shared range as for a shared entry.
          | _, [.ref .shared keys, root, .opaqueHandle h, .enum _] =>
            isEntryViewV2 keys && isSupportedV2DataTy root &&
              opaqueHandleAdmitted h && isOwnedDataTyV2 ret
          | _, [.ref .shared leaf, .int .isize false] =>
            isLeafCursor leaf && isOwnedDataTyV2 ret
          | .unit, [.ref .mut run, .opaqueHandle h, .int .isize false,
              .ref .shared (.slice (.int .isize false))] =>
            isLeafRun run && opaqueHandleAdmitted h
          | .unit, [.ref .mut pt, .ref .shared (.slice (.int .isize false))] =>
            isByteViewRefV2 (.ref .mut pt)
          | .unit, [.ref .mut pt, plan] =>
            isByteViewRefV2 (.ref .mut pt) && isRemovalPlanV2 plan
          | .unit, [.ref .mut (.struct_ l fields)] =>
            isOwnedDataTyV2 (.struct_ l fields) && tyHasHeapHandleV2 (.struct_ l fields)
          | _, _ => false) ||
         (rest.take count).all (fun t =>
           match t with
           | .ref _ (.vec _) => false
           | .ref _ (.slice (.int .i8 false)) => true
           | _ => isByteViewRefV2 t || isSupportedV2DataTy t || isCursorPosition t)))
  | [] => false

mutual
  /-- Look for a raw pointer to a slice of handles, such as `*const [Vec<u8>]`.
  This includes stored byte pairs even though `isSupportedV2LocalTy` rejects
  a raw slice pointer to those pairs. Where admitted, the pointer may serve
  only as a temporary to read the slice length (`isFakePtrMetadataLocalV2`).
  - `bodyMixesRefsAndRawPtrsV2` counts it as a reference. So in a body with it,
    every raw pointer is such a temporary. An external function has none.
  - Under Tree Borrows, `bodyMixesHeapHandleAndRawPtrTb` refuses every other
    local with it (`bodyUsesHandleSlicePtrTb`).
  - Concurrent programs refuse it (`bodyOnlySequentialV2`). A
    `ConcurrentLibClaim` has no such check of a body (#235). On a concurrent
    machine, the pointer is in no operand of an assignment
    (`rvalueReadsRefusedLocal`), and no cast takes it
    (`nonAtomicCoreOpAccesses`). A raw borrow or a fake borrow may still use
    it. -/
  noncomputable def tyHasHandleSlicePtrV2 : MirTy → Bool
    | .rawPtr _ (.slice elem) => tyHasHeapHandleV2 elem
    | .tuple fs => tyListHasHandleSlicePtrV2 fs
    | .option inner | .unsafeCell inner => tyHasHandleSlicePtrV2 inner
    | _ => false

  noncomputable def tyListHasHandleSlicePtrV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasHandleSlicePtrV2 t || tyListHasHandleSlicePtrV2 ts
end

mutual
  /-- Replace every `.recSelf id` in a type by the closed type `r`. Nested
  `.recAdt` binders are left unchanged: well-formed types
  (`recTyWfV2`) give each binder only its own
  `.recSelf`. -/
  noncomputable def substRecSelfV2 (id : Nat) (r : MirTy) :
      MirTy → MirTy
    | .recSelf j => if Nat.beq j id then r else .recSelf j
    | .tuple fs => .tuple (substRecSelfListV2 id r fs)
    | .ref m p => .ref m (substRecSelfV2 id r p)
    | .rawPtr m p => .rawPtr m (substRecSelfV2 id r p)
    | .slice e => .slice (substRecSelfV2 id r e)
    | .array e n => .array (substRecSelfV2 id r e) n
    | .vec e => .vec (substRecSelfV2 id r e)
    | .box p => .box (substRecSelfV2 id r p)
    | .rangeTo e => .rangeTo (substRecSelfV2 id r e)
    | .rangeFrom e => .rangeFrom (substRecSelfV2 id r e)
    | .range e => .range (substRecSelfV2 id r e)
    | .option e => .option (substRecSelfV2 id r e)
    | .struct_ l fs => .struct_ l (substRecSelfListV2 id r fs)
    | .union_ l fs => .union_ l (substRecSelfListV2 id r fs)
    | .adtEnum l vs => .adtEnum l (substRecSelfListV2 id r vs)
    | .unsafeCell e => .unsafeCell (substRecSelfV2 id r e)
    | .atomic e => .atomic (substRecSelfV2 id r e)
    | t => t

  /-- Elementwise `substRecSelfV2`. -/
  noncomputable def substRecSelfListV2 (id : Nat) (r : MirTy) :
      List MirTy → List MirTy
    | [] => []
    | t :: ts => substRecSelfV2 id r t :: substRecSelfListV2 id r ts
end

/-- One unfolding of `.recAdt id defn`: `defn` with each `.recSelf id`
replaced by the closed `.recAdt id defn`, so the field types of the result
are closed and equal (`MirTy.beq`) to the types `rustc` gives the fields. -/
noncomputable def unfoldRecV2 (id : Nat) (defn : MirTy) : MirTy :=
  substRecSelfV2 id (.recAdt id defn) defn

/-- Return `true` when the self-recursive binder `.recAdt id defn` has
`defn = .struct_ l _` or `defn = .adtEnum l _` (a recursive payload enum such
as `enum Type { .., NullOr { inner: Box<Type>, .. } }`) with `l.id = id`, so
the binder's nominal key is the layout identity that capture took from
`rustc`. -/
noncomputable def recAdtHeadOkV2 (id : Nat) : MirTy → Bool
  | .struct_ l _ => Nat.beq l.id id
  | .adtEnum l _ => Nat.beq l.id id
  | _ => false

/-- The variant payloads of a payload enum, unfolding a recursive one
(`unfoldRecV2`) so that its back edges are the closed binder. -/
noncomputable def adtVariantsV2 : MirTy → Option (List MirTy)
  | .adtEnum _ vs => some vs
  | .recAdt id defn =>
    match unfoldRecV2 id defn with
    | .adtEnum _ vs => some vs
    | _ => none
  | _ => none

/-- The payload struct of variant `vi` of a payload enum, recursive or not. -/
noncomputable def adtVariantPayloadV2 (ty : MirTy) (vi : Nat) : Option MirTy :=
  match adtVariantsV2 ty with
  | some vs => getElem? vs vi
  | none => none

/-- Return `true` when `scope` is `some id`. -/
noncomputable def recScopeIs (scope : Option Nat) (id : Nat) : Bool :=
  match scope with
  | some s => Nat.beq s id
  | none => false

mutual
  /-- Well-formedness of self-recursive types, where `scope` is the id of the
  innermost enclosing `.recAdt` binder (`none` at top level):
  - every `.recSelf j` is the direct pointee of a `Box` or `Vec`
    (`Box<Self>`, `Vec<Self>`, possibly inside `Option`) and names the
    innermost binder, `scope = some j`, so every type is closed, a binder's
    definition mentions no outer binder (no mutual recursion), and no
    `.recSelf` sits inline, where its layout would be infinite (`E0072`);
  - a `.recAdt j defn` does not rebind the enclosing id, and its `defn` is
    the struct or payload enum with layout id `j` (`recAdtHeadOkV2`).
  A nested binder with a different id, such as a recursive struct used as a
  field of another recursive struct, is checked in its own scope. -/
  noncomputable def recTyWfV2 (scope : Option Nat) : MirTy → Bool
    | .recSelf _ => false
    | .box (.recSelf j) | .vec (.recSelf j) => recScopeIs scope j
    | .recAdt j defn =>
      !recScopeIs scope j && recAdtHeadOkV2 j defn && recTyWfV2 (some j) defn
    | .tuple fs => recTyWfListV2 scope fs
    | .struct_ _ fs | .union_ _ fs => recTyWfListV2 scope fs
    | .adtEnum _ vs => recTyWfListV2 scope vs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .unsafeCell p | .atomic p => recTyWfV2 scope p
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .str
    | .ordering
    | .enum _
    | .dynTrait _
    | .dynMetadata _
    | .unsupported
    | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .fnDef _
    | .fnPtr _ => true

  noncomputable def recTyWfListV2 (scope : Option Nat) : List MirTy → Bool
    | [] => true
    | t :: ts => recTyWfV2 scope t && recTyWfListV2 scope ts
end

/-- A binary trie of values keyed by natural numbers, least significant bit
first: `node v zero one` holds the value `v` of key `0` and the subtries of
the even keys `2k` (as `k`) and the odd keys `2k + 1` (as `k`). -/
inductive NatTrieV2 (α : Type) where
  | leaf : NatTrieV2 α
  | node : Option α → NatTrieV2 α → NatTrieV2 α → NatTrieV2 α

/-- The value at the root of `t`. -/
noncomputable def NatTrieV2.root {α : Type} : NatTrieV2 α → Option α
  | .leaf => none
  | .node v _ _ => v

/-- The subtrie of the even keys of `t`. -/
noncomputable def NatTrieV2.zero {α : Type} : NatTrieV2 α → NatTrieV2 α
  | .leaf => .leaf
  | .node _ z _ => z

/-- The subtrie of the odd keys of `t`. -/
noncomputable def NatTrieV2.one {α : Type} : NatTrieV2 α → NatTrieV2 α
  | .leaf => .leaf
  | .node _ _ o => o

/-- The value of key `k` in `t`, looking at most `fuel` bits deep: a key of
more than `fuel` bits is never found. -/
noncomputable def NatTrieV2.find? {α : Type} :
    Nat → NatTrieV2 α → Nat → Option α
  | 0, t, k => if Nat.beq k 0 then t.root else none
  | fuel + 1, t, k =>
    if Nat.beq k 0 then t.root
    else if Nat.beq (Nat.mod k 2) 0 then
      NatTrieV2.find? fuel t.zero (Nat.div k 2)
    else NatTrieV2.find? fuel t.one (Nat.div k 2)

/-- `t` with key `k` bound to `a`, or `none` when `k` has more than `fuel`
bits. -/
noncomputable def NatTrieV2.insert? {α : Type} :
    Nat → NatTrieV2 α → Nat → α → Option (NatTrieV2 α)
  | 0, t, k, a =>
    if Nat.beq k 0 then some (.node (some a) t.zero t.one) else none
  | fuel + 1, t, k, a =>
    if Nat.beq k 0 then some (.node (some a) t.zero t.one)
    else if Nat.beq (Nat.mod k 2) 0 then
      match NatTrieV2.insert? fuel t.zero (Nat.div k 2) a with
      | some z => some (.node t.root z t.one)
      | none => none
    else
      match NatTrieV2.insert? fuel t.one (Nat.div k 2) a with
      | some o => some (.node t.root t.zero o)
      | none => none

/-- Key width of the recursive-binder tries: layout ids are below `2^64`, and
a larger one fails closed. -/
noncomputable def recKeyFuelV2 : Nat := 64

mutual
  /-- Walk `ty` for `recTysAdmittedV2`, where `scope` is the id of the
  innermost enclosing `.recAdt` binder (`none` at top level). Return `none`
  when `ty` is not well formed (`recTyWfV2 scope ty`), when a binder id is
  bound to two different definitions (`MirTy.beq`), or when a binder id is
  also a plain layout id; otherwise extend `defs` (the definition of each
  binder id seen so far) and `plain` (the layout ids of the `.struct_` and
  `.adtEnum` types seen so far that do not head a binder's definition).

  A binder's head (`recAdtHeadOkV2`) and definition are checked only when
  its id is first bound, in the binder's own scope `some j`, which does not
  depend on where the binder occurs. A later binder with an equal definition
  is not walked again: it is well formed for the same reason, and its
  binders and plain ids are already in the state. A plain id already in
  `plain` is not inserted again, which keeps kernel evaluation of the walk
  from rebuilding the trie at every occurrence of a struct. A binder that
  rebinds the enclosing id `j` (rejected by `recTyWfV2`) is a proper part of
  the definition first bound to `j`, which is being walked, so its
  definition differs from that one and the binder is rejected as
  incoherent. -/
  noncomputable def recAdmitWalkV2 (scope : Option Nat) :
      MirTy → NatTrieV2 MirTy × NatTrieV2 Unit →
        Option (NatTrieV2 MirTy × NatTrieV2 Unit)
    | .recSelf _, _ => none
    | .box (.recSelf j), st | .vec (.recSelf j), st =>
      if recScopeIs scope j then some st else none
    | .recAdt j defn, (defs, plain) =>
      match plain.find? recKeyFuelV2 j with
      | some _ => none
      | none =>
        match defs.find? recKeyFuelV2 j with
        | some d0 => if MirTy.beq d0 defn then some (defs, plain) else none
        | none =>
          match defs.insert? recKeyFuelV2 j defn with
          | none => none
          | some defs' =>
            if recAdtHeadOkV2 j defn then
              match defn with
              | .struct_ _ fs | .adtEnum _ fs =>
                recAdmitWalkListV2 (some j) fs (defs', plain)
              | _ => none
            else none
    | .opaqueHandle l, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.insert? recKeyFuelV2 l.id () with
        | none => none
        | some plain' => some (defs, plain')
    | .struct_ l fs, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.find? recKeyFuelV2 l.id with
        | some _ => recAdmitWalkListV2 scope fs (defs, plain)
        | none =>
          match plain.insert? recKeyFuelV2 l.id () with
          | none => none
          | some plain' => recAdmitWalkListV2 scope fs (defs, plain')
    | .union_ l ufs, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.find? recKeyFuelV2 l.id with
        | some _ => recAdmitWalkListV2 scope ufs (defs, plain)
        | none =>
          match plain.insert? recKeyFuelV2 l.id () with
          | none => none
          | some plain' => recAdmitWalkListV2 scope ufs (defs, plain')
    | .adtEnum l vs, (defs, plain) =>
      match defs.find? recKeyFuelV2 l.id with
      | some _ => none
      | none =>
        match plain.find? recKeyFuelV2 l.id with
        | some _ => recAdmitWalkListV2 scope vs (defs, plain)
        | none =>
          match plain.insert? recKeyFuelV2 l.id () with
          | none => none
          | some plain' => recAdmitWalkListV2 scope vs (defs, plain')
    | .tuple fs, st => recAdmitWalkListV2 scope fs st
    | .ref _ p, st | .rawPtr _ p, st | .slice p, st | .array p _, st
    | .vec p, st | .box p, st | .rangeTo p, st | .rangeFrom p, st
    | .range p, st | .option p, st
    | .unsafeCell p, st | .atomic p, st => recAdmitWalkV2 scope p st
    | .bool, st
    | .int _ _, st
    | .nonZero _ _, st
    | .float _, st
    | .simd _ _ _, st
    | .unit, st
    | .never, st
    | .char, st
    | .str, st
    | .ordering, st
    | .enum _, st
    | .fmtFormatter, st | .opaqueBoxedError, st | .opaquePanicLocation, st
    | .fnDef _, st
    | .fnPtr _, st
    | .dynTrait _, st | .dynMetadata _, st | .unsupported, st => some st

  noncomputable def recAdmitWalkListV2 (scope : Option Nat) :
      List MirTy → NatTrieV2 MirTy × NatTrieV2 Unit →
        Option (NatTrieV2 MirTy × NatTrieV2 Unit)
    | [], st => some st
    | t :: ts, st =>
      match recAdmitWalkV2 scope t st with
      | none => none
      | some st' => recAdmitWalkListV2 scope ts st'
end

/-- Return `true` when every type in `tys` is well formed (`recTyWfV2 none`)
and the recursive binders in `tys` are coherent: all binders with the same
id have syntactically equal definitions (`MirTy.beq`), and no plain
`.struct_` or `.adtEnum` reuses a binder's layout id. Then a binder's id
determines its type, so syntactic type equality never disagrees with the
nominal identity that `rustc` gave the struct or enum.

`recAdmitWalkV2` compares each binder with the first one of its id and
walks each distinct definition once, so the check is linear in the size of
`tys` with repeated definitions counted once. -/
noncomputable def recTysAdmittedV2 (tys : List MirTy) : Bool :=
  match recAdmitWalkListV2 none tys (.leaf, .leaf) with
  | some _ => true
  | none => false

/-- The local types of all bodies in `bodies`, in order. -/
noncomputable def bodiesLocalTysV2 : List Body → List MirTy
  | [] => []
  | b :: bs => b.locals ++ bodiesLocalTysV2 bs

/-- Concrete types recorded in vtable descriptors, in order. -/
noncomputable def vtableConcreteTysV2 : List VTableDesc → List MirTy
  | [] => []
  | vt :: vts => vt.concreteTy :: vtableConcreteTysV2 vts

/-- Static admission of the self-recursive types of program `p`: the local
types of all bodies and concrete types of all vtable descriptors are well
formed and their binders are coherent (`recTysAdmittedV2`). -/
noncomputable def programRecTysAdmittedV2 (p : Program) : Bool :=
  if p.vtables.isEmpty then
    recTysAdmittedV2 (bodiesLocalTysV2 p.bodies)
  else
    recTysAdmittedV2 (bodiesLocalTysV2 p.bodies ++ vtableConcreteTysV2 p.vtables)

/-- Validate uniform element types across a list of values (used for `[T; N]`
array element checking without requiring `mutual` recursion). -/
noncomputable def checkValUniformV2 (check : Val → Bool) : List Val → Bool
  | [] => true
  | v :: vs => check v && checkValUniformV2 check vs

/-- Return `true` when every `AllocByte` in a union value carries no
provenance. -/
noncomputable def unionBytesNoProv : List AllocByte → Bool
  | [] => true
  | .uninit :: bs => unionBytesNoProv bs
  | .init _ none :: bs => unionBytesNoProv bs
  | .init _ (some _) :: _ => false

/-- An initialized logical token for a stubbed struct. Its bytes carry no
pointers into the modeled heap. They name the handle in the contract,
without describing the actual field values, padding or hidden allocations.
In particular, a missing token after a move cannot be read back. -/
noncomputable def opaqueTokenV2 : List AllocByte → Bool
  | [] => true
  | .init _ none :: bs => opaqueTokenV2 bs
  | _ => false

/-- A non-null symbolic identity, separate from all allocations in
MemoryState. Only the authenticated handle type gives it meaning.
Like symbolic function pointers, these names use reserved provenance
zero. They have no byte representation, dereference or casts. An opaque
box also retains a vtable identity. It cannot be dispatched through. -/
noncomputable def opaqueErrorId (p : PtrVal) : Bool :=
  match p.allocId with
  | some 0 => IntWidth.beq p.width .isize && Nat.blt 0 p.offsetBytes.toNat
  | _ => false

mutual
  /-- Validate runtime value `v` against Profile v2 static type `ty`, matching
  Profile v1 `checkVal` on scalar/enum/unit types and adding thin pointers,
  wide slice pointers, shared `&str`, fixed-size arrays,
  `Range`/`RangeTo`/`RangeFrom`, `Option`, general tuples, and structs (whose
  values are `.tuple` lists of field values in source definition order). -/
  noncomputable def checkValV2 : Val → MirTy → Bool
    | .bytes data, .opaqueHandle l =>
      opaqueHandleAdmitted l && Nat.beq data.length l.size && opaqueTokenV2 data
    | .ptr p, .opaquePanicLocation => opaqueErrorId p
    | .dynPtr p metaId, .opaqueBoxedError =>
      opaqueErrorId p && Nat.blt metaId (Nat.pow 2 tp.ptrBits)
    | .scalar sv, .int w s => checkVal (.scalar sv) (.int w s)
    | .scalar sv, .nonZero w s =>
      checkVal (.scalar sv) (.int w s) && !Nat.beq sv.bits.toNat 0
    -- A float value is its raw bit pattern, stored like the unsigned integer
    -- of the same width (`FloatWidth.bitsWidth`).
    | .scalar sv, .float w => checkVal (.scalar sv) (.int w.bitsWidth false)
    | .unit, .fnDef _ => true
    -- A function pointer is either an opaque non-null pointer-sized address
    -- (`Val.scalar`, provenance-free) or a provenance-bearing pointer
    -- (`Val.ptr` with reserved symbolic provenance `some 0` and non-zero
    -- 1-based body index `callee + 1`, or non-null data provenance `some aid`
    -- with `aid ≥ 1`).
    | .scalar sv, .fnPtr _ =>
      checkVal (.scalar sv) (.int .isize false) && !Nat.beq sv.bits.toNat 0
    | .ptr p, .fnPtr _ =>
      IntWidth.beq p.width .isize &&
      match p.allocId with
      | some 0 => !Nat.beq p.offsetBytes.toNat 0
      | some _ => true
      | none => false
    | .bool b, .bool => checkVal (.bool b) .bool
    | .char c, .char => checkVal (.char c) .char
    | .ordering ord, .ordering => checkVal (.ordering ord) .ordering
    | .unit, .unit => true
    | .enumVal ety v, .enum ety' => checkVal (.enumVal ety v) (.enum ety')
    | .ptr p, .rawPtr _ pt =>
      !MirTy.beq pt .fmtFormatter && !isUnsizedTy pt && IntWidth.beq p.width .isize
    | .ptr p, .ref reqMut pt =>
      !(MirTy.beq pt .fmtFormatter && Mutability.beq reqMut .shared) &&
        !isUnsizedTy pt && IntWidth.beq p.width .isize
    | .slicePtr p _, .rawPtr _ (.slice _) => IntWidth.beq p.width .isize
    | .slicePtr p _, .rawPtr _ .str => IntWidth.beq p.width .isize
    | .slicePtr p _, .ref _ (.slice _) => IntWidth.beq p.width .isize
    | .slicePtr p _, .ref _ .str => IntWidth.beq p.width .isize
    -- A `Vec`'s capacity is `alloc`'s `Cap`, `UsizeNoHighBit`, whose
    -- values are "usize is 0..=HALF_USIZE", that is, at most `isize::MAX`
    -- (`library/alloc/src/raw_vec/mod.rs:39`,
    -- `library/core/src/num/niche_types.rs:113,128`, `rust-lang/rust`
    -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
    | .vec p cap _, .vec _ =>
      IntWidth.beq p.width .isize && Nat.blt cap.toNat tp.isizeBound
    | .dynPtr p vtId, .rawPtr _ (.dynTrait _) =>
      IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 tp.ptrBits)
    | .dynPtr p vtId, .ref _ (.dynTrait _) =>
      IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 tp.ptrBits)
    | .dynMeta vtId, .dynMetadata _ => Nat.blt vtId (Nat.pow 2 tp.ptrBits)
    | .boxPtr p none, .box pt => !isUnsizedTy pt && IntWidth.beq p.width .isize
    | .boxPtr p (some _), .box (.slice _) => IntWidth.beq p.width .isize
    | .rangeTo _, .rangeTo (.int .isize false) => true
    | .rangeFrom _, .rangeFrom (.int .isize false) => true
    | .array vs, .array elem len =>
      Nat.beq vs.length len && checkValUniformV2 (fun v => checkValV2 v elem) vs
    | .array vs, .simd elem lanes alignLog2 =>
      simdAdmitted elem lanes alignLog2 && Nat.beq vs.length lanes &&
        checkValUniformV2 (checkSimdLaneVal elem) vs
    | .range _ _, .range (.int .isize false) => true
    | .optionVal none, .option _ => true
    | .optionVal (some v), .option inner => checkValV2 v inner
    | .tuple vs, .tuple ts => checkValV2List vs ts
    | .tuple vs, .struct_ _ fs => checkValV2List vs fs
    | .bytes data, .union_ l fs =>
      isSupportedV2DataTy (.union_ l fs) &&
        Nat.beq data.length l.size &&
        unionBytesNoProv data
    | v, .recAdt _ defn => checkValV2 v defn
    | .adtVal i p, .adtEnum _ vs => checkValV2Nth p i vs
    | v, .unsafeCell inner => checkValV2 v inner
    | v, .atomic inner => checkValV2 v inner
    | _, _ => false

  noncomputable def checkValV2List : List Val → List MirTy → Bool
    | [], [] => true
    | v :: vs, t :: ts => checkValV2 v t && checkValV2List vs ts
    | _, _ => false

  /-- `checkValV2 p` against element `i` of `ts`; `false` when `i` is out of
  range. -/
  noncomputable def checkValV2Nth (p : Val) : Nat → List MirTy → Bool
    | _, [] => false
    | 0, t :: _ => checkValV2 p t
    | i + 1, _ :: ts => checkValV2Nth p i ts
end

mutual
  /-- Whether every address, length, capacity, and range bound in `v` is below
  `2^bits`. `Val` stores each as a `UInt64` on every target. -/
  noncomputable def valWordsBelowV2 (bits : Nat) : Val → Bool
    | .ptr p | .dynPtr p _ => Nat.blt p.offsetBytes.toNat (Nat.pow 2 bits)
    | .slicePtr p len =>
      Nat.blt p.offsetBytes.toNat (Nat.pow 2 bits) &&
        Nat.blt len.toNat (Nat.pow 2 bits)
    | .vec p cap len =>
      Nat.blt p.offsetBytes.toNat (Nat.pow 2 bits) &&
        Nat.blt cap.toNat (Nat.pow 2 bits) &&
        Nat.blt len.toNat (Nat.pow 2 bits)
    | .boxPtr p len =>
      Nat.blt p.offsetBytes.toNat (Nat.pow 2 bits) &&
        match len with
        | none => true
        | some n => Nat.blt n.toNat (Nat.pow 2 bits)
    | .rangeTo e => Nat.blt e.toNat (Nat.pow 2 bits)
    | .rangeFrom s => Nat.blt s.toNat (Nat.pow 2 bits)
    | .range s e =>
      Nat.blt s.toNat (Nat.pow 2 bits) && Nat.blt e.toNat (Nat.pow 2 bits)
    | .optionVal (some v) => valWordsBelowV2 bits v
    | .adtVal _ payload => valWordsBelowV2 bits payload
    | .tuple vs | .array vs => valListWordsBelowV2 bits vs
    | .scalar _ | .dynMeta _ | .optionVal none | .bool _ | .char _
    | .ordering _ | .unit | .enumVal _ _ | .bytes _ => true

  noncomputable def valListWordsBelowV2 (bits : Nat) : List Val → Bool
    | [] => true
    | v :: vs => valWordsBelowV2 bits v && valListWordsBelowV2 bits vs
end

/-- `rest`, and on a target with narrow pointers also that these can hold every
address, length, capacity, and range bound in `args`. A 32-bit target has no
slice at address `2^40`, although `Val` can express one. On a 64-bit target
every `UInt64` fits, and this is `rest` itself. Inside a run no check is
needed: pointer arithmetic stays in an allocation or wraps (`wrapAddrV2`), and
constants, casts, and loads give values of the target's width. -/
@[reducible] noncomputable def argsFitTargetV2 (args : List Val)
    (rest : Prop) : Prop :=
  match tp with
  | { ptrWidth := .p16, .. } => valListWordsBelowV2 16 args = true ∧ rest
  | { ptrWidth := .p32, .. } => valListWordsBelowV2 32 args = true ∧ rest
  | { ptrWidth := .p64, .. } => rest

/-- Check that Profile v2 argument list `vs` matches parameter type list `tys`
in length and well-formed runtime value representation. -/
noncomputable def checkArgsMatchV2 : List Val → List MirTy → Bool
  | [], [] => true
  | v :: vs, ty :: tys => checkValV2 v ty && checkArgsMatchV2 vs tys
  | _, _ => false

mutual
  /-- Whether `ty` contains any `MirTy.dynTrait` or `MirTy.dynMetadata`. -/
  noncomputable def tyHasDynV2 : MirTy → Bool
    | .dynTrait _ | .dynMetadata _ => true
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs => tyListHasDynV2 fs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .unsafeCell p | .atomic p => tyHasDynV2 p
    | .recAdt _ defn => tyHasDynV2 defn
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _ | .unit
    | .never
    | .char
    | .str | .ordering
    | .enum _
    | .recSelf _
    | .unsupported
    | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .fnDef _
    | .fnPtr _ => false

  /-- Elementwise `tyHasDynV2`. -/
  noncomputable def tyListHasDynV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasDynV2 t || tyListHasDynV2 ts
end

/-- Whether `ty` is an admissible concrete receiver type behind a `VTableDesc`
(sized, inhabited, nested-`dyn`-free, and well-formed as a Profile v2 pointee
or owned data type). Requiring `isInhabitedV2Ty ty` prevents uninhabited
vtable entries (e.g., `core::convert::Infallible`, `[Infallible; 1]`, or
`Box<Infallible>`) from satisfying `hasVTableForTraitId` while making
`ValidEntryArgsV2` vacuously `False`. -/
noncomputable def isDynV2ConcreteTyCore (ty : MirTy) : Bool :=
  (isSupportedV2PointeeTy ty || isOwnedDataTyV2 ty) &&
    !tyHasDynV2 ty && !isUnsizedTy ty && isInhabitedV2Ty ty && recTyWfV2 none ty

end Trusted.MirSemantics

end
