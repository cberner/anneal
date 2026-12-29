-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2Memory.Refs
public import Anneal.MirWp.LeBytesBridge

public section

namespace Anneal.MirWp.Unaligned

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open LeBytesBridge

/-!
# Unaligned integers and integer vectors

`BitsTy` covers the values that the checked integer-array access can
transfer, namely one integer or a packed vector of integer lanes. Every
such load and store has the same memory behavior. In a checked load, only
the initialized byte values determine the result. Without that typed
source, `ptrReadUnaligned` still requires provenance-free bytes. A store
overwrites the span.

The vector helpers of `xxh3` transfer 64-bit lanes, signed on x86-64 and
unsigned on AArch64, so their exact values are stated on `List (BitVec 64)`.
The byte model stores the bit pattern of each lane in little-endian order. The
NEON helpers also load a vector of 16 unsigned bytes.
-/

/-- A transferable value type and its size in bytes. -/
inductive BitsTy : MirTy → Nat → Prop where
  | int (w : IntWidth) (s : Bool) : BitsTy (.int w s) (intLayout w).size
  | simd {w : IntWidth} {s : Bool} {n a : Nat}
      (h : simdAdmitted (.int w s) n a = true) :
      BitsTy (.simd (.int w s) n a) (n * w.byteSize)

/-- Initialized bytes with no provenance, as produced by integer stores. -/
@[expose] def plain (bs : List UInt8) : List AllocByte :=
  bs.map (fun b => AllocByte.init b none)

/-- The bit pattern of a 64-bit lane, without sign extension. -/
@[expose] noncomputable def laneOf (s : Bool) (x : BitVec 64) : Val :=
  .scalar ⟨.i64, s, bvZeroExtend 128 x⟩

/-- A packed vector of 64-bit lanes, in increasing lane order. -/
@[expose] noncomputable def vectorOf (s : Bool) (xs : List (BitVec 64)) : Val :=
  .array (xs.map (laneOf s))

/-- `laneOf` for an i64 lane. -/
@[expose] noncomputable def lane (x : BitVec 64) : Val :=
  .scalar ⟨.i64, true, bvZeroExtend 128 x⟩

/-- `vectorOf` for i64 lanes. -/
@[expose] noncomputable def vector (xs : List (BitVec 64)) : Val :=
  .array (xs.map lane)

/-- The integer stored in little-endian order in `bs`. -/
@[expose] noncomputable def integer (w : IntWidth) (s : Bool)
    (bs : List UInt8) : Val :=
  .scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt .little bs)⟩

/-- The `n` integers stored one after another in `bs`. -/
@[expose] noncomputable def integers (w : IntWidth) (s : Bool) :
    Nat → List UInt8 → List Val
  | 0, _ => []
  | n + 1, bs => integer w s (bs.take w.byteSize) ::
      integers w s n (bs.drop w.byteSize)

/-- Split a full span into little-endian lanes, starting at the low address. -/
@[expose] noncomputable def unpack : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | n + 1, bs => BitVec.ofNat 64 (decodeUInt .little (bs.take 8)) ::
      unpack n (bs.drop 8)

/-- Serialize each lane in increasing address order. -/
@[expose] noncomputable def pack : List (BitVec 64) → List UInt8
  | [] => []
  | x :: xs => encodeUInt .little 8 x.toNat ++ pack xs

private theorem plain_length (bs : List UInt8) :
    (plain bs).length = bs.length := list_length_map _ bs

private theorem init_split :
    ∀ (n : Nat) {bytes : List AllocByte} {bs : List UInt8},
      initBytes? bytes = some bs →
      initBytes? (bytes.take n) = some (bs.take n) ∧
      initBytes? (bytes.drop n) = some (bs.drop n)
  | 0, _, _, h => ⟨rfl, h⟩
  | _ + 1, [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | _ + 1, .uninit :: _, _, h => by cases h
  | n + 1, .init b p :: rest, _, h => by
    unfold initBytes? at h
    cases hr : initBytes? rest with
    | none => rw [hr] at h; cases h
    | some _ =>
      rw [hr] at h
      injection h with he
      subst he
      let ⟨ht, hd⟩ := init_split n hr
      refine ⟨?_, hd⟩
      dsimp only [List.take, initBytes?]
      rw [ht]

private theorem plain_append :
    ∀ (xs ys : List UInt8), plain (xs ++ ys) = plain xs ++ plain ys
  | [], _ => rfl
  | x :: xs, ys => congrArg (List.cons (AllocByte.init x none)) (plain_append xs ys)

private theorem plain_no_prov :
    ∀ (bs : List UInt8), anyByteHasProv (plain bs) = false
  | [] => rfl
  | _ :: bs => plain_no_prov bs

private theorem drop_length :
    ∀ (n : Nat) (bs : List UInt8), (bs.drop n).length = bs.length - n
  | 0, _ => rfl
  | n + 1, [] => by
    change 0 = 0 - (n + 1)
    rw [Nat.zero_sub]
  | n + 1, _ :: bs => by
    change (bs.drop n).length = (bs.length + 1) - (n + 1)
    rw [Nat.succ_sub_succ, drop_length]

private theorem split_length {size n : Nat} {bs : List UInt8}
    (h : bs.length = (n + 1) * size) :
    (bs.take size).length = size ∧ (bs.drop size).length = n * size := by
  rw [Nat.succ_mul] at h
  have hs : 0 + size ≤ bs.length := by
    rw [h, Nat.zero_add]
    exact Nat.le_add_left _ _
  exact ⟨list_drop_take_len 0 size bs hs,
    by rw [drop_length, h, Nat.add_sub_cancel]⟩

theorem unpack_length :
    ∀ (n : Nat) (bs : List UInt8), (unpack n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => congrArg Nat.succ (unpack_length n (bs.drop 8))

private theorem integer_valid {w : IntWidth} {bs : List UInt8} (s : Bool)
    (h : bs.length = w.byteSize) :
    let x := BitVec.ofNat 128 (decodeUInt .little bs)
    x.toNat < intWidthModulus w ∧
      checkValV2 (integer w s bs) (.int w s) = true := by
  have hLt := decodeUInt_lt .little bs
  rw [h, two_pow_eight_mul_byteSize] at hLt
  have hx : (BitVec.ofNat 128 (decodeUInt .little bs)).toNat <
      intWidthModulus w := by
    rw [show (BitVec.ofNat 128 (decodeUInt .little bs)).toNat = _ from
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hLt (intWidthModulus_le_128 w))]
    exact hLt
  exact ⟨hx, checkVal_scalar_of_toNat_lt hx⟩

private theorem decoded_int_lane {w : IntWidth} {bytes : List AllocByte}
    {bs : List UInt8} (s : Bool) (hi : initBytes? bytes = some bs)
    (h : bs.length = w.byteSize) :
    decodeSimdLaneV2 .little (.int w s) bytes =
      .ok (some (integer w s bs)) := by
  unfold decodeSimdLaneV2
  rw [← initBytes?_length hi, h,
    show (SimdElemTy.int w s).byteSize = w.byteSize from rfl,
    ite_bool_false (by rw [nat_beq_refl]; rfl), hi]
  change (match evalConstLit (.int w s)
      (.scalar (BitVec.ofNat 128 (decodeUInt .little bs))) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  dsimp only [evalConstLit]
  rw [truncateBits_of_toNat_lt (integer_valid s h).1,
    ite_bool_false (bv128_bne_self_eq_false _)]
  rfl

private theorem decode_lanes {w : IntWidth} (s : Bool) :
    ∀ (n : Nat) {bytes : List AllocByte} {bs : List UInt8},
      initBytes? bytes = some bs → bs.length = n * w.byteSize →
      decodeFixedChunks w.byteSize (decodeSimdLaneV2 .little (.int w s))
          n bytes = .ok (some (integers w s n bs)) ∧
        (integers w s n bs).length = n ∧
        checkValUniformV2 (checkSimdLaneVal (.int w s))
          (integers w s n bs) = true
  | 0, [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | 0, _ :: _, _, hi, h => by
    rw [initBytes?_length hi, Nat.zero_mul] at h
    cases h
  | n + 1, _, bs, hi, h => by
    let ⟨ht, hd⟩ := split_length h
    let ⟨hit, hid⟩ := init_split w.byteSize hi
    let ⟨hvs, hn, hv⟩ := decode_lanes s n hid hd
    refine ⟨?_, congrArg Nat.succ hn, ?_⟩
    · unfold decodeFixedChunks
      rw [decoded_int_lane s hit ht, hvs]
      rfl
    · unfold integers checkValUniformV2
      rw [show checkSimdLaneVal (.int w s) (integer w s _) = true from
        (integer_valid s ht).2, hv]
      rfl

/-- 64-bit integers are the lanes that `unpack` splits off. -/
theorem integers_words (s : Bool) :
    ∀ (n : Nat) {bs : List UInt8}, bs.length = n * 8 →
      integers .i64 s n bs = (unpack n bs).map (laneOf s)
  | 0, _, _ => rfl
  | n + 1, bs, h => by
    let ⟨ht, hd⟩ := split_length h
    have hLt := decodeUInt_lt .little (bs.take 8)
    rw [ht] at hLt
    change integer .i64 s (bs.take 8) :: integers .i64 s n (bs.drop 8) =
      laneOf s (BitVec.ofNat 64 (decodeUInt .little (bs.take 8))) ::
        (unpack n (bs.drop 8)).map (laneOf s)
    rw [integers_words s n hd]
    unfold integer laneOf
    rw [← truncateBits_i64_ofNat, truncateBits_i64_ofNat_lt hLt]

/-- 8-bit integers are the bytes themselves. -/
theorem integers_bytes (s : Bool) :
    ∀ bs : List UInt8, integers .i8 s bs.length bs =
      bs.map (fun b => Val.scalar ⟨.i8, s, BitVec.ofNat 128 b.toNat⟩)
  | [] => rfl
  | b :: bs => by
    change integer .i8 s [b] :: integers .i8 s bs.length bs = _
    rw [integers_bytes s bs]
    unfold integer
    rw [decodeUInt_singleton]
    rfl

private theorem encode_int_lanes {w : IntWidth} {s : Bool} :
    ∀ vs : List Val,
      checkValUniformV2 (checkSimdLaneVal (.int w s)) vs = true →
      ∃ bytes, encodeValListWith (encodeSimdLaneV2 .little (.int w s)) vs =
        .ok bytes ∧ bytes.length = vs.length * w.byteSize
  | [], _ => ⟨[], rfl, (Nat.zero_mul _).symm⟩
  | v :: vs, h => by
    unfold checkValUniformV2 at h
    have hv := bool_and_left h
    let ⟨bytes, he, hl⟩ := encode_int_lanes vs (bool_and_right h)
    cases v with
    | scalar sv =>
      refine ⟨plain (encodeUInt .little w.byteSize sv.bits.toNat) ++ bytes,
        ?_, ?_⟩
      · unfold encodeValListWith
        rw [he]
        dsimp only [encodeSimdLaneV2]
        rw [ite_bool_true hv]
        rfl
      · rw [List.length_append, plain_length, encodeUInt_length, hl,
          Nat.add_comm]
        exact (Nat.succ_mul _ _).symm
    | _ => cases hv

/-- Initialized bytes decode to the little-endian integers they hold. -/
theorem decode_simd {w : IntWidth} {s : Bool} {n a : Nat}
    (h : simdAdmitted (.int w s) n a = true)
    {bytes : List AllocByte} {bs : List UInt8}
    (hi : initBytes? bytes = some bs) (hLen : bs.length = n * w.byteSize) :
    decodeValV2 .little (.simd (.int w s) n a) bytes =
        .ok (some (.array (integers w s n bs))) ∧
      checkValV2 (.array (integers w s n bs)) (.simd (.int w s) n a) =
        true := by
  let ⟨hvs, hn, hv⟩ := decode_lanes s n hi hLen
  refine ⟨?_, ?_⟩
  · dsimp only [decodeValV2]
    rw [← initBytes?_length hi, hLen, h, ite_bool_false (by
      change (!true || !Nat.beq (n * w.byteSize) (n * w.byteSize)) = false
      rw [nat_beq_refl]
      rfl), show (SimdElemTy.int w s).byteSize = w.byteSize from rfl, hvs]
  · dsimp only [checkValV2]
    rw [h, hn, nat_beq_refl, hv]
    rfl

/-- Decoding observes only the initialized bits, independently of how
the provenance marks are distributed across lanes. -/
theorem decode_initialized {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {bytes : List AllocByte} {bs : List UInt8}
    (hi : initBytes? bytes = some bs) (hLen : bs.length = n * 8) :
    decodeValV2 .little (.simd (.int .i64 true) n a) bytes =
      .ok (some (vector (unpack n bs))) := by
  have hd := (decode_simd h hi hLen).1
  rw [integers_words true n hLen] at hd
  exact hd

theorem decode_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {bs : List UInt8} (hLen : bs.length = n * 8) :
    decodeValV2 .little (.simd (.int .i64 true) n a) (plain bs) =
      .ok (some (vector (unpack n bs))) :=
  decode_initialized h (initBytes?_map_init bs) hLen

private theorem valid_lane (s : Bool) (x : BitVec 64) :
    checkSimdLaneVal (.int .i64 s) (laneOf s x) = true := by
  apply checkVal_scalar_of_toNat_lt
  rw [bvZeroExtend_128_toNat]
  exact x.isLt

private theorem valid_lanes (s : Bool) :
    ∀ xs : List (BitVec 64), checkValUniformV2
      (checkSimdLaneVal (.int .i64 s)) (xs.map (laneOf s)) = true
  | [] => rfl
  | x :: xs => by
    unfold List.map checkValUniformV2
    rw [valid_lane, valid_lanes]
    rfl

theorem valid_vectorOf {s : Bool} {n a : Nat}
    (h : simdAdmitted (.int .i64 s) n a = true)
    {xs : List (BitVec 64)} (hLen : xs.length = n) :
    checkValV2 (vectorOf s xs) (.simd (.int .i64 s) n a) = true := by
  dsimp only [vectorOf, checkValV2]
  rw [h, list_length_map, hLen, nat_beq_refl, valid_lanes]
  rfl

theorem valid_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {xs : List (BitVec 64)} (hLen : xs.length = n) :
    checkValV2 (vector xs) (.simd (.int .i64 true) n a) = true :=
  valid_vectorOf h hLen

private theorem encode_lane (s : Bool) (x : BitVec 64) :
    encodeSimdLaneV2 .little (.int .i64 s) (laneOf s x) =
      .ok (plain (encodeUInt .little 8 x.toNat)) := by
  have hv := valid_lane s x
  unfold laneOf at hv
  dsimp only [laneOf, encodeSimdLaneV2]
  rw [ite_bool_true hv, bvZeroExtend_128_toNat]
  rfl

private theorem encode_lanes (s : Bool) :
    ∀ xs : List (BitVec 64),
      encodeValListWith (encodeSimdLaneV2 .little (.int .i64 s))
        (xs.map (laneOf s)) = .ok (plain (pack xs))
  | [] => rfl
  | x :: xs => by
    unfold List.map encodeValListWith pack
    rw [encode_lane, encode_lanes, plain_append]

theorem encode_vectorOf {s : Bool} {n a : Nat}
    (h : simdAdmitted (.int .i64 s) n a = true)
    {xs : List (BitVec 64)} (hLen : xs.length = n) :
    encodeValV2 .little (.simd (.int .i64 s) n a) (vectorOf s xs) =
      .ok (plain (pack xs)) := by
  change (if !checkValV2 (vectorOf s xs) (.simd (.int .i64 s) n a) then
    Except.error FaultKind.unsupported
  else if !simdAdmitted (.int .i64 s) n a ||
      !Nat.beq (xs.map (laneOf s)).length n then
    .error .unsupported
  else encodeValListWith (encodeSimdLaneV2 .little (.int .i64 s))
    (xs.map (laneOf s))) = _
  rw [valid_vectorOf h hLen, h, list_length_map, hLen, nat_beq_refl]
  exact encode_lanes s xs

theorem encode_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {xs : List (BitVec 64)} (hLen : xs.length = n) :
    encodeValV2 .little (.simd (.int .i64 true) n a) (vector xs) =
      .ok (plain (pack xs)) :=
  encode_vectorOf h hLen

private theorem take_drop :
    ∀ (n : Nat) (bs : List UInt8), bs.take n ++ bs.drop n = bs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, b :: bs => congrArg (List.cons b) (take_drop n bs)

/-- The result of a load preserves every bit of the original byte span. -/
theorem pack_unpack :
    ∀ (n : Nat) (bs : List UInt8), bs.length = n * 8 →
      pack (unpack n bs) = bs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by cases h
  | n + 1, bs, h => by
    let ⟨ht, hd⟩ := split_length h
    have hLt := decodeUInt_lt .little (bs.take 8)
    have hInv := encodeUInt_decodeUInt .little (bs.take 8)
    rw [ht] at hLt hInv
    have hBits : (BitVec.ofNat 64 (decodeUInt .little (bs.take 8))).toNat =
        decodeUInt .little (bs.take 8) := Nat.mod_eq_of_lt hLt
    unfold unpack pack
    rw [hBits, hInv, pack_unpack n _ hd, take_drop]

/-! ## Transfers of any integer or integer vector -/

/-- Initialized bytes decode to the little-endian integer they hold. -/
theorem decode_int {w : IntWidth} {bytes : List AllocByte} {bs : List UInt8}
    (s : Bool) (hi : initBytes? bytes = some bs)
    (hLen : bs.length = (intLayout w).size) :
    decodeValV2 .little (.int w s) bytes = .ok (some (integer w s bs)) ∧
      checkValV2 (integer w s bs) (.int w s) = true :=
  decodeVal_int_of_initBytes? .little w s
    ((initBytes?_length hi).symm.trans
      (hLen.trans (intLayout_size_eq_byteSize w))) hi

/-- A valid integer encodes to its little-endian bytes, without marks. -/
theorem encode_int {w : IntWidth} {s : Bool} {x : BitVec 128}
    (hv : checkValV2 (.scalar ⟨w, s, x⟩) (.int w s) = true) :
    encodeValV2 .little (.int w s) (.scalar ⟨w, s, x⟩) =
      .ok (plain (encodeUInt .little w.byteSize x.toNat)) := by
  change (if !checkValV2 (.scalar ⟨w, s, x⟩) (.int w s) then
      Except.error FaultKind.unsupported
    else encodeVal .little (.int w s) (.scalar ⟨w, s, x⟩)) = _
  rw [ite_bool_false (by rw [hv]; rfl)]
  unfold encodeVal
  rw [ite_bool_false (by
    rw [show checkVal (.scalar ⟨w, s, x⟩) (.int w s) = true from hv]; rfl)]
  rfl

namespace BitsTy

variable {ty : MirTy} {size : Nat}

theorem sized (h : BitsTy ty size) : isUnsizedTy ty = false := by
  cases h <;> rfl

theorem pointee (h : BitsTy ty size) : isSupportedV2PointeeTy ty = true := by
  cases h with
  | int => rfl
  | @simd w s n a h =>
    change (simdAdmitted (.int w s) n a || simdAdmitted (.int w s) n a) = true
    rw [h]
    rfl

theorem layout (h : BitsTy ty size) :
    ∃ a, layoutOfTyV2 ty = some ⟨size, a⟩ := by
  cases h with
  | int w => exact ⟨(intLayout w).alignLog2, rfl⟩
  | @simd w s n a h =>
    refine ⟨a, ?_⟩
    change (if simdAdmitted (.int w s) n a then
      some (LayoutData.mk (n * w.byteSize) a) else none) = _
    rw [ite_bool_true h]

/-- A transfer is never empty and never exceeds the size limit. -/
theorem bounds (h : BitsTy ty size) :
    0 < size ∧ Nat.blt size isizeMaxBytes = true := by
  cases h with
  | int w => cases w <;> exact ⟨by decide, rfl⟩
  | @simd w s n a h =>
    unfold simdAdmitted at h
    have hr := V2Memory.Internal.bool_and_left
      (V2Memory.Internal.bool_and_left (V2Memory.Internal.bool_and_left h))
    have hSize : n * w.byteSize < Nat.pow 2 61 :=
      lt_of_blt_true (V2Memory.Internal.bool_and_right hr)
    exact ⟨Nat.mul_pos
      (lt_of_blt_true (V2Memory.Internal.bool_and_left
        (V2Memory.Internal.bool_and_left hr)))
      (by cases w <;> decide),
      blt_true_of_lt (Nat.lt_trans hSize (by decide))⟩

theorem nonempty (h : BitsTy ty size) : Nat.beq size 0 = false := by
  have hs := h.bounds.1
  cases size with
  | zero => cases hs
  | succ _ => rfl

/-- Initialized bytes always decode to a valid value. No bit pattern is
refused, and provenance marks do not matter. -/
theorem decode (h : BitsTy ty size) {bytes : List AllocByte}
    {bs : List UInt8} (hi : initBytes? bytes = some bs)
    (hLen : bs.length = size) :
    ∃ v, decodeValV2 .little ty bytes = .ok (some v) ∧
      checkValV2 v ty = true := by
  cases h with
  | int w s => exact ⟨integer w s bs, decode_int s hi hLen⟩
  | simd h => exact ⟨_, decode_simd h hi hLen⟩

/-- Every valid value encodes to exactly its layout size. -/
theorem encode (h : BitsTy ty size) {v : Val} (hv : checkValV2 v ty = true) :
    ∃ bytes, encodeValV2 .little ty v = .ok bytes ∧ bytes.length = size := by
  cases h with
  | int w s =>
    let ⟨x, hx, _⟩ := checkValV2_int_iff.mp hv
    subst hx
    exact ⟨_, encode_int hv,
      by rw [plain_length, encodeUInt_length, intLayout_size_eq_byteSize]⟩
  | @simd w s n a h =>
    cases v with
    | array vs =>
      have hvs := hv
      dsimp only [checkValV2] at hvs
      let ⟨bytes, he, hl⟩ :=
        encode_int_lanes vs (V2Memory.Internal.bool_and_right hvs)
      have hn := Nat.eq_of_beq_eq_true (V2Memory.Internal.bool_and_right
        (V2Memory.Internal.bool_and_left hvs))
      refine ⟨bytes, ?_, hl.trans (by rw [hn])⟩
      change (if !checkValV2 (.array vs) (.simd (.int w s) n a) then
        Except.error FaultKind.unsupported
      else if !simdAdmitted (.int w s) n a || !Nat.beq vs.length n then
        .error .unsupported
      else encodeValListWith (encodeSimdLaneV2 .little (.int w s)) vs) = _
      rw [hv, h, hn, nat_beq_refl]
      exact he
    | optionVal o => cases o <;> cases hv
    | boxPtr _ l => cases l <;> cases hv
    | _ => cases hv

end BitsTy

private theorem read_bytes (body : Option Body) {ty : MirTy} {size : Nat}
    {m : MemoryState} {aid : Nat} {off : UInt64} {bytes : List AllocByte}
    (h : BitsTy ty size)
    (hRead : readBytes m ⟨aid, off.toNat⟩ size 0 = .ok bytes) :
    execCoreCallOp m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty body =
      (if anyByteHasProv bytes && !(match body with
          | some b => singleArrayAccessV2 b | none => false) then
         .error .unsupported
       else match decodeValV2 .little ty bytes with
       | .ok (some v) => .ok v
       | .ok none => .error .undefined
       | .error k => .error k) := by
  let ⟨_, hLay⟩ := h.layout
  dsimp only [execCoreCallOp]
  rw [mirTy_beq_refl, h.sized, h.pointee, hLay]
  dsimp only
  rw [h.nonempty]
  rw [hRead]
  dsimp only [profileV2TargetEndian]
  cases h <;> cases body <;> rfl

/-- With only a raw pointer, a marked byte still prevents the load. -/
theorem load_unsupported {ty : MirTy} {size : Nat} {m : MemoryState}
    {aid : Nat} {off : UInt64} {alloc : Allocation}
    (h : BitsTy ty size)
    (hFind : findAllocation aid m.allocations = some alloc)
    (hLive : alloc.live = true)
    (hBounds : isInBounds alloc off.toNat size = true)
    (hProv : anyByteHasProv ((alloc.bytes.drop off.toNat).take size) =
      true) :
    execCoreCallOpWithMemOutcome m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
      .fault .unsupported := by
  have hOp := read_bytes (off := off) none h
    (readBytes_ok_of_alloc (m := m) (place := ⟨aid, off.toNat⟩)
      hFind hLive hBounds (isAligned_zero alloc _))
  rw [hProv] at hOp
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execCoreCallWithMemOutcome]
  rw [hOp]
  rfl

/-- An array-derived load returns the decoded span, whatever provenance the
bytes carry, and leaves all bytes and their marks unchanged. -/
theorem load_bits {body : Body} {ty : MirTy} {size : Nat} {m : MemoryState}
    {aid : Nat} {off : UInt64} {bytes : List AllocByte} {v : Val}
    (h : BitsTy ty size)
    (hAccess : singleArrayAccessV2 body = true)
    (hRead : readBytes m ⟨aid, off.toNat⟩ size 0 = .ok bytes)
    (hDec : decodeValV2 .little ty bytes = .ok (some v)) :
    execCoreCallOpInBodyOutcome body m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty = .ok v m := by
  have hOp := read_bytes (off := off) (some body) h hRead
  dsimp only at hOp
  rw [ite_bool_false (by
    rw [hAccess]
    cases anyByteHasProv bytes <;> rfl), hDec] at hOp
  dsimp only [execCoreCallOpInBodyOutcome]
  rw [hOp]

/-- An unaligned store writes the encoded value to exactly the designated
span. The overwritten contents can be arbitrary. -/
theorem store_bits {ty : MirTy} {size : Nat} {m out : MemoryState}
    {aid : Nat} {off : UInt64} {bytes : List AllocByte} {v : Val}
    (h : BitsTy ty size) (hv : checkValV2 v ty = true)
    (hEnc : encodeValV2 .little ty v = .ok bytes)
    (hWrite : writeBytes m ⟨aid, off.toNat⟩ 0 bytes = .ok out) :
    execCoreCallOpWithMemOutcome m (.ptrWriteUnaligned ty)
      [(.rawPtr .mut ty, .ptr ⟨some aid, off, .isize⟩), (ty, v)]
      .unit = .ok .unit out := by
  let ⟨_, hLay⟩ := h.layout
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execCoreCallWithMemOutcome, execCoreContractOpOutcome,
    execCoreContractOpInfallible]
  rw [mirTy_beq_refl, h.sized, h.pointee, hLay, hv]
  dsimp only
  rw [h.nonempty]
  unfold profileV2TargetEndian
  rw [hEnc]
  dsimp only
  rw [hWrite]
  rfl

/-- Only the span changes. Both the prefix and the suffix are preserved. -/
@[expose] noncomputable def overwrite (m : MemoryState) (alloc : Allocation)
    (off : Nat) (bytes : List AllocByte) : MemoryState :=
  let bytes := alloc.bytes.take off ++ bytes ++
    alloc.bytes.drop (off + bytes.length)
  { m with allocations :=
      replaceAllocation { alloc with bytes := bytes } m.allocations }

theorem write_span {size : Nat} {m : MemoryState} {aid off : Nat}
    {alloc : Allocation} {bytes : List AllocByte}
    (hPos : Nat.beq size 0 = false) (hLen : bytes.length = size)
    (hFind : findAllocation aid m.allocations = some alloc)
    (hLive : alloc.live = true)
    (hMut : alloc.mutability = .mut)
    (hBounds : isInBounds alloc off size = true) :
    writeBytes m ⟨aid, off⟩ 0 bytes = .ok (overwrite m alloc off bytes) :=
  writeBytes_nonempty_ok_of_alloc (m := m) (place := ⟨aid, off⟩)
    (by rw [hLen]; exact hPos) hFind hLive hMut
    (by rw [hLen]; exact hBounds) (isAligned_zero alloc _)

/-! ## The NEON memory intrinsics

`vld1q_u8`, `vld1q_u64` and `vst1q_u64` take a pointer to one element. They
cast it to the vector type and then make the unaligned access above.
-/

/-- A NEON transfer of `k` unsigned integers of width `w`, by a load
(`.shared`) or a store (`.mut`), and the vector type that holds them. -/
inductive NeonTy : Mutability → IntWidth → Nat → MirTy → Prop where
  | bytes : NeonTy .shared .i8 16 (.simd (.int .i8 false) 16 4)
  | words (m : Mutability) : NeonTy m .i64 2 (.simd (.int .i64 false) 2 4)

theorem NeonTy.bits {m : Mutability} {w : IntWidth} {k : Nat} {ty : MirTy}
    (h : NeonTy m w k ty) : BitsTy ty 16 := by
  cases h with
  | bytes => exact .simd (w := .i8) (n := 16) rfl
  | words => exact .simd (w := .i64) (n := 2) rfl

/-- Every NEON transfer moves exactly 16 bytes. -/
theorem NeonTy.span {m : Mutability} {w : IntWidth} {k : Nat} {ty : MirTy}
    (h : NeonTy m w k ty) :
    Nat.blt k (Nat.pow 2 64) = true ∧ k * (intLayout w).size = 16 := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- An array-derived load returns the integers that the span holds, whatever
provenance the bytes carry. Memory, including the marks, is unchanged. -/
theorem neon_load {body : Body} {w : IntWidth} {k : Nat} {ty : MirTy}
    {m : MemoryState} {aid : Nat} {off : UInt64} {bytes : List AllocByte}
    {bs : List UInt8} (h : NeonTy .shared w k ty)
    (hAccess : singleArrayAccessV2 body = true)
    (hRead : readBytes m ⟨aid, off.toNat⟩ 16 0 = .ok bytes)
    (hBytes : initBytes? bytes = some bs) (hLen : bs.length = 16) :
    execCoreCallOpInBodyOutcome body m (.neonLd1 ty)
        [(.rawPtr .shared (.int w false), .ptr ⟨some aid, off, .isize⟩)] ty =
        .ok (.array (integers w false k bs)) m ∧
      checkValV2 (.array (integers w false k bs)) ty = true := by
  cases h with
  | bytes =>
    let ⟨hDec, hv⟩ := decode_simd (w := .i8) (s := false) (n := 16) (a := 4)
      rfl hBytes hLen
    exact ⟨load_bits (NeonTy.bits .bytes) hAccess hRead hDec, hv⟩
  | words =>
    let ⟨hDec, hv⟩ := decode_simd (w := .i64) (s := false) (n := 2) (a := 4)
      rfl hBytes hLen
    exact ⟨load_bits (NeonTy.bits (.words .shared)) hAccess hRead hDec, hv⟩

/-- A store writes the little-endian bytes of both lanes to exactly the
designated span. The overwritten contents can be arbitrary. -/
theorem neon_store {m out : MemoryState} {aid : Nat} {off : UInt64}
    {xs : List (BitVec 64)} (hLen : xs.length = 2)
    (hWrite : writeBytes m ⟨aid, off.toNat⟩ 0 (plain (pack xs)) = .ok out) :
    let ty := MirTy.simd (.int .i64 false) 2 4
    execCoreCallOpWithMemOutcome m (.neonSt1 ty)
      [(.rawPtr .mut (.int .i64 false), .ptr ⟨some aid, off, .isize⟩),
        (ty, vectorOf false xs)] .unit = .ok .unit out :=
  store_bits (NeonTy.bits (.words .mut)) (valid_vectorOf rfl hLen)
    (encode_vectorOf rfl hLen) hWrite

/-! ## Transfers of signed 64-bit lanes -/

theorem packed_length :
    ∀ xs : List (BitVec 64), (plain (pack xs)).length = xs.length * 8
  | [] => rfl
  | x :: xs => by
    unfold pack
    rw [plain_append, List.length_append, plain_length, encodeUInt_length,
      packed_length xs, Nat.add_comm]
    exact (Nat.succ_mul xs.length 8).symm

/-- The low-address prefix and all bytes after the span are preserved. -/
@[expose] noncomputable def written (m : MemoryState) (alloc : Allocation)
    (off : Nat) (xs : List (BitVec 64)) : MemoryState :=
  let bytes := alloc.bytes.take off ++ plain (pack xs) ++
    alloc.bytes.drop (off + xs.length * 8)
  { m with allocations :=
      replaceAllocation { alloc with bytes := bytes } m.allocations }

/-- Every initialized, provenance-free span of the required length
decodes with no dependence on the alignment of the base or the offset. -/
theorem load {n a : Nat} {m : MemoryState} {aid : Nat}
    {off : UInt64} {alloc : Allocation} {bs : List UInt8}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hFind : findAllocation aid m.allocations = some alloc)
    (hLive : alloc.live = true)
    (hBounds : isInBounds alloc off.toNat (n * 8) = true)
    (hBytes : (alloc.bytes.drop off.toNat).take (n * 8) = plain bs) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreCallOpWithMemOutcome m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
      .ok (vector (unpack n bs)) m := by
  have hLen : bs.length = n * 8 := by
    rw [← plain_length bs, ← hBytes]
    exact list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true hBounds)
  have hRead := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off.toNat⟩)
    hFind hLive hBounds (isAligned_zero alloc _)
  rw [hBytes] at hRead
  have hOp := read_bytes (off := off) none (.simd h) hRead
  dsimp only at hOp
  rw [plain_no_prov, decode_vector h hLen] at hOp
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execCoreCallWithMemOutcome]
  rw [hOp]
  rfl

/-- An array-derived load accepts any initialized provenance pattern
and leaves all bytes, including their marks, unchanged. -/
theorem load_array {body : Body} {n a : Nat} {m : MemoryState} {aid : Nat}
    {off : UInt64} {alloc : Allocation} {bs : List UInt8}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hAccess : singleArrayAccessV2 body = true)
    (hFind : findAllocation aid m.allocations = some alloc)
    (hLive : alloc.live = true)
    (hBounds : isInBounds alloc off.toNat (n * 8) = true)
    (hBytes : initBytes? ((alloc.bytes.drop off.toNat).take (n * 8)) =
      some bs) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreCallOpInBodyOutcome body m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
      .ok (vector (unpack n bs)) m :=
  load_bits (.simd h) hAccess
    (readBytes_ok_of_alloc (m := m) (place := ⟨aid, off.toNat⟩)
      hFind hLive hBounds (isAligned_zero alloc _))
    (decode_initialized h hBytes ((initBytes?_length hBytes).trans
      (list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true hBounds))))

theorem overwrite_vector (m : MemoryState) (alloc : Allocation) (off : Nat)
    (xs : List (BitVec 64)) :
    overwrite m alloc off (plain (pack xs)) = written m alloc off xs := by
  unfold overwrite written
  rw [packed_length]

/-- An unaligned store writes the little-endian lane bytes to exactly
the designated span. The overwritten contents can be arbitrary. -/
theorem store {n a : Nat} {m : MemoryState} {aid : Nat}
    {off : UInt64} {alloc : Allocation} {xs : List (BitVec 64)}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : xs.length = n)
    (hFind : findAllocation aid m.allocations = some alloc)
    (hLive : alloc.live = true)
    (hMut : alloc.mutability = .mut)
    (hBounds : isInBounds alloc off.toNat (n * 8) = true) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreCallOpWithMemOutcome m (.ptrWriteUnaligned ty)
      [(.rawPtr .mut ty, .ptr ⟨some aid, off, .isize⟩), (ty, vector xs)]
      .unit = .ok .unit (written m alloc off.toNat xs) := by
  dsimp only
  rw [← overwrite_vector]
  exact store_bits (.simd h) (valid_vector h hLen) (encode_vector h hLen)
    (write_span (BitsTy.simd h).nonempty (by rw [packed_length, hLen]; rfl)
      hFind hLive hMut hBounds)

/-! ## Inverting the checked arguments -/

private theorem lane_of_valid {w : IntWidth} {s : Bool} {v : Val}
    (h : checkSimdLaneVal (.int w s) v = true) :
    ∃ x : BitVec 128, v = .scalar ⟨w, s, truncateBits w x⟩ := by
  cases v with
  | scalar sv =>
    let ⟨bits, hv, ht⟩ :=
      (checkVal_int_iff (w := w) (s := s) (v := .scalar sv)).mp h
    exact ⟨bits, by rw [ht]; exact hv⟩
  | _ => cases h

/-- Every checked integer vector is a list of truncated lanes. -/
theorem lanes_of_valid {w : IntWidth} {s : Bool} {n a : Nat} {v : Val}
    (h : checkValV2 v (.simd (.int w s) n a) = true) :
    ∃ xs : List (BitVec 128), xs.length = n ∧
      v = .array (xs.map fun x => .scalar ⟨w, s, truncateBits w x⟩) := by
  have each : ∀ vs : List Val,
      checkValUniformV2 (checkSimdLaneVal (.int w s)) vs = true →
      ∃ xs : List (BitVec 128),
        vs = xs.map fun x => .scalar ⟨w, s, truncateBits w x⟩ := by
    intro vs
    induction vs with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons v vs ih =>
      intro hv
      unfold checkValUniformV2 at hv
      let ⟨x, hx⟩ := lane_of_valid (bool_and_left hv)
      let ⟨xs, hxs⟩ := ih (bool_and_right hv)
      exact ⟨x :: xs, by rw [hx, hxs]; rfl⟩
  cases v with
  | array vs =>
    dsimp only [checkValV2] at h
    let ⟨xs, hxs⟩ := each vs (bool_and_right h)
    have hLen := Nat.eq_of_beq_eq_true (bool_and_right (bool_and_left h))
    rw [hxs, list_length_map] at hLen
    exact ⟨xs, hLen, congrArg Val.array hxs⟩
  | optionVal o => cases o <;> cases h
  | boxPtr _ l => cases l <;> cases h
  | _ => cases h

private theorem words_of_lanes (s : Bool) :
    ∀ xs : List (BitVec 128),
      xs.map (fun x => Val.scalar ⟨.i64, s, truncateBits .i64 x⟩) =
        (xs.map fun x => BitVec.ofNat 64 x.toNat).map (laneOf s)
  | [] => rfl
  | x :: xs => by
    have hBits : BitVec.ofNat 128 x.toNat = x :=
      bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)
    have hx : laneOf s (BitVec.ofNat 64 x.toNat) =
        .scalar ⟨.i64, s, truncateBits .i64 x⟩ := by
      unfold laneOf
      rw [← truncateBits_i64_ofNat, hBits]
    exact congr (congrArg List.cons hx.symm) (words_of_lanes s xs)

/-- Every checked vector argument is covered by the lane model. -/
theorem vectorOf_of_valid {s : Bool} {n a : Nat} {v : Val}
    (h : checkValV2 v (.simd (.int .i64 s) n a) = true) :
    ∃ xs : List (BitVec 64), v = vectorOf s xs ∧ xs.length = n :=
  let ⟨xs, hLen, hv⟩ := lanes_of_valid h
  ⟨xs.map fun x => BitVec.ofNat 64 x.toNat,
    hv.trans (congrArg Val.array (words_of_lanes s xs)),
    (list_length_map _ xs).trans hLen⟩

/-- `vectorOf_of_valid` for signed lanes. -/
theorem vector_of_valid {n a : Nat} {v : Val}
    (h : checkValV2 v (.simd (.int .i64 true) n a) = true) :
    ∃ xs : List (BitVec 64), v = vector xs ∧ xs.length = n :=
  vectorOf_of_valid h

open V2Memory.Internal

private theorem init_of_some :
    ∀ (bs : List AllocByte) {raw}, initBytes? bs = some raw →
      isSliceAllInit bs = true
  | [], _, _ => rfl
  | .uninit :: _, _, h => by cases h
  | .init _ _ :: bs, _, h => by
    unfold initBytes? at h
    cases he : initBytes? bs with
    | none => rw [he] at h; cases h
    | some _ => exact init_of_some bs he

private theorem init_of_decoded_int {w : IntWidth} {bs : List AllocByte}
    {v : Val} (h : decodeValV2 .little (.int w false) bs = .ok (some v)) :
    isSliceAllInit bs = true := by
  change decodeVal .little (.int w false) bs = .ok (some v) at h
  dsimp only [decodeVal, layoutOfTy] at h
  let ⟨_, hOk⟩ := ite_err_eq_ok h
  rw [ite_bool_false (intLayout_size_beq_zero w)] at hOk
  cases hi : initBytes? bs with
  | none => rw [hi] at hOk; cases hOk
  | some _ => exact init_of_some bs hi

private theorem init_join :
    ∀ (n : Nat) (bs : List AllocByte),
      isSliceAllInit (bs.take n) = true →
      isSliceAllInit (bs.drop n) = true → isSliceAllInit bs = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => rfl
  | _ + 1, .uninit :: _, h, _ => by cases h
  | n + 1, .init _ _ :: bs, ht, hd => init_join n bs ht hd

private theorem chunks_init {w : IntWidth} {size : Nat} :
    ∀ (k : Nat) (bs : List AllocByte) {vs},
      decodeFixedChunks size (decodeValV2 .little (.int w false)) k bs =
        .ok (some vs) → isSliceAllInit bs = true
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => by cases h
  | k + 1, bs, _, h => by
    unfold decodeFixedChunks at h
    cases ht : decodeValV2 .little (.int w false) (bs.take size) with
    | error _ => rw [ht] at h; cases h
    | ok v =>
      rw [ht] at h
      cases hd : decodeFixedChunks size (decodeValV2 .little (.int w false))
          k (bs.drop size) with
      | error _ => rw [hd] at h; cases v <;> cases h
      | ok vs =>
        rw [hd] at h
        cases v with
        | none => cases vs <;> cases h
        | some _ =>
          cases vs with
          | none => cases h
          | some _ =>
            exact init_join size bs (init_of_decoded_int ht)
              (chunks_init k _ hd)

private theorem array_init {w : IntWidth} {k : Nat} {bs : List AllocByte}
    {v : Val} (h : decodeValV2 .little (.array (.int w false) k) bs =
      .ok (some v)) : isSliceAllInit bs = true := by
  dsimp only [decodeValV2, layoutOfTyV2, layoutOfTy] at h
  let ⟨_, hOk⟩ := ite_err_eq_ok h
  cases hd : decodeFixedChunks (intLayout w).size
      (fun b => decodeVal .little (.int w false) b) k bs with
  | error _ => rw [hd] at hOk; cases hOk
  | ok vs =>
    cases vs with
    | none => rw [hd] at hOk; cases hOk
    | some _ => exact chunks_init k _ hd

theorem payload_of_init :
    ∀ (bytes : List AllocByte), isSliceAllInit bytes = true →
      ∃ bs : List UInt8, initBytes? bytes = some bs
  | [], _ => ⟨[], rfl⟩
  | .uninit :: _, h => by cases h
  | .init b _ :: bytes, hi => by
    let ⟨bs, h⟩ := payload_of_init bytes hi
    exact ⟨b :: bs, by rw [initBytes?, h]⟩

theorem plain_of_init :
    ∀ (bytes : List AllocByte), isSliceAllInit bytes = true →
      anyByteHasProv bytes = false → ∃ bs : List UInt8, bytes = plain bs
  | [], _, _ => ⟨[], rfl⟩
  | .uninit :: _, h, _ => by cases h
  | .init _ (some _) :: _, _, h => by cases h
  | .init b none :: bytes, hi, hp => by
    let ⟨bs, h⟩ := plain_of_init bytes hi hp
    exact ⟨b :: bs, congrArg (List.cons (AllocByte.init b none)) h⟩

/-- A checked array argument gives access to every byte of its span, and
remains valid when the helper unsizes it to a slice. Only the alignment of
the array element is ever required. -/
theorem array_span_of_bits {m : MemoryState} {req : Mutability}
    {ty : MirTy} {w : IntWidth} {k size : Nat} {p : PtrVal}
    (h : BitsTy ty size)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = size)
    (hRef : refValidInMem m req (.array (.int w false) k) (.ptr p) = .ok ()) :
    ∃ aid alloc, p.allocId = some aid ∧
      findAllocation aid m.allocations = some alloc ∧ alloc.live = true ∧
      isInBounds alloc p.offsetBytes.toNat size = true ∧
      (req = .mut → alloc.mutability = .mut) ∧
      isSliceAllInit ((alloc.bytes.drop p.offsetBytes.toNat).take size) =
        true ∧
      refValidInMem m req (.slice (.int w false))
        (.slicePtr p (UInt64.ofNat k)) = .ok () := by
  let ⟨hNonempty, hSmall⟩ := h.bounds
  have hPos : Nat.blt 0 size = true := blt_true_of_lt hNonempty
  have hLay : layoutOfTyV2 (.array (.int w false) k) =
      some ⟨size, (intLayout w).alignLog2⟩ := by
    rw [← hSize]
    rfl
  rw [refValidInMem_ptr_eq m req _ p rfl] at hRef
  unfold refPtrBody at hRef
  rw [ite_bool_false (show isKeyEnumReceiverV2 (.array (.int w false) k) =
      false from rfl),
    ite_bool_false (show isCursorOption (.array (.int w false) k) =
      false from rfl)] at hRef
  let ⟨_, hRef'⟩ := ite_err_eq_ok hRef
  rw [hLay] at hRef'
  dsimp only at hRef'
  let ⟨aid, ha⟩ : ∃ aid, p.allocId = some aid := by
    cases hAid : p.allocId with
    | some aid => exact ⟨aid, rfl⟩
    | none =>
      rw [hAid] at hRef'
      dsimp only at hRef'
      let ⟨hBad, _⟩ := ite_err_eq_ok hRef'
      rw [hPos] at hBad
      cases he : Nat.beq p.offsetBytes.toNat 0 <;> rw [he] at hBad <;> cases hBad
  rw [ha] at hRef'
  dsimp only at hRef'
  let ⟨alloc, hf⟩ : ∃ alloc, findAllocation aid m.allocations = some alloc := by
    cases hFind : findAllocation aid m.allocations with
    | some alloc => exact ⟨alloc, rfl⟩
    | none => rw [hFind] at hRef'; cases hRef'
  rw [hf] at hRef'
  dsimp only at hRef'
  let ⟨hBounds, hRef''⟩ := ite_err_eq_ok hRef'
  let ⟨hMut, hDec⟩ := ite_err_eq_ok hRef''
  have hLive : alloc.live = true := by
    cases he : alloc.live with
    | true => rfl
    | false => rw [he] at hBounds; cases hBounds
  have hIn : isInBounds alloc p.offsetBytes.toNat size = true := by
    cases he : isInBounds alloc p.offsetBytes.toNat size with
    | true => rfl
    | false => rw [hLive, he] at hBounds; cases hBounds
  have hInit : isSliceAllInit
      ((alloc.bytes.drop p.offsetBytes.toNat).take size) = true := by
    rw [ite_bool_false (show tyContainsUnsafeCellOrAtomic
      (.array (.int w false) k) = false from rfl)] at hDec
    cases hd : decodeValV2 profileV2TargetEndian (.array (.int w false) k)
        ((alloc.bytes.drop p.offsetBytes.toNat).take size) with
    | error _ => rw [hd] at hDec; cases hDec
    | ok v =>
      cases v with
      | none => rw [hd] at hDec; cases hDec
      | some _ => exact array_init hd
  refine ⟨aid, alloc, ha, hf, hLive, hIn, ?_, hInit, ?_⟩
  · intro hReq
    cases he : alloc.mutability with
    | «mut» => rfl
    | shared => rw [hReq, he, hPos] at hMut; cases hMut
  · rw [refValidInMem_slice_int_eq]
    dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck]
    rw [show layoutOfTyV2 (.int w false) = some (intLayout w) from rfl]
    dsimp only
    rw [toNat_uint64_ofNat_lt (lt_of_blt_true hLen), hSize, hSmall, ha]
    dsimp only
    rw [hf]
    dsimp only
    rw [ite_bool_false hBounds, ite_bool_false hMut,
      ite_bool_false (show (!true) = false from rfl)]
    dsimp only
    rw [hInit]
    rfl

/-- `array_span_of_bits` for a vector of signed 64-bit lanes. -/
theorem array_span {m : MemoryState} {req : Mutability}
    {w : IntWidth} {k n a : Nat} {p : PtrVal}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8)
    (hRef : refValidInMem m req (.array (.int w false) k) (.ptr p) = .ok ()) :
    ∃ aid alloc, p.allocId = some aid ∧
      findAllocation aid m.allocations = some alloc ∧ alloc.live = true ∧
      isInBounds alloc p.offsetBytes.toNat (n * 8) = true ∧
      (req = .mut → alloc.mutability = .mut) ∧
      isSliceAllInit ((alloc.bytes.drop p.offsetBytes.toNat).take (n * 8)) =
        true ∧
      refValidInMem m req (.slice (.int w false))
        (.slicePtr p (UInt64.ofNat k)) = .ok () :=
  array_span_of_bits (.simd h) hLen hSize hRef

end Anneal.MirWp.Unaligned

end
