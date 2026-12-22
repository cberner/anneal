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
# Unaligned integer vectors

The x86-64 helpers transfer a packed vector of signed 64-bit lanes.
The byte model stores the bit pattern of each lane in little-endian
order. In a checked integer-array load, only the initialized byte
values determine the result. A raw load without that typed source
still requires provenance-free bytes. A store overwrites the span.
-/

/-- Initialized bytes with no provenance, as produced by integer stores. -/
@[expose] def plain (bs : List UInt8) : List AllocByte :=
  bs.map (fun b => AllocByte.init b none)

/-- The bit pattern of an i64 lane, without sign extension. -/
@[expose] noncomputable def lane (x : BitVec 64) : Val :=
  .scalar ⟨.i64, true, bvZeroExtend 128 x⟩

/-- A packed vector, in increasing lane order. -/
@[expose] noncomputable def vector (xs : List (BitVec 64)) : Val :=
  .array (xs.map lane)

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

private theorem split_length {bs : List UInt8} {n : Nat}
    (h : bs.length = (n + 1) * 8) :
    (bs.take 8).length = 8 ∧ (bs.drop 8).length = n * 8 := by
  rw [Nat.succ_mul] at h
  have h8 : 0 + 8 ≤ bs.length := by
    rw [h]
    exact Nat.le_add_left _ _
  exact ⟨list_drop_take_len 0 8 bs h8,
    by rw [drop_length, h, Nat.add_sub_cancel]⟩

theorem unpack_length :
    ∀ (n : Nat) (bs : List UInt8), (unpack n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => congrArg Nat.succ (unpack_length n (bs.drop 8))

private theorem decoded_lane {bytes : List AllocByte} {bs : List UInt8}
    (hi : initBytes? bytes = some bs) (h : bs.length = 8) :
    decodeSimdLaneV2 .little (.int .i64 true) bytes =
      .ok (some (lane (BitVec.ofNat 64 (decodeUInt .little bs)))) := by
  have hLt := decodeUInt_lt .little bs
  rw [h] at hLt
  unfold decodeSimdLaneV2
  rw [← initBytes?_length hi, h,
    show (!Nat.beq 8 (SimdElemTy.int .i64 true).byteSize) = false from rfl, hi]
  change (match evalConstLit (.int .i64 true)
      (.scalar (BitVec.ofNat 128 (decodeUInt .little bs))) with
    | .ok v => Except.ok (some v)
    | .error k => Except.error k) = _
  dsimp only [evalConstLit]
  rw [truncateBits_i64_ofNat_lt hLt,
    ite_bool_false (bv128_bne_self_eq_false _)]
  unfold lane
  rw [← truncateBits_i64_ofNat,
    truncateBits_i64_ofNat_lt hLt]

private theorem decode_chunks :
    ∀ (n : Nat) {bytes : List AllocByte} {bs : List UInt8},
      initBytes? bytes = some bs → bs.length = n * 8 →
      decodeFixedChunks 8 (decodeSimdLaneV2 .little (.int .i64 true))
        n bytes = .ok (some ((unpack n bs).map lane))
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, hi, h => by rw [initBytes?_length hi] at h; cases h
  | n + 1, _, _, hi, h => by
    let ⟨ht, hd⟩ := split_length h
    let ⟨hit, hid⟩ := init_split 8 hi
    unfold decodeFixedChunks
    rw [decoded_lane hit ht, decode_chunks n hid hd]
    rfl

/-- Decoding observes only the initialized bits, independently of how
the provenance marks are distributed across lanes. -/
theorem decode_initialized {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {bytes : List AllocByte} {bs : List UInt8}
    (hi : initBytes? bytes = some bs) (hLen : bs.length = n * 8) :
    decodeValV2 .little (.simd (.int .i64 true) n a) bytes =
      .ok (some (vector (unpack n bs))) := by
  dsimp only [decodeValV2]
  rw [← initBytes?_length hi, hLen, h, ite_bool_false (by
    change (!true || !Nat.beq (n * 8) (n * 8)) = false
    rw [nat_beq_refl]
    rfl)]
  rw [show (SimdElemTy.int .i64 true).byteSize = 8 from rfl,
    decode_chunks n hi hLen]
  rfl

theorem decode_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {bs : List UInt8} (hLen : bs.length = n * 8) :
    decodeValV2 .little (.simd (.int .i64 true) n a) (plain bs) =
      .ok (some (vector (unpack n bs))) :=
  decode_initialized h (initBytes?_map_init bs) hLen

private theorem valid_lane (x : BitVec 64) :
    checkSimdLaneVal (.int .i64 true) (lane x) = true := by
  apply checkVal_scalar_of_toNat_lt
  rw [bvZeroExtend_128_toNat]
  exact x.isLt

private theorem valid_lanes :
    ∀ xs : List (BitVec 64),
      checkValUniformV2 (checkSimdLaneVal (.int .i64 true)) (xs.map lane) = true
  | [] => rfl
  | x :: xs => by
    unfold List.map checkValUniformV2
    rw [valid_lane, valid_lanes]
    rfl

theorem valid_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {xs : List (BitVec 64)} (hLen : xs.length = n) :
    checkValV2 (vector xs) (.simd (.int .i64 true) n a) = true := by
  dsimp only [vector, checkValV2]
  rw [h, list_length_map, hLen, nat_beq_refl, valid_lanes]
  rfl

private theorem encode_lane (x : BitVec 64) :
    encodeSimdLaneV2 .little (.int .i64 true) (lane x) =
      .ok (plain (encodeUInt .little 8 x.toNat)) := by
  have hv := valid_lane x
  unfold lane at hv
  dsimp only [lane, encodeSimdLaneV2]
  rw [ite_bool_true hv, bvZeroExtend_128_toNat]
  rfl

private theorem encode_lanes :
    ∀ xs : List (BitVec 64),
      encodeValListWith (encodeSimdLaneV2 .little (.int .i64 true))
        (xs.map lane) = .ok (plain (pack xs))
  | [] => rfl
  | x :: xs => by
    unfold List.map encodeValListWith pack
    rw [encode_lane, encode_lanes, plain_append]

theorem encode_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true)
    {xs : List (BitVec 64)} (hLen : xs.length = n) :
    encodeValV2 .little (.simd (.int .i64 true) n a) (vector xs) =
      .ok (plain (pack xs)) := by
  change (if !checkValV2 (vector xs) (.simd (.int .i64 true) n a) then
    Except.error FaultKind.unsupported
  else if !simdAdmitted (.int .i64 true) n a ||
      !Nat.beq (xs.map lane).length n then
    .error .unsupported
  else encodeValListWith (encodeSimdLaneV2 .little (.int .i64 true))
    (xs.map lane)) = _
  rw [valid_vector h hLen, h, list_length_map, hLen, nat_beq_refl]
  exact encode_lanes xs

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

private theorem nonempty {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true) :
    Nat.beq (n * 8) 0 = false := by
  cases n with
  | zero => cases h
  | succ n => rw [Nat.succ_mul]; rfl

private theorem supported {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true) :
    isSupportedV2PointeeTy (.simd (.int .i64 true) n a) = true := by
  change (simdAdmitted (.int .i64 true) n a ||
    simdAdmitted (.int .i64 true) n a) = true
  rw [h]
  rfl

private theorem layout_vector {n a : Nat}
    (h : simdAdmitted (.int .i64 true) n a = true) :
    layoutOfTyV2 (.simd (.int .i64 true) n a) = some ⟨n * 8, a⟩ := by
  change (if simdAdmitted (.int .i64 true) n a then
    some (LayoutData.mk (n * 8) a) else none) = _
  rw [ite_bool_true h]

private theorem read_bytes (body : Option Body) {n a : Nat} {m : MemoryState} {aid : Nat}
    {off : UInt64} {bytes : List AllocByte}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hRead : readBytes m ⟨aid, off.toNat⟩ (n * 8) 0 = .ok bytes) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreCallOp m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty body =
      (if anyByteHasProv bytes && !(match body with
          | some b => singleArrayAccessV2 b | none => false) then
         .error .unsupported
       else match decodeValV2 .little ty bytes with
       | .ok (some v) => .ok v
       | .ok none => .error .undefined
       | .error k => .error k) := by
  dsimp only [execCoreCallOp]
  rw [mirTy_beq_refl, supported h, layout_vector h]
  dsimp only
  rw [nonempty h]
  rw [hRead]
  dsimp only [profileV2TargetEndian]
  cases body <;> rfl

/-- With only a raw pointer, a marked byte still prevents the load. -/
theorem load_unsupported {n a : Nat} {m : MemoryState} {aid : Nat}
    {off : UInt64} {alloc : Allocation}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hFind : findAllocation aid m.allocations = some alloc)
    (hLive : alloc.live = true)
    (hBounds : isInBounds alloc off.toNat (n * 8) = true)
    (hProv : anyByteHasProv ((alloc.bytes.drop off.toNat).take (n * 8)) =
      true) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreCallOpWithMemOutcome m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
      .fault .unsupported := by
  have hRead := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off.toNat⟩)
    hFind hLive hBounds (isAligned_zero alloc _)
  have hOp := read_bytes (off := off) none h hRead
  dsimp only at hOp
  rw [hProv] at hOp
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execCoreCallWithMemOutcome]
  rw [hOp]
  rfl

theorem read_vector {n a : Nat} {m : MemoryState} {aid : Nat}
    {off : UInt64} {bs : List UInt8}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : bs.length = n * 8)
    (hRead : readBytes m ⟨aid, off.toNat⟩ (n * 8) 0 = .ok (plain bs)) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreCallOp m (.ptrReadUnaligned .shared ty)
      [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
      .ok (vector (unpack n bs)) := by
  have hOp := read_bytes (off := off) none h hRead
  dsimp only at hOp
  dsimp only
  rw [hOp]
  rw [plain_no_prov, decode_vector h hLen]
  rfl

theorem write_vector {n a : Nat} {m out : MemoryState} {aid : Nat}
    {off : UInt64} {xs : List (BitVec 64)}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : xs.length = n)
    (hWrite : writeBytes m ⟨aid, off.toNat⟩ 0 (plain (pack xs)) = .ok out) :
    let ty := MirTy.simd (.int .i64 true) n a
    execCoreContractOpInfallible m (.ptrWriteUnaligned ty)
      [(.rawPtr .mut ty, .ptr ⟨some aid, off, .isize⟩), (ty, vector xs)]
      .unit = .ok (.unit, out) := by
  dsimp only [execCoreContractOpInfallible]
  rw [mirTy_beq_refl, supported h, layout_vector h, valid_vector h hLen]
  dsimp only
  rw [nonempty h]
  unfold profileV2TargetEndian
  rw [encode_vector h hLen]
  dsimp only
  rw [hWrite]
  rfl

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
    apply list_drop_take_len
    exact (nat_ble_iff _ _).mp hBounds
  have hRead := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off.toNat⟩)
    hFind hLive hBounds (isAligned_zero alloc _)
  rw [hBytes] at hRead
  have hOp := read_vector (off := off) h hLen hRead
  dsimp only at hOp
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
      .ok (vector (unpack n bs)) m := by
  have hLen : bs.length = n * 8 := (initBytes?_length hBytes).trans
    (list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true hBounds))
  have hRead := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off.toNat⟩)
    hFind hLive hBounds (isAligned_zero alloc _)
  have hOp := read_bytes (off := off) (some body) h hRead
  dsimp only at hOp
  rw [ite_bool_false (by
    rw [hAccess]
    cases anyByteHasProv ((alloc.bytes.drop off.toNat).take (n * 8)) <;> rfl),
    decode_initialized h hBytes hLen] at hOp
  dsimp only [execCoreCallOpInBodyOutcome]
  rw [hOp]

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
  have hBytes := packed_length xs
  rw [hLen] at hBytes
  have hWrite := writeBytes_nonempty_ok_of_alloc (m := m)
    (place := ⟨aid, off.toNat⟩) (bytes := plain (pack xs))
    (by rw [hBytes]; exact nonempty h) hFind hLive hMut
    (by rw [hBytes]; exact hBounds) (isAligned_zero alloc _)
  have hOp := write_vector (off := off) h hLen hWrite
  dsimp only at hOp
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execCoreCallWithMemOutcome, execCoreContractOpOutcome]
  rw [hOp]
  unfold written
  rw [hLen, hBytes]
  rfl

/-! ## Inverting the checked arguments -/

private theorem lane_of_valid {v : Val}
    (h : checkSimdLaneVal (.int .i64 true) v = true) :
    ∃ x : BitVec 64, v = lane x := by
  cases v with
  | scalar sv =>
    let ⟨bits, hv, ht⟩ :=
      (checkVal_int_iff (w := .i64) (s := true) (v := .scalar sv)).mp h
    have hBits : BitVec.ofNat 128 bits.toNat = bits :=
      bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt bits.isLt)
    refine ⟨BitVec.ofNat 64 bits.toNat, ?_⟩
    unfold lane
    rw [← truncateBits_i64_ofNat, hBits, ht, hv]
  | _ => cases h

private theorem lanes_of_valid :
    ∀ vs : List Val,
      checkValUniformV2 (checkSimdLaneVal (.int .i64 true)) vs = true →
      ∃ xs : List (BitVec 64), vs = xs.map lane
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    unfold checkValUniformV2 at h
    let ⟨x, hx⟩ := lane_of_valid (bool_and_left h)
    let ⟨xs, hxs⟩ := lanes_of_valid vs (bool_and_right h)
    exact ⟨x :: xs, by rw [hx, hxs]; rfl⟩

/-- Every checked vector argument is covered by the lane model. -/
theorem vector_of_valid {n a : Nat} {v : Val}
    (h : checkValV2 v (.simd (.int .i64 true) n a) = true) :
    ∃ xs : List (BitVec 64), v = vector xs ∧ xs.length = n := by
  cases v with
  | array vs =>
    dsimp only [checkValV2] at h
    let ⟨xs, hxs⟩ := lanes_of_valid vs (bool_and_right h)
    have hLen := Nat.eq_of_beq_eq_true (bool_and_right (bool_and_left h))
    rw [hxs, list_length_map] at hLen
    exact ⟨xs, congrArg Val.array hxs, hLen⟩
  | optionVal o => cases o <;> cases h
  | boxPtr _ l => cases l <;> cases h
  | _ => cases h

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

/-- A checked array argument remains valid when the helper unsizes it
to a slice. The layout is that of the array element throughout. -/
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
        (.slicePtr p (UInt64.ofNat k)) = .ok () := by
  have hPos : Nat.blt 0 (n * 8) = true := by
    cases n with
    | zero => cases h
    | succ n => rw [Nat.succ_mul]; rfl
  have hLay : layoutOfTyV2 (.array (.int w false) k) =
      some ⟨n * 8, (intLayout w).alignLog2⟩ := by
    rw [← hSize]
    rfl
  rw [refValidInMem_ptr_eq m req _ p rfl] at hRef
  unfold refPtrBody at hRef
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
  have hIn : isInBounds alloc p.offsetBytes.toNat (n * 8) = true := by
    cases he : isInBounds alloc p.offsetBytes.toNat (n * 8) with
    | true => rfl
    | false => rw [hLive, he] at hBounds; cases hBounds
  have hInit : isSliceAllInit
      ((alloc.bytes.drop p.offsetBytes.toNat).take (n * 8)) = true := by
    rw [ite_bool_false (show tyContainsUnsafeCellOrAtomic
      (.array (.int w false) k) = false from rfl)] at hDec
    cases hd : decodeValV2 profileV2TargetEndian (.array (.int w false) k)
        ((alloc.bytes.drop p.offsetBytes.toNat).take (n * 8)) with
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
  · have hSmall : Nat.blt (n * 8) isizeMaxBytes = true := by
      unfold simdAdmitted at h
      dsimp only at h
      have hSmall' : n * 8 < Nat.pow 2 61 :=
        lt_of_blt_true (V2Memory.Internal.bool_and_right
          (V2Memory.Internal.bool_and_left (V2Memory.Internal.bool_and_left
            (V2Memory.Internal.bool_and_left h))))
      exact blt_true_of_lt (Nat.lt_trans hSmall' (by decide))
    rw [refValidInMem_slice_int_eq]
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

end Anneal.MirWp.Unaligned

end
