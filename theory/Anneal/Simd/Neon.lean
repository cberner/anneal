-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Core.BitVecMirBridge
public import Anneal.InitLemmas
public import Anneal.LeBytes
public import Anneal.MirWp.V2Memory.Unaligned
public import Anneal.XXH3.Neon

/-!
# Exact results of the NEON register operations

`Anneal.XXH3.Neon` states the two NEON kernels of `xxh3` on `BitVec` words.
Here, each register operation of those kernels runs through the trusted
`execCoreCallOp`, on every register value and in any memory, and returns the
value that the `BitVec` functions compute.

A 128-bit register is one `Pair` of words, lowest first. The `uint64x2_t` and
`uint8x16_t` views of the same register are `pair x` and `bytes x`. Every value
of those types has this form (`pair_of_valid`, `bytes_of_valid`). `half` is a
64-bit `uint32x2_t` register.

The results concern register values. Memory accesses are in
`Anneal.MirWp.V2Memory.Unaligned`, and the section on bytes gives the values
that its loads and stores exchange with these registers. Loop control and the
connection to a captured body are left to the callers.
-/

public section
namespace Anneal.Simd.Neon

open Trusted.MirAst Trusted.MirSemantics Anneal.Core Anneal.InitLemmas
open Anneal.XXH3.Neon

abbrev u8x16 : MirTy := .simd (.int .i8 false) 16 4
abbrev u64x2 : MirTy := .simd (.int .i64 false) 2 4
abbrev u32x2 : MirTy := .simd (.int .i32 false) 2 3

/-- A vector of unsigned lanes, lowest first. -/
@[expose] noncomputable def lanes (w : IntWidth)
    (xs : List (BitVec (8 * w.byteSize))) : Val :=
  .array (xs.map fun x => .scalar (bvToScalar w false x))

@[expose] noncomputable def pair (x : Pair) : Val := lanes .i64 [x.1, x.2]

@[expose] noncomputable def half (x : BitVec 32 × BitVec 32) : Val :=
  lanes .i32 [x.1, x.2]

/-- The little-endian bytes of both words, in increasing lane order. -/
@[expose] def pairBytes (x : Pair) : List (BitVec 8) :=
  LeBytes.toLeBytes 8 x.1 ++ LeBytes.toLeBytes 8 x.2

@[expose] noncomputable def bytes (x : Pair) : Val := lanes .i8 (pairBytes x)

/-! ## Checked register values -/

private theorem length_map {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_map f xs)

theorem lanes_valid {w : IntWidth} {n a : Nat}
    {xs : List (BitVec (8 * w.byteSize))}
    (h : simdAdmitted (.int w false) n a = true) (hLen : xs.length = n) :
    checkValV2 (lanes w xs) (.simd (.int w false) n a) = true := by
  have each : ∀ xs : List (BitVec (8 * w.byteSize)),
      checkValUniformV2 (checkSimdLaneVal (.int w false))
        (xs.map fun x => .scalar (bvToScalar w false x)) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (checkVal (.scalar (bvToScalar w false x)) (.int w false) &&
        checkValUniformV2 _ _) = true
      rw [checkVal_bvToScalar, ih]
      rfl
  dsimp only [lanes, checkValV2]
  rw [h, length_map, hLen, nat_beq_refl, each]
  rfl

theorem pair_valid (x : Pair) : checkValV2 (pair x) u64x2 = true :=
  lanes_valid (w := .i64) (n := 2) rfl rfl

theorem half_valid (x : BitVec 32 × BitVec 32) :
    checkValV2 (half x) u32x2 = true :=
  lanes_valid (w := .i32) (n := 2) rfl rfl

theorem bytes_valid (x : Pair) : checkValV2 (bytes x) u8x16 = true :=
  lanes_valid (w := .i8) (n := 16) rfl rfl

/-- Truncation to a lane keeps the low bits of the number. -/
private theorem truncate_eq (w : IntWidth) (n : Nat) :
    Val.scalar ⟨w, false, truncateBits w (BitVec.ofNat 128 n)⟩ =
      .scalar (bvToScalar w false (BitVec.ofNat _ n)) := by
  apply congrArg Val.scalar
  apply congrArg (ScalarVal.mk w false)
  apply MirWp.bitVec_eq_of_toNat_eq
  have hw : 8 * w.byteSize ≤ 128 := by cases w <;> decide
  rw [MirWp.toNat_truncateBits, toNat_bvZeroExtend_of_le hw]
  change Nat.mod (Nat.mod n (Nat.pow 2 128)) (MirWp.intWidthModulus w) =
    Nat.mod n (Nat.pow 2 (8 * w.byteSize))
  rw [nat_mod_mod_of_dvd (MirWp.intWidthModulus_dvd_pow_128 w),
    intWidthModulus_eq_pow_eight]

private theorem map_truncate (w : IntWidth) :
    ∀ xs : List (BitVec 128),
      xs.map (fun x => Val.scalar ⟨w, false, truncateBits w x⟩) =
        (xs.map fun x => BitVec.ofNat (8 * w.byteSize) x.toNat).map
          fun x => .scalar (bvToScalar w false x)
  | [] => rfl
  | x :: xs => by
    have hx := truncate_eq w x.toNat
    rw [ofNat_toNat_self x] at hx
    exact congr (congrArg List.cons hx) (map_truncate w xs)

/-- Every checked vector of unsigned lanes has the form `lanes`. -/
theorem lanes_of_valid {w : IntWidth} {n a : Nat} {v : Val}
    (h : checkValV2 v (.simd (.int w false) n a) = true) :
    ∃ xs : List (BitVec (8 * w.byteSize)), xs.length = n ∧ v = lanes w xs :=
  let ⟨xs, hLen, hv⟩ := MirWp.Unaligned.lanes_of_valid h
  ⟨xs.map fun x => BitVec.ofNat _ x.toNat, (length_map _ xs).trans hLen,
    hv.trans (congrArg Val.array (map_truncate w xs))⟩

theorem pair_of_valid {v : Val} (h : checkValV2 v u64x2 = true) :
    ∃ x : Pair, v = pair x :=
  match lanes_of_valid h with
  | ⟨[x, y], _, hv⟩ => ⟨(x, y), hv⟩

theorem half_of_valid {v : Val} (h : checkValV2 v u32x2 = true) :
    ∃ x : BitVec 32 × BitVec 32, v = half x :=
  match lanes_of_valid h with
  | ⟨[x, y], _, hv⟩ => ⟨(x, y), hv⟩

/-- Eight bytes determine a word, and no bit is lost. -/
private theorem word_bytes {bs : List (BitVec 8)} (h : bs.length = 8) :
    LeBytes.toLeBytes 8 (BitVec.ofNat 64 (LeBytes.fromLeBytes bs)) = bs := by
  have hLt := LeBytes.fromLeBytes_lt bs
  rw [h] at hLt
  have hNat : (BitVec.ofNat 64 (LeBytes.fromLeBytes bs)).toNat =
      LeBytes.fromLeBytes bs := Nat.mod_eq_of_lt hLt
  have hBack := LeBytes.toLeBytesAux_fromLeBytes bs
  unfold LeBytes.toLeBytes
  rw [hNat, ← hBack, hBack]
  exact (congrArg (fun n => LeBytes.toLeBytesAux n _) h).symm.trans hBack

theorem bytes_of_valid {v : Val} (h : checkValV2 v u8x16 = true) :
    ∃ x : Pair, v = bytes x :=
  match lanes_of_valid h with
  | ⟨[a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7],
      _, hv⟩ =>
    let a := [a0, a1, a2, a3, a4, a5, a6, a7]
    let b := [b0, b1, b2, b3, b4, b5, b6, b7]
    ⟨(BitVec.ofNat 64 (LeBytes.fromLeBytes a),
      BitVec.ofNat 64 (LeBytes.fromLeBytes b)), by
      rw [hv]
      unfold bytes pairBytes
      rw [word_bytes (bs := a) rfl, word_bytes (bs := b) rfl]
      rfl⟩

/-! ## Lane-wise operations shared with other targets -/

private theorem zip_lanes {w : IntWidth} (op : BinOp)
    (g : BitVec (8 * w.byteSize) → BitVec (8 * w.byteSize) →
      BitVec (8 * w.byteSize))
    (hg : ∀ x y, simdLaneBinOpV2 op w false (.scalar (bvToScalar w false x))
      (.scalar (bvToScalar w false y)) =
        .ok (.scalar (bvToScalar w false (g x y)))) :
    ∀ xs ys : List (BitVec (8 * w.byteSize)), xs.length = ys.length →
      simdZipLanesV2 (simdLaneBinOpV2 op w false)
          (xs.map fun x => .scalar (bvToScalar w false x))
          (ys.map fun y => .scalar (bvToScalar w false y)) =
        .ok ((List.zipWith g xs ys).map
          fun x => .scalar (bvToScalar w false x))
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    change (match simdLaneBinOpV2 op w false (.scalar (bvToScalar w false x))
        (.scalar (bvToScalar w false y)) with
      | .error k => Except.error k
      | .ok v =>
        match simdZipLanesV2 (simdLaneBinOpV2 op w false)
          (xs.map fun x => .scalar (bvToScalar w false x))
          (ys.map fun y => .scalar (bvToScalar w false y)) with
        | .error k => .error k
        | .ok vs => .ok (v :: vs)) = _
    rw [hg, zip_lanes op g hg xs ys (Nat.succ.inj h)]
    rfl

private theorem addLane (x y : BitVec 64) :
    simdLaneBinOpV2 .add .i64 false (.scalar (bvToScalar .i64 false x))
        (.scalar (bvToScalar .i64 false y)) =
      .ok (.scalar (bvToScalar .i64 false (x + y))) := by
  unfold simdLaneBinOpV2
  rw [evalBinOp_add_eq_add .i64 false x y]
  rfl

private theorem xorLane {w : IntWidth} (x y : BitVec (8 * w.byteSize)) :
    simdLaneBinOpV2 .bitXor w false (.scalar (bvToScalar w false x))
        (.scalar (bvToScalar w false y)) =
      .ok (.scalar (bvToScalar w false (BitVec.xor x y))) := by
  unfold simdLaneBinOpV2
  rw [evalBinOp_bitXor_eq_xor w false x y]
  rfl

-- The dispatcher checks both operands, then collects the lane results.
private theorem collect {b c : Bool} (hb : b = true) (hc : c = true)
    {r : Except FaultKind (List Val)} {vs : List Val} (hr : r = .ok vs) :
    (if false || !b || !c then Except.error FaultKind.unsupported
      else match r with
        | .error k => .error k
        | .ok vs => .ok (Val.array vs)) = .ok (Val.array vs) := by
  rw [hb, hc, hr]
  rfl

/-- `vaddq_u64` wraps in each word. -/
theorem add_eq (m : MemoryState) (x y : Pair) :
    execCoreCallOp m (.simdAdd u64x2) [(u64x2, pair x), (u64x2, pair y)]
      u64x2 = .ok (pair (x.1 + y.1, x.2 + y.2)) :=
  collect (pair_valid x) (pair_valid y)
    (zip_lanes (w := .i64) .add (fun x y : BitVec 64 => x + y) addLane
      [x.1, x.2] [y.1, y.2] rfl)

/-- `veorq_u64` on two words. -/
theorem xor_eq (m : MemoryState) (x y : Pair) :
    execCoreCallOp m (.simdXor u64x2) [(u64x2, pair x), (u64x2, pair y)]
      u64x2 = .ok (pair (BitVec.xor x.1 y.1, BitVec.xor x.2 y.2)) :=
  collect (pair_valid x) (pair_valid y)
    (zip_lanes (w := .i64) .bitXor BitVec.xor xorLane
      [x.1, x.2] [y.1, y.2] rfl)

/-- The byte lanes of a word that `xorBytes` computes. -/
private theorem bytes_xorBytes (x k : BitVec 64) :
    LeBytes.toLeBytes 8 (xorBytes x k) =
      List.zipWith BitVec.xor (LeBytes.toLeBytes 8 x)
        (LeBytes.toLeBytes 8 k) :=
  word_bytes rfl

/-- `veorq_u8` on the 16 bytes of two words. -/
theorem xorBytes_eq (m : MemoryState) (x k : Pair) :
    execCoreCallOp m (.simdXor u8x16) [(u8x16, bytes x), (u8x16, bytes k)]
      u8x16 = .ok (bytes (xorBytes x.1 k.1, xorBytes x.2 k.2)) := by
  have h : pairBytes (xorBytes x.1 k.1, xorBytes x.2 k.2) =
      List.zipWith BitVec.xor (pairBytes x) (pairBytes k) := by
    unfold pairBytes
    dsimp only
    rw [bytes_xorBytes, bytes_xorBytes]
    rfl
  unfold bytes
  rw [h]
  exact collect (bytes_valid x) (bytes_valid k)
    (zip_lanes (w := .i8) .bitXor BitVec.xor xorLane
      (pairBytes x) (pairBytes k) rfl)

-- The guard of an operation whose static checks have been computed.
private theorem guarded {b : Bool} (h : b = true) {r : Except FaultKind Val} :
    (if !b then .error .unsupported else r) = r := by
  rw [h]
  rfl

/-- `vdup_n_u32` copies one word to both lanes. -/
theorem splat_eq (m : MemoryState) (x : BitVec 32) :
    execCoreCallOp m (.simdSplat u32x2)
      [(.int .i32 false, .scalar (bvToScalar .i32 false x))] u32x2 =
        .ok (half (x, x)) :=
  guarded (checkVal_bvToScalar .i32 false x)

/-! ## NEON register operations -/

private theorem lane_eq (w : IntWidth) (n : Nat) :
    neonLaneV2 w n = .scalar (bvToScalar w false (BitVec.ofNat _ n)) :=
  truncate_eq w n

private theorem bits_eq (w : IntWidth) (x : BitVec (8 * w.byteSize)) :
    (bvToScalar w false x).bits.toNat = x.toNat :=
  toNat_bvZeroExtend_of_le (by cases w <;> decide) x

private theorem map_eq (w : IntWidth) (f : Nat → Nat)
    (x y : BitVec (8 * IntWidth.i64.byteSize)) :
    neonMapV2 w f [.scalar (bvToScalar .i64 false x),
        .scalar (bvToScalar .i64 false y)] =
      .ok (lanes w [BitVec.ofNat _ (f x.toNat),
        BitVec.ofNat _ (f y.toNat)]) := by
  dsimp only [neonMapV2]
  rw [lane_eq, lane_eq, bits_eq, bits_eq]
  rfl

private theorem checked {v : Val} {ty : MirTy}
    (h : checkValV2 v ty = true) : (checkValV2 v ty && true) = true := by
  rw [h]
  rfl

/-- `vmovn_u64` keeps the low half of each word. -/
theorem movn_eq (m : MemoryState) (x : Pair) :
    execCoreCallOp m .neonMovnU64 [(u64x2, pair x)] u32x2 =
      .ok (half (narrow x.1, narrow x.2)) :=
  (guarded (checked (pair_valid x))).trans (map_eq .i32 (fun n => n) x.1 x.2)

private theorem admit_or {b c : Bool} (hb : b = true) (hc : c = true)
    {r : Except FaultKind Val} :
    (if !b || !c then .error .unsupported else r) = r := by
  rw [hb, hc]
  rfl

private theorem shiftRight_eq (x : BitVec 64) (imm : Nat) :
    BitVec.ofNat 64 (Nat.shiftRight x.toNat imm) = BitVec.ushr x imm := by
  apply MirWp.bitVec_eq_of_toNat_eq
  rw [BitVec.toNat_ushr]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le x.toNat imm) x.isLt)

/-- `vshrn_n_u64::<32>` keeps the high half of each word. -/
theorem shrn_eq (m : MemoryState) (x : Pair) :
    execCoreCallOp m (.neonShrnU64 32) [(u64x2, pair x)] u32x2 =
      .ok (half (shiftNarrow x.1, shiftNarrow x.2)) := by
  have h (x : BitVec 64) : shiftNarrow x =
      BitVec.ofNat 32 (Nat.shiftRight x.toNat 32) :=
    congrArg (BitVec.ofNat 32) (BitVec.toNat_ushr x 32)
  rw [h, h]
  exact (admit_or (checked (pair_valid x)) rfl).trans
    (map_eq .i32 (fun n => Nat.shiftRight n 32) x.1 x.2)

/-- `vshrq_n_u64` with any admitted count. -/
theorem shr_eq (m : MemoryState) {imm : Nat}
    (h : (Nat.ble 1 imm && Nat.ble imm 64) = true) (x : Pair) :
    execCoreCallOp m (.neonShrU64 imm) [(u64x2, pair x)] u64x2 =
      .ok (pair (BitVec.ushr x.1 imm, BitVec.ushr x.2 imm)) := by
  rw [← shiftRight_eq, ← shiftRight_eq]
  exact (admit_or (checked (pair_valid x)) h).trans
    (map_eq .i64 (fun n => Nat.shiftRight n imm) x.1 x.2)

/-- `vshlq_n_u64` with any admitted count. Overflow is discarded. -/
theorem shl_eq (m : MemoryState) {imm : Nat} (h : Nat.ble imm 63 = true)
    (x : Pair) :
    execCoreCallOp m (.neonShlU64 imm) [(u64x2, pair x)] u64x2 =
      .ok (pair (BitVec.shl x.1 imm, BitVec.shl x.2 imm)) :=
  (admit_or (checked (pair_valid x)) h).trans
    (map_eq .i64 (fun n => Nat.shiftLeft n imm) x.1 x.2)

private theorem checked_two {v : Val} {ty : MirTy} {b : Bool}
    (h : checkValV2 v ty = true) (hb : b = true) :
    (checkValV2 v ty && b) = true := by
  rw [h, hb]
  rfl

/-- `vextq_u64::<1>` is `extract1`. -/
theorem ext_eq (m : MemoryState) (x y : Pair) :
    execCoreCallOp m (.neonExtU64 1) [(u64x2, pair x), (u64x2, pair y)]
      u64x2 = .ok (pair (extract1 x y)) :=
  guarded (checked_two (pair_valid x) (checked (pair_valid y)))

private theorem mul_lane (x y : BitVec (8 * IntWidth.i32.byteSize)) :
    neonLaneV2 .i64 ((bvToScalar .i32 false x).bits.toNat *
        (bvToScalar .i32 false y).bits.toNat) =
      .scalar (bvToScalar .i64 false (mulLong x y)) := by
  rw [lane_eq, bits_eq, bits_eq]
  rfl

/-- `vmull_u32` keeps the full product of each lane. -/
theorem mull_eq (m : MemoryState) (x y : BitVec 32 × BitVec 32) :
    execCoreCallOp m .neonMullU32 [(u32x2, half x), (u32x2, half y)] u64x2 =
      .ok (pair (mulLong x.1 y.1, mulLong x.2 y.2)) := by
  refine (guarded (checked_two (half_valid x) (checked (half_valid y)))).trans ?_
  exact congrArg (fun vs => Except.ok (Val.array vs))
    (congr (congrArg List.cons (mul_lane x.1 y.1))
      (congrArg (fun v => [v]) (mul_lane x.2 y.2)))

private theorem mla_lane (a : BitVec (8 * IntWidth.i64.byteSize))
    (x y : BitVec (8 * IntWidth.i32.byteSize)) :
    neonLaneV2 .i64 ((bvToScalar .i64 false a).bits.toNat +
        (bvToScalar .i32 false x).bits.toNat *
          (bvToScalar .i32 false y).bits.toNat) =
      .scalar (bvToScalar .i64 false (mulAddLong a x y)) := by
  rw [lane_eq, bits_eq, bits_eq, bits_eq]
  refine congrArg (fun x => Val.scalar (bvToScalar .i64 false x)) ?_
  apply MirWp.bitVec_eq_of_toNat_eq
  exact (nat_add_mod_mod _ _ _).symm

/-- `vmlal_u32` adds the full product of each lane and wraps. -/
theorem mlal_eq (m : MemoryState) (a : Pair) (x y : BitVec 32 × BitVec 32) :
    execCoreCallOp m .neonMlalU32
      [(u64x2, pair a), (u32x2, half x), (u32x2, half y)] u64x2 =
        .ok (pair (mulAddLong a.1 x.1 y.1, mulAddLong a.2 x.2 y.2)) := by
  refine (guarded (checked_two (pair_valid a)
    (checked_two (half_valid x) (checked (half_valid y))))).trans ?_
  exact congrArg (fun vs => Except.ok (Val.array vs))
    (congr (congrArg List.cons (mla_lane a.1 x.1 y.1))
      (congrArg (fun v => [v]) (mla_lane a.2 x.2 y.2)))

/-- A block handles two pairs at once. Unzip groups the two even lanes of
each input in one vector and the two odd lanes in another. Multiply-add on
their low and high halves therefore updates the two independent accumulators
in the same order as four scalar products. -/
theorem block_lanes_eq (m : MemoryState) (x y : Pair)
    (a b c d e f g h : BitVec 32) :
    let run := execCoreCallOp m
    let v := MirTy.simd (.int .i32 false) 4 4
    let args := [(v, lanes .i32 [a, b, c, d]), (v, lanes .i32 [e, f, g, h])]
    let lo := (v, lanes .i32 [a, c, e, g])
    let hi := (v, lanes .i32 [b, d, f, h])
    run .neonUzp1U32 args v = .ok lo.2 ∧
    run .neonUzp2U32 args v = .ok hi.2 ∧
    run .neonGetLowU32 [lo] u32x2 = .ok (half (a, c)) ∧
    run .neonGetLowU32 [hi] u32x2 = .ok (half (b, d)) ∧
    run .neonMlalU32 [(u64x2, pair x), (u32x2, half (a, c)),
        (u32x2, half (b, d))] u64x2 =
      .ok (pair (mulAddLong x.1 a b, mulAddLong x.2 c d)) ∧
    run .neonMlalHighU32 [(u64x2, pair y), lo, hi] u64x2 =
      .ok (pair (mulAddLong y.1 e f, mulAddLong y.2 g h)) := by
  have valid (i j k l : BitVec 32) :
      checkValV2 (lanes .i32 [i, j, k, l]) (.simd (.int .i32 false) 4 4) = true :=
    lanes_valid (w := .i32) (n := 4) rfl rfl
  have both := checked_two (valid a b c d) (checked (valid e f g h))
  have low := valid a c e g
  have high := valid b d f h
  refine ⟨guarded both, guarded both, guarded (checked low), guarded (checked high),
    mlal_eq m x (a, c) (b, d), ?_⟩
  refine (guarded (checked_two (pair_valid y)
    (checked_two low (checked high)))).trans ?_
  exact congrArg (fun vs => Except.ok (Val.array vs))
    (congr (congrArg List.cons (mla_lane y.1 e f))
      (congrArg (fun v => [v]) (mla_lane y.2 g h)))

/-! ## Bytes in memory

`vreinterpretq_u64_u8` reads the 16 bytes of a register as two little-endian
words. The loads and the store of the helpers use the same order.
-/

/-- The two little-endian words in 16 bytes. -/
@[expose] noncomputable def pairAt (bs : List UInt8) : Pair :=
  (BitVec.ofNat 64 (decodeUInt .little (bs.take 8)),
    BitVec.ofNat 64 (decodeUInt .little ((bs.drop 8).take 8)))

/-- The bytes of a register, as a store writes them. -/
@[expose] noncomputable def stored (x : Pair) : List UInt8 :=
  MirWp.Unaligned.pack [x.1, x.2]

theorem stored_eq (x : Pair) :
    stored x = (pairBytes x).map UInt8.ofBitVec := by
  unfold stored MirWp.Unaligned.pack
  rw [MirWp.LeBytesBridge.encodeUInt_little_eq_toLeBytes 8 x.1]
  unfold MirWp.Unaligned.pack
  rw [MirWp.LeBytesBridge.encodeUInt_little_eq_toLeBytes 8 x.2]
  rfl

private theorem word_at (x : BitVec 64) :
    BitVec.ofNat 64 (decodeUInt .little
      ((LeBytes.toLeBytes 8 x).map UInt8.ofBitVec)) = x := by
  rw [MirWp.LeBytesBridge.decodeUInt_little_eq_fromLeBytes]
  change BitVec.ofNat 64 (LeBytes.fromLeBytes (LeBytes.toLeBytes 8 x)) = x
  rw [LeBytes.fromLeBytes_toLeBytes 8 x]
  exact ofNat_toNat_self x

/-- Loading the bytes that a store wrote returns the stored register. -/
theorem pairAt_stored (x : Pair) : pairAt (stored x) = x := by
  rw [stored_eq]
  exact congr (congrArg Prod.mk (word_at x.1)) (word_at x.2)

/-- `store_u64s_neon` writes `stored x`: the two forms of its vector agree. -/
theorem pair_eq_vectorOf (x : Pair) :
    pair x = MirWp.Unaligned.vectorOf false [x.1, x.2] := rfl

/-- The result of `load_u64s_neon`. -/
theorem load_words {bs : List UInt8} (h : bs.length = 16) :
    .array (MirWp.Unaligned.integers .i64 false 2 bs) = pair (pairAt bs) := by
  rw [MirWp.Unaligned.integers_words false 2 h]
  rfl

private theorem bytes_pairAt {bs : List UInt8} (h : bs.length = 16) :
    pairBytes (pairAt bs) = bs.map UInt8.toBitVec := by
  unfold pairBytes pairAt
  dsimp only
  rw [MirWp.LeBytesBridge.decodeUInt_little_eq_fromLeBytes,
    MirWp.LeBytesBridge.decodeUInt_little_eq_fromLeBytes]
  exact match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7], _ => by
    rw [word_bytes rfl, word_bytes rfl]
    rfl

private theorem map_bytes : ∀ bs : List UInt8,
    bs.map (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) =
      (bs.map UInt8.toBitVec).map
        (fun x => .scalar (bvToScalar .i8 false x))
  | [] => rfl
  | _ :: bs => congrArg (List.cons _) (map_bytes bs)

/-- The result of `load_bytes_neon`. -/
theorem load_bytes {bs : List UInt8} (h : bs.length = 16) :
    .array (MirWp.Unaligned.integers .i8 false 16 bs) = bytes (pairAt bs) := by
  have hv := MirWp.Unaligned.integers_bytes false bs
  rw [h, map_bytes] at hv
  unfold bytes
  rw [hv, bytes_pairAt h]
  rfl

private theorem encode_byte (b : BitVec (8 * IntWidth.i8.byteSize)) :
    encodeSimdLaneV2 .little (.int .i8 false)
        (.scalar (bvToScalar .i8 false b)) =
      .ok [.init (UInt8.ofBitVec b) none] := by
  change (if checkVal (.scalar (bvToScalar .i8 false b)) (.int .i8 false) then
    Except.ok (MirWp.Unaligned.plain (encodeUInt .little 1
      (bvToScalar .i8 false b).bits.toNat)) else _) = _
  rw [checkVal_bvToScalar .i8 false b, bits_eq .i8 b]
  exact congrArg (fun bs => Except.ok (MirWp.Unaligned.plain bs))
    ((MirWp.LeBytesBridge.encodeUInt_little_eq_toLeBytes 1 b).trans
      (congrArg (fun b => [UInt8.ofBitVec b]) (ofNat_toNat_self b)))

private theorem encode_bytes :
    ∀ xs : List (BitVec (8 * IntWidth.i8.byteSize)),
      encodeValListWith (encodeSimdLaneV2 .little (.int .i8 false))
          (xs.map fun x => .scalar (bvToScalar .i8 false x)) =
        .ok (MirWp.Unaligned.plain (xs.map UInt8.ofBitVec))
  | [] => rfl
  | x :: xs => by
    unfold List.map encodeValListWith
    rw [encode_byte, encode_bytes xs]
    rfl

/-- `vreinterpretq_u64_u8` keeps the register. -/
theorem reinterpret_eq (m : MemoryState) (x : Pair) :
    execCoreCallOp m .neonReinterpretU64U8 [(u8x16, bytes x)] u64x2 =
      .ok (pair x) := by
  have hEnc : encodeValV2 .little u8x16 (bytes x) =
      .ok (MirWp.Unaligned.plain (stored x)) := by
    rw [stored_eq]
    change (if !checkValV2 (bytes x) u8x16 then
      Except.error FaultKind.unsupported
      else encodeValListWith (encodeSimdLaneV2 .little (.int .i8 false))
        ((pairBytes x).map fun x => .scalar (bvToScalar .i8 false x))) = _
    rw [bytes_valid]
    exact encode_bytes (pairBytes x)
  have hInit : initBytes? (MirWp.Unaligned.plain (stored x)) =
      some (stored x) := by
    rw [stored_eq]
    rfl
  have hLen : (stored x).length = 16 := by
    rw [stored_eq]
    rfl
  have hDec := (MirWp.Unaligned.decode_simd (w := .i64) (s := false) (n := 2)
    (a := 4) rfl hInit hLen).1
  rw [load_words hLen, pairAt_stored] at hDec
  refine (guarded (checked (bytes_valid x))).trans ?_
  change (match encodeValV2 .little u8x16 (bytes x) with
    | .error k => .error k
    | .ok bs => match decodeValV2 .little u64x2 bs with
      | .ok (some r) => .ok r
      | .ok none => .error .undefined
      | .error k => .error k) = Except.ok (pair x)
  rw [hEnc]
  dsimp only
  rw [hDec]

/-! ## The two kernels

The register operations of one 16-byte round, in the order of the captured
bodies. The arguments are the loaded registers, and the result is the stored
one. Every operation succeeds, for all register values.
-/

private theorem bind_ok {r : Except FaultKind Val} {v : Val}
    (h : r = .ok v) (f : Val → Except FaultKind Val) : r.bind f = f v := by
  rw [h]
  rfl

/-- One round of `accumulate_stripe_neon`. -/
@[expose] noncomputable def accumulate (m : MemoryState)
    (acc data secret : Val) : Except FaultKind Val :=
  (execCoreCallOp m .neonReinterpretU64U8 [(u8x16, data)] u64x2).bind fun x =>
  (execCoreCallOp m (.neonExtU64 1) [(u64x2, x), (u64x2, x)] u64x2).bind
    fun shuffled =>
  (execCoreCallOp m (.simdAdd u64x2) [(u64x2, acc), (u64x2, shuffled)]
    u64x2).bind fun sum =>
  (execCoreCallOp m (.simdXor u8x16) [(u8x16, data), (u8x16, secret)]
    u8x16).bind fun mixed =>
  (execCoreCallOp m .neonReinterpretU64U8 [(u8x16, mixed)] u64x2).bind fun z =>
  (execCoreCallOp m .neonMovnU64 [(u64x2, z)] u32x2).bind fun low =>
  (execCoreCallOp m (.neonShrnU64 32) [(u64x2, z)] u32x2).bind fun high =>
  execCoreCallOp m .neonMlalU32 [(u64x2, sum), (u32x2, low), (u32x2, high)]
    u64x2

theorem accumulate_eq (m : MemoryState) (a x k : Pair) :
    accumulate m (pair a) (bytes x) (bytes k) =
      .ok (pair (accumulatePair a x k)) := by
  unfold accumulate
  refine (bind_ok (reinterpret_eq m x) _).trans ?_
  refine (bind_ok (ext_eq m x x) _).trans ?_
  refine (bind_ok (add_eq m a _) _).trans ?_
  refine (bind_ok (xorBytes_eq m x k) _).trans ?_
  refine (bind_ok (reinterpret_eq m _) _).trans ?_
  refine (bind_ok (movn_eq m _) _).trans ?_
  refine (bind_ok (shrn_eq m _) _).trans ?_
  exact mlal_eq m _ _ _

/-- One round of `scramble_accumulators_neon`. -/
@[expose] noncomputable def scramble (m : MemoryState)
    (acc secret : Val) : Except FaultKind Val :=
  (execCoreCallOp m (.simdSplat u32x2)
    [(.int .i32 false, .scalar (bvToScalar .i32 false prime))] u32x2).bind
    fun primes =>
  (execCoreCallOp m (.neonShrU64 47) [(u64x2, acc)] u64x2).bind fun shifted =>
  (execCoreCallOp m (.simdXor u64x2) [(u64x2, acc), (u64x2, shifted)]
    u64x2).bind fun mixed =>
  (execCoreCallOp m .neonReinterpretU64U8 [(u8x16, secret)] u64x2).bind
    fun key =>
  (execCoreCallOp m (.simdXor u64x2) [(u64x2, mixed), (u64x2, key)]
    u64x2).bind fun z =>
  (execCoreCallOp m .neonMovnU64 [(u64x2, z)] u32x2).bind fun low =>
  (execCoreCallOp m (.neonShrnU64 32) [(u64x2, z)] u32x2).bind fun high =>
  (execCoreCallOp m .neonMullU32 [(u32x2, high), (u32x2, primes)] u64x2).bind
    fun product =>
  (execCoreCallOp m (.neonShlU64 32) [(u64x2, product)] u64x2).bind fun top =>
  execCoreCallOp m .neonMlalU32 [(u64x2, top), (u32x2, low), (u32x2, primes)]
    u64x2

theorem scramble_eq (m : MemoryState) (a k : Pair) :
    scramble m (pair a) (bytes k) = .ok (pair (scramblePair a k)) := by
  unfold scramble
  refine (bind_ok (splat_eq m prime) _).trans ?_
  refine (bind_ok (shr_eq m rfl a) _).trans ?_
  refine (bind_ok (xor_eq m a _) _).trans ?_
  refine (bind_ok (reinterpret_eq m k) _).trans ?_
  refine (bind_ok (xor_eq m _ k) _).trans ?_
  refine (bind_ok (movn_eq m _) _).trans ?_
  refine (bind_ok (shrn_eq m _) _).trans ?_
  refine (bind_ok (mull_eq m _ _) _).trans ?_
  refine (bind_ok (shl_eq m rfl _) _).trans ?_
  exact mlal_eq m _ _ _

end Anneal.Simd.Neon
end
