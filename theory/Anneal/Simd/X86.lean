-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Simd.Layout
public import Anneal.Core.BitVecMirBridge
public import Anneal.NatBitwise

/-!
# Integer x86 register kernels

One block is 4 i64 lanes for AVX2 and 8 for AVX512F. The proofs use
`execCoreCallOp` on arbitrary 64-bit patterns, including values with the
sign bit set. A successful kernel returns another vector satisfying the
same invariant. These results concern the arithmetic inside a single
iteration. Caller target features, memory, loop control and the connection
to a captured MIR body are separate obligations.
-/

public section
namespace Anneal.Simd.X86

open Trusted.MirAst Trusted.MirSemantics Anneal.Core

@[expose] noncomputable def lane (x : BitVec 64) : Val :=
  .scalar (bvToScalar .i64 true x)

theorem laneBits (x : BitVec 64) :
    (bvToScalar .i64 true x).bits.toNat = x.toNat :=
  toNat_bvZeroExtend_of_le (by decide : 64 ≤ 128) x

@[expose] def vectorTy (wide : Bool) : MirTy :=
  if wide then m512iTy else m256iTy

@[expose] def width (wide : Bool) : Nat := if wide then 8 else 4

@[expose] noncomputable def pack (xs : List (BitVec 64)) : Val := .array (xs.map lane)

private theorem allLanes :
    ∀ xs : List (BitVec 64),
      checkValUniformV2 (checkSimdLaneVal (.int .i64 true)) (xs.map lane) = true
  | [] => rfl
  | x :: xs => by
    change (checkVal (.scalar (bvToScalar .i64 true x)) (.int .i64 true) &&
      checkValUniformV2 (checkSimdLaneVal (.int .i64 true)) (xs.map lane)) = true
    rw [checkVal_bvToScalar .i64 true x, allLanes xs]
    rfl

private theorem mappedLength {α : Type} (f : BitVec 64 → α) :
    ∀ xs : List (BitVec 64), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (mappedLength f xs)

theorem packValid {wide : Bool} {xs : List (BitVec 64)}
    (h : xs.length = width wide) :
    checkValV2 (pack xs) (vectorTy wide) = true := by
  have h' : (true && Nat.beq (xs.map lane).length (width wide) &&
      checkValUniformV2 (checkSimdLaneVal (.int .i64 true)) (xs.map lane)) = true := by
    rw [mappedLength, h, Anneal.InitLemmas.nat_beq_refl, allLanes]
    rfl
  cases wide <;> exact h'

def Vector (wide : Bool) (v : Val) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = width wide ∧ v = pack xs

/-- The dispatcher pairs corresponding lanes. Establish the exact result
and its length together so the safety proofs need no separate induction. -/
private theorem zipExact (f : Val → Val → Except FaultKind Val)
    (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ x y, f (lane x) (lane y) = .ok (lane (g x y))) :
    ∀ xs ys : List (BitVec 64), xs.length = ys.length →
      (List.zipWith g xs ys).length = xs.length ∧
      simdZipLanesV2 f (xs.map lane) (ys.map lane) =
        .ok ((List.zipWith g xs ys).map lane)
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    let ⟨hl, hv⟩ := zipExact f g hf xs ys (Nat.succ.inj h)
    refine ⟨congrArg Nat.succ hl, ?_⟩
    change simdZipLanesV2 f (lane x :: xs.map lane) (lane y :: ys.map lane) = _
    rw [simdZipLanesV2, hf]
    dsimp only
    rw [hv]
    rfl

private theorem addLane (x y : BitVec 64) :
    simdLaneBinOpV2 .add .i64 true (lane x) (lane y) = .ok (lane (x + y)) := by
  unfold simdLaneBinOpV2 lane
  rw [evalBinOp_add_eq_add .i64 true x y]
  rfl

private theorem xorLane (x y : BitVec 64) :
    simdLaneBinOpV2 .bitXor .i64 true (lane x) (lane y) =
      .ok (lane (Anneal.BitVec.xor x y)) := by
  unfold simdLaneBinOpV2 lane
  rw [evalBinOp_bitXor_eq_xor .i64 true x y]
  rfl

/-- Every operand can be an arbitrary packed vector of the selected width.
The resulting vector has the same width and can feed the next instruction. -/
def Returns (b : Bool) (result : Except FaultKind Val) : Prop :=
  ∃ v, result = .ok v ∧ Vector b v

@[expose] noncomputable def binary (b : Bool) (op : CoreCallOp)
    (a c : Val) : Except FaultKind Val :=
  execCoreCallOp MemoryState.empty op [(vectorTy b, a), (vectorTy b, c)] (vectorTy b)

private theorem lanewise {b : Bool} (op : BinOp)
    (hcmp : simdBinOpIsComparison op = false)
    (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ x y, simdLaneBinOpV2 op .i64 true (lane x) (lane y) = .ok (lane (g x y)))
    {xs ys : List (BitVec 64)} (hx : xs.length = width b) (hy : ys.length = width b) :
    (List.zipWith g xs ys).length = width b ∧
    execSimdLanewiseV2 op (vectorTy b)
      [(vectorTy b, pack xs), (vectorTy b, pack ys)] (vectorTy b) =
        .ok (pack (List.zipWith g xs ys)) := by
  let ⟨hl, hz⟩ := zipExact _ g hf xs ys (hx.trans hy.symm)
  refine ⟨hl.trans hx, ?_⟩
  have h :
      (if false || !checkValV2 (pack xs) (vectorTy b) ||
          !checkValV2 (pack ys) (vectorTy b) then
        Except.error FaultKind.unsupported
      else
        match simdZipLanesV2 (simdLaneBinOpV2 op .i64 true)
            (xs.map lane) (ys.map lane) with
        | .error k => .error k
        | .ok vs => .ok (Val.array vs)) = Except.ok (pack (List.zipWith g xs ys)) := by
    rw [packValid hx, packValid hy, hz]
    rfl
  cases b with
  | false =>
    change execSimdLanewiseV2 op m256iTy
      [(m256iTy, pack xs), (m256iTy, pack ys)] m256iTy = _
    dsimp only [execSimdLanewiseV2, pack, m256iTy]
    rw [hcmp]
    exact h
  | true =>
    change execSimdLanewiseV2 op m512iTy
      [(m512iTy, pack xs), (m512iTy, pack ys)] m512iTy = _
    dsimp only [execSimdLanewiseV2, pack, m512iTy]
    rw [hcmp]
    exact h

theorem addPacked (b : Bool) (xs ys : List (BitVec 64))
    (hx : xs.length = width b) (hy : ys.length = width b) :
    binary b (.simdAdd (vectorTy b)) (pack xs) (pack ys) =
      .ok (pack (List.zipWith (fun x y => x + y) xs ys)) :=
  (lanewise .add rfl (fun x y => x + y) addLane hx hy).2

theorem xorPacked (b : Bool) (xs ys : List (BitVec 64))
    (hx : xs.length = width b) (hy : ys.length = width b) :
    binary b (.simdXor (vectorTy b)) (pack xs) (pack ys) =
      .ok (pack (List.zipWith Anneal.BitVec.xor xs ys)) :=
  (lanewise .bitXor rfl Anneal.BitVec.xor xorLane hx hy).2

private theorem returnsZip {b : Bool} (op : CoreCallOp)
    (g : BitVec 64 → BitVec 64 → BitVec 64)
    (h : ∀ xs ys : List (BitVec 64), xs.length = width b → ys.length = width b →
      (List.zipWith g xs ys).length = width b ∧
        binary b op (pack xs) (pack ys) = .ok (pack (List.zipWith g xs ys)))
    {a c : Val} (ha : Vector b a) (hc : Vector b c) : Returns b (binary b op a c) := by
  let ⟨xs, hx, ha'⟩ := ha
  subst a
  let ⟨ys, hy, hc'⟩ := hc
  subst c
  let ⟨hl, hz⟩ := h xs ys hx hy
  exact ⟨_, hz, _, hl, rfl⟩

theorem add {b : Bool} {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (binary b (.simdAdd (vectorTy b)) a c) :=
  returnsZip _ (fun x y => x + y)
    (fun _ _ => lanewise .add rfl (fun x y => x + y) addLane) ha hc

theorem xor {b : Bool} {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (binary b (.simdXor (vectorTy b)) a c) :=
  returnsZip _ Anneal.BitVec.xor
    (fun _ _ => lanewise .bitXor rfl Anneal.BitVec.xor xorLane) ha hc

private theorem x86Lane_is_lane (n : Nat) :
    x86Lane n = lane (BitVec.ofNat 64 n) := rfl

/-- Logical shifts zero the entire lane for counts at least 64. -/
@[expose] def shifted (left : Bool) (imm : Nat) (x : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (if Nat.ble 64 imm then 0
    else if left then Nat.shiftLeft x.toNat imm else Nat.shiftRight x.toNat imm)

theorem shiftExact (left : Bool) (imm : Nat) :
    ∀ xs : List (BitVec 64), x86Shift left imm (xs.map lane) =
      .ok ((xs.map (shifted left imm)).map lane)
  | [] => rfl
  | x :: xs => by
    change x86Shift left imm (.scalar (bvToScalar .i64 true x) :: xs.map lane) = _
    rw [x86Shift, shiftExact left imm xs]
    dsimp only
    rw [laneBits x]
    rfl

private theorem shufflePreserves (imm : Nat) :
    ∀ (n : Nat) (xs : List (BitVec 64)), xs.length = 2 * n →
      ∃ ys : List (BitVec 64), ys.length = xs.length ∧
        x86Shuffle imm (xs.map lane) = .ok (ys.map lane)
  | 0, [], _ => ⟨[], rfl, rfl⟩
  | 0, _ :: _, h => by cases h
  | _ + 1, [], h => by cases h
  | _ + 1, [_], h => by cases h
  | n + 1, x :: y :: xs, h => by
    let ⟨ys, hl, hy⟩ := shufflePreserves imm n xs (Nat.succ.inj (Nat.succ.inj h))
    change ∃ ys : List (BitVec 64), ys.length = (x :: y :: xs).length ∧
      x86Shuffle imm (Val.scalar (bvToScalar .i64 true x) ::
        Val.scalar (bvToScalar .i64 true y) :: xs.map lane) = .ok (ys.map lane)
    rw [x86Shuffle, hy]
    dsimp only
    rw [x86Lane_is_lane, x86Lane_is_lane]
    exact ⟨_ :: _ :: ys, congrArg Nat.succ (congrArg Nat.succ hl), rfl⟩

private noncomputable def mulLane (a b : Val) : Except FaultKind Val :=
  match a, b with
  | Val.scalar x, Val.scalar y =>
    Except.ok (x86Lane (Nat.land x.bits.toNat 4294967295 *
      Nat.land y.bits.toNat 4294967295))
  | _, _ => .error FaultKind.unsupported

/-- Only the low dword of each input participates in the unsigned product. -/
@[expose] def mulLow (x y : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.mod x.toNat (Nat.pow 2 32) * Nat.mod y.toNat (Nat.pow 2 32))

private theorem mulLane_ok (x y : BitVec 64) :
    mulLane (lane x) (lane y) = .ok (lane (mulLow x y)) := by
  unfold mulLane lane
  dsimp only
  rw [laneBits, laneBits]
  unfold mulLow
  rw [← Anneal.NatBitwise.land_two_pow_sub_one_eq_mod,
    ← Anneal.NatBitwise.land_two_pow_sub_one_eq_mod]
  rfl

private theorem mulExact (b : Bool) (xs ys : List (BitVec 64))
    (hx : xs.length = width b) (hy : ys.length = width b) :
    (List.zipWith mulLow xs ys).length = width b ∧
    binary b (.x86MulEpu32 (vectorTy b)) (pack xs) (pack ys) =
      .ok (pack (List.zipWith mulLow xs ys)) := by
  let ⟨hl, hz⟩ := zipExact _ mulLow mulLane_ok xs ys (hx.trans hy.symm)
  refine ⟨hl.trans hx, ?_⟩
  have h :
      (if false || !(checkValV2 (pack xs) (vectorTy b) &&
          (checkValV2 (pack ys) (vectorTy b) && true)) then
        Except.error FaultKind.unsupported
      else
        match simdZipLanesV2 mulLane (xs.map lane) (ys.map lane) with
        | .ok vs => .ok (Val.array vs)
        | .error k => .error k) = Except.ok (pack (List.zipWith mulLow xs ys)) := by
    rw [packValid hx, packValid hy, hz]
    rfl
  cases b <;> exact h

theorem mulPacked (b : Bool) (xs ys : List (BitVec 64))
    (hx : xs.length = width b) (hy : ys.length = width b) :
    binary b (.x86MulEpu32 (vectorTy b)) (pack xs) (pack ys) =
      .ok (pack (List.zipWith mulLow xs ys)) :=
  (mulExact b xs ys hx hy).2

theorem mul {b : Bool} {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (binary b (.x86MulEpu32 (vectorTy b)) a c) :=
  returnsZip _ mulLow (mulExact b) ha hc

inductive ImmediateOp where
  | shuffle
  | right
  | left

@[expose] noncomputable def unary (b : Bool) (op : ImmediateOp)
    (imm : Nat) (a : Val) : Except FaultKind Val :=
  let ty := vectorTy b
  let instr := match op with
    | .shuffle => CoreCallOp.x86ShuffleEpi32 ty imm
    | .right => .x86SrliEpi64 ty imm
    | .left => .x86SlliEpi64 ty imm
  execCoreCallOp MemoryState.empty instr [(ty, a)] ty

@[expose] noncomputable def evalImmediate (op : ImmediateOp) (imm : Nat) :
    List Val → Except FaultKind (List Val) :=
  match op with
  | .shuffle => x86Shuffle imm
  | .right => x86Shift false imm
  | .left => x86Shift true imm

/-- Lift the lane computation into the typed call, checking the vector
width and the immediate bound at the same time. -/
theorem unaryPacked (b : Bool) (op : ImmediateOp) (imm : Nat)
    (xs ys : List (BitVec 64)) (hx : xs.length = width b)
    (hi : Nat.blt imm 256 = true)
    (hy : evalImmediate op imm (xs.map lane) = .ok (ys.map lane)) :
    unary b op imm (pack xs) = .ok (pack ys) := by
  have h :
      (if false || !(checkValV2 (pack xs) (vectorTy b) && true) then
        Except.error FaultKind.unsupported
      else if false || !Nat.blt imm 256 then
        .error FaultKind.unsupported
      else
        match evalImmediate op imm (xs.map lane) with
        | .ok vs => .ok (Val.array vs)
        | .error k => .error k) = Except.ok (pack ys) := by
    rw [packValid hx, hi, hy]
    rfl
  cases b <;> cases op <;> exact h

theorem immediate {b : Bool} {a : Val} (op : ImmediateOp) (imm : Nat)
    (hi : Nat.blt imm 256 = true) (ha : Vector b a) :
    Returns b (unary b op imm a) := by
  let ⟨xs, hx, ha'⟩ := ha
  subst a
  have he : ∃ ys : List (BitVec 64), ys.length = xs.length ∧
      evalImmediate op imm (xs.map lane) = .ok (ys.map lane) := by
    cases op with
    | shuffle =>
      have hw : width b = 2 * (if b then 4 else 2) := by cases b <;> rfl
      exact shufflePreserves imm _ xs (hx.trans hw)
    | right =>
      exact ⟨_, mappedLength (shifted false imm) xs, shiftExact false imm xs⟩
    | left =>
      exact ⟨_, mappedLength (shifted true imm) xs, shiftExact true imm xs⟩
  let ⟨ys, hl, hy⟩ := he
  refine ⟨pack ys, ?_, ys, hl.trans hx, rfl⟩
  exact unaryPacked b op imm xs ys hx hi hy

@[expose] noncomputable def prime (b : Bool) : Except FaultKind Val :=
  execCoreCallOp MemoryState.empty (.x86Set1Epi32 (vectorTy b))
    [(.int .i32 true, .scalar (bvToScalar .i32 true (BitVec.ofNat 32 0x9E3779B1)))] (vectorTy b)

theorem primePacked (b : Bool) :
    prime b = .ok (pack (List.replicate (width b) (BitVec.ofNat 64 0x9E3779B19E3779B1))) := by
  cases b <;> rfl

theorem prime_ok (b : Bool) : Returns b (prime b) := by
  let xs := List.replicate (width b) (BitVec.ofNat 64 0x9E3779B19E3779B1)
  refine ⟨pack xs, primePacked b, xs, ?_, rfl⟩
  cases b <;> rfl

@[expose] noncomputable def seedVector (b : Bool) (neg seed : BitVec 64) :
    Except FaultKind Val :=
  let n := (MirTy.int .i64 true, lane neg)
  let s := (MirTy.int .i64 true, lane seed)
  execCoreCallOp MemoryState.empty (.x86SetEpi64 (vectorTy b))
    (if b then [n, s, n, s, n, s, n, s] else [n, s, n, s]) (vectorTy b)

/-- The constructors receive the highest lane first. -/
@[expose] def seedLanes (b : Bool) (neg seed : BitVec 64) : List (BitVec 64) :=
  if b then [seed, neg, seed, neg, seed, neg, seed, neg] else [seed, neg, seed, neg]

theorem seedPacked (b : Bool) (neg seed : BitVec 64) :
    seedVector b neg seed = .ok (pack (seedLanes b neg seed)) := by
  let xs := seedLanes b neg seed
  have n := checkVal_bvToScalar .i64 true neg
  have s := checkVal_bvToScalar .i64 true seed
  have hn : checkValV2 (lane neg) (.int .i64 true) = true := n
  have hs : checkValV2 (lane seed) (.int .i64 true) = true := s
  let negArg := (MirTy.int .i64 true, lane neg)
  let seedArg := (MirTy.int .i64 true, lane seed)
  let args := [negArg, seedArg, negArg, seedArg]
  have hargs : (if b then args ++ args else args).all
      (fun p => checkValV2 p.2 p.1) = true := by
    cases b with
    | false =>
      change args.all (fun p => checkValV2 p.2 p.1) = true
      dsimp only [List.all, args, negArg, seedArg]
      rw [hn, hs]
      rfl
    | true =>
      change [negArg, seedArg, negArg, seedArg, negArg, seedArg, negArg, seedArg].all
        (fun p => checkValV2 p.2 p.1) = true
      dsimp only [List.all, negArg, seedArg]
      rw [hn, hs]
      rfl
  have h :
      (if false || !(if b then args ++ args else args).all
          (fun p => checkValV2 p.2 p.1) then
        Except.error FaultKind.unsupported
      else Except.ok (pack xs)) = Except.ok (pack xs) := by
    rw [hargs]
    rfl
  cases b <;> exact h

theorem seed_ok (b : Bool) (neg seed : BitVec 64) : Returns b (seedVector b neg seed) := by
  refine ⟨_, seedPacked b neg seed, seedLanes b neg seed, ?_, rfl⟩
  cases b <;> rfl

private theorem bind_ok {b : Bool} {r : Except FaultKind Val}
    {f : Val → Except FaultKind Val}
    (h : Returns b r) (k : ∀ v, Vector b v → Returns b (f v)) :
    Returns b (Except.bind r f) := by
  let ⟨v, hv, pv⟩ := h
  rw [hv]
  exact k v pv

/-- The register part of one AVX2 or AVX512F stripe accumulation. -/
@[expose] noncomputable def accumulate (b : Bool) (acc data secret : Val) :
    Except FaultKind Val :=
  Except.bind (binary b (.simdXor (vectorTy b)) data secret) fun z =>
  Except.bind (unary b .shuffle 49 z) fun lo =>
  Except.bind (binary b (.x86MulEpu32 (vectorTy b)) z lo) fun product =>
  Except.bind (unary b .shuffle 78 data) fun shuffled =>
  Except.bind (binary b (.simdAdd (vectorTy b)) acc shuffled) fun a =>
  binary b (.simdAdd (vectorTy b)) a product

theorem accumulate_ok {b : Bool} {acc data secret : Val}
    (ha : Vector b acc) (hd : Vector b data) (hs : Vector b secret) :
    Returns b (accumulate b acc data secret) := by
  unfold accumulate
  refine bind_ok (xor hd hs) fun z hz => ?_
  refine bind_ok (immediate .shuffle 49 rfl hz) fun lo hlo => ?_
  refine bind_ok (mul hz hlo) fun product hp => ?_
  refine bind_ok (immediate .shuffle 78 rfl hd) fun shuffled hsh => ?_
  refine bind_ok (add ha hsh) fun a ha' => ?_
  exact add ha' hp

/-- The register part of one AVX2 or AVX512F scramble. -/
@[expose] noncomputable def scramble (b : Bool) (acc secret : Val) : Except FaultKind Val :=
  Except.bind (prime b) fun p =>
  Except.bind (unary b .right 47 acc) fun shifted =>
  Except.bind (binary b (.simdXor (vectorTy b)) acc shifted) fun x =>
  Except.bind (binary b (.simdXor (vectorTy b)) x secret) fun y =>
  Except.bind (unary b .shuffle 49 y) fun hi =>
  Except.bind (binary b (.x86MulEpu32 (vectorTy b)) y p) fun low =>
  Except.bind (binary b (.x86MulEpu32 (vectorTy b)) hi p) fun high =>
  Except.bind (unary b .left 32 high) fun top =>
  binary b (.simdAdd (vectorTy b)) low top

theorem scramble_ok {b : Bool} {acc secret : Val}
    (ha : Vector b acc) (hs : Vector b secret) :
    Returns b (scramble b acc secret) := by
  unfold scramble
  refine bind_ok (prime_ok b) fun p hp => ?_
  refine bind_ok (immediate .right 47 rfl ha) fun shifted hshift => ?_
  refine bind_ok (xor ha hshift) fun x hx => ?_
  refine bind_ok (xor hx hs) fun y hy => ?_
  refine bind_ok (immediate .shuffle 49 rfl hy) fun hi hhi => ?_
  refine bind_ok (mul hy hp) fun low hl => ?_
  refine bind_ok (mul hhi hp) fun high hh => ?_
  refine bind_ok (immediate .left 32 rfl hh) fun top ht => ?_
  exact add hl ht

/-- The register part of AVX2 or AVX512F secret generation. Both the
seed and its negation can actually be arbitrary bit patterns. -/
@[expose] noncomputable def generate (b : Bool) (neg seed : BitVec 64)
    (input : Val) : Except FaultKind Val :=
  Except.bind (seedVector b neg seed) fun s =>
  binary b (.simdAdd (vectorTy b)) input s

theorem generate_ok {b : Bool} {input : Val} (h : Vector b input) (neg seed : BitVec 64) :
    Returns b (generate b neg seed input) := by
  unfold generate
  refine bind_ok (seed_ok b neg seed) fun s hs => ?_
  exact add h hs

end Anneal.Simd.X86
end
