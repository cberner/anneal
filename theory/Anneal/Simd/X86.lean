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

private theorem mappedLength :
    ∀ xs : List (BitVec 64), (xs.map lane).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (mappedLength xs)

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

private theorem zipPreserves (f : Val → Val → Except FaultKind Val)
    (hf : ∀ x y, ∃ z, f (lane x) (lane y) = .ok (lane z)) :
    ∀ xs ys : List (BitVec 64), xs.length = ys.length →
      ∃ zs : List (BitVec 64), zs.length = xs.length ∧
        simdZipLanesV2 f (xs.map lane) (ys.map lane) = .ok (zs.map lane)
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    let ⟨z, hz⟩ := hf x y
    let ⟨zs, hl, hv⟩ := zipPreserves f hf xs ys (Nat.succ.inj h)
    refine ⟨z :: zs, congrArg Nat.succ hl, ?_⟩
    change simdZipLanesV2 f (lane x :: xs.map lane) (lane y :: ys.map lane) = _
    rw [simdZipLanesV2, hz]
    dsimp only
    rw [hv]
    rfl

private theorem addLane (x y : BitVec 64) :
    ∃ z, simdLaneBinOpV2 .add .i64 true (lane x) (lane y) = .ok (lane z) := by
  refine ⟨x + y, ?_⟩
  unfold simdLaneBinOpV2 lane
  rw [evalBinOp_add_eq_add .i64 true x y]
  rfl

private theorem xorLane (x y : BitVec 64) :
    ∃ z, simdLaneBinOpV2 .bitXor .i64 true (lane x) (lane y) = .ok (lane z) := by
  refine ⟨Anneal.BitVec.xor x y, ?_⟩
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
    (hf : ∀ x y, ∃ z, simdLaneBinOpV2 op .i64 true (lane x) (lane y) = .ok (lane z))
    {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (execSimdLanewiseV2 op (vectorTy b)
      [(vectorTy b, a), (vectorTy b, c)] (vectorTy b)) := by
  let ⟨xs, hx, ha'⟩ := ha
  subst a
  let ⟨ys, hy, hc'⟩ := hc
  subst c
  let ⟨zs, hl, hz⟩ := zipPreserves _ hf xs ys (hx.trans hy.symm)
  refine ⟨pack zs, ?_, zs, hl.trans hx, rfl⟩
  have h :
      (if false || !checkValV2 (pack xs) (vectorTy b) ||
          !checkValV2 (pack ys) (vectorTy b) then
        Except.error FaultKind.unsupported
      else
        match simdZipLanesV2 (simdLaneBinOpV2 op .i64 true)
            (xs.map lane) (ys.map lane) with
        | .error k => .error k
        | .ok vs => .ok (Val.array vs)) = Except.ok (pack zs) := by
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

theorem add {b : Bool} {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (binary b (.simdAdd (vectorTy b)) a c) :=
  lanewise .add rfl addLane ha hc

theorem xor {b : Bool} {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (binary b (.simdXor (vectorTy b)) a c) :=
  lanewise .bitXor rfl xorLane ha hc

private theorem x86Lane_is_lane (n : Nat) :
    x86Lane n = lane (BitVec.ofNat 64 n) := rfl

private theorem shiftPreserves (left : Bool) (imm : Nat) :
    ∀ xs : List (BitVec 64), ∃ ys : List (BitVec 64),
      ys.length = xs.length ∧ x86Shift left imm (xs.map lane) = .ok (ys.map lane)
  | [] => ⟨[], rfl, rfl⟩
  | x :: xs => by
    let ⟨ys, hl, hy⟩ := shiftPreserves left imm xs
    change ∃ ys : List (BitVec 64), ys.length = (x :: xs).length ∧
      x86Shift left imm (Val.scalar (bvToScalar .i64 true x) :: xs.map lane) = .ok (ys.map lane)
    rw [x86Shift, hy]
    dsimp only
    rw [x86Lane_is_lane]
    exact ⟨_ :: ys, congrArg Nat.succ hl, rfl⟩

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

private theorem mulLane_ok (x y : BitVec 64) :
    ∃ z, mulLane (lane x) (lane y) = .ok (lane z) := by
  unfold mulLane lane
  dsimp only
  rw [x86Lane_is_lane]
  exact ⟨_, rfl⟩

theorem mul {b : Bool} {a c : Val} (ha : Vector b a) (hc : Vector b c) :
    Returns b (binary b (.x86MulEpu32 (vectorTy b)) a c) := by
  let ⟨xs, hx, ha'⟩ := ha
  subst a
  let ⟨ys, hy, hc'⟩ := hc
  subst c
  let ⟨zs, hl, hz⟩ := zipPreserves _ mulLane_ok xs ys (hx.trans hy.symm)
  refine ⟨pack zs, ?_, zs, hl.trans hx, rfl⟩
  have h :
      (if false || !(checkValV2 (pack xs) (vectorTy b) &&
          (checkValV2 (pack ys) (vectorTy b) && true)) then
        Except.error FaultKind.unsupported
      else
        match simdZipLanesV2 mulLane (xs.map lane) (ys.map lane) with
        | .ok vs => .ok (Val.array vs)
        | .error k => .error k) = Except.ok (pack zs) := by
    rw [packValid hx, packValid hy, hz]
    rfl
  cases b <;> exact h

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

private noncomputable def evalImmediate (op : ImmediateOp) (imm : Nat) :
    List Val → Except FaultKind (List Val) :=
  match op with
  | .shuffle => x86Shuffle imm
  | .right => x86Shift false imm
  | .left => x86Shift true imm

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
    | right => exact shiftPreserves false imm xs
    | left => exact shiftPreserves true imm xs
  let ⟨ys, hl, hy⟩ := he
  refine ⟨pack ys, ?_, ys, hl.trans hx, rfl⟩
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

@[expose] noncomputable def prime (b : Bool) : Except FaultKind Val :=
  execCoreCallOp MemoryState.empty (.x86Set1Epi32 (vectorTy b))
    [(.int .i32 true, .scalar (bvToScalar .i32 true (BitVec.ofNat 32 0x9E3779B1)))] (vectorTy b)

theorem prime_ok (b : Bool) : Returns b (prime b) := by
  let xs := List.replicate (width b) (BitVec.ofNat 64 0x9E3779B19E3779B1)
  refine ⟨pack xs, ?_, xs, ?_, rfl⟩ <;> cases b <;> rfl

@[expose] noncomputable def seedVector (b : Bool) (neg seed : BitVec 64) :
    Except FaultKind Val :=
  let n := (MirTy.int .i64 true, lane neg)
  let s := (MirTy.int .i64 true, lane seed)
  execCoreCallOp MemoryState.empty (.x86SetEpi64 (vectorTy b))
    (if b then [n,s,n,s,n,s,n,s] else [n,s,n,s]) (vectorTy b)

theorem seed_ok (b : Bool) (neg seed : BitVec 64) : Returns b (seedVector b neg seed) := by
  let xs := if b then [seed,neg,seed,neg,seed,neg,seed,neg] else [seed,neg,seed,neg]
  refine ⟨pack xs, ?_, xs, ?_, rfl⟩
  · have n := checkVal_bvToScalar .i64 true neg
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
  · cases b <;> rfl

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
