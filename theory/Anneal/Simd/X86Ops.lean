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
public import Anneal.InitLemmas
public import Anneal.Simd.X86
public import Anneal.MirWp.Reflection
public import Anneal.MirWp.V2Memory.Unaligned

/-!
# x86 intrinsics on bytes and masks

`total` says that each intrinsic without memory access returns a well-formed
value for all well-formed arguments. Verifying the memory safety of a kernel
needs nothing else about the steps between its loads and stores. The examples
fix what each intrinsic computes and which calls are refused. The evaluator has
the same examples, and its tests also compare it with the instructions
(`tools/anneal-mir-eval/tests/profile_v2_core_ops/x86_{ops,hardware}.rs`).
-/

public section
namespace Anneal.Simd.X86Ops

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-! ## Every register operation succeeds -/

theorem lane_ok (n : Nat) :
    checkSimdLaneVal (.int .i64 true) (x86Lane n) = true :=
  Anneal.Core.checkVal_bvToScalar .i64 true (BitVec.ofNat 64 n)

private theorem lanes_ok (g : Nat → Nat) : ∀ js : List Nat,
    checkValUniformV2 (checkSimdLaneVal (.int .i64 true))
      (js.map (fun j => x86Lane (g j))) = true
  | [] => rfl
  | j :: js => by
    change (checkSimdLaneVal (.int .i64 true) (x86Lane (g j)) &&
      checkValUniformV2 (checkSimdLaneVal (.int .i64 true))
        (js.map (fun j => x86Lane (g j)))) = true
    rw [lane_ok, lanes_ok g js]
    rfl

/-- Any bytes make a well-formed vector. -/
theorem ofBytes_ok (v : X86Vector) (f : Nat → Nat) :
    checkValV2 (x86OfBytes v f) (x86VectorTy v) = true := by
  cases v <;> exact lanes_ok _ (List.range _)

private theorem vector_shape {a : Val} {v : X86Vector}
    (h : checkValV2 a (x86VectorTy v) = true) : ∃ lanes, a = .array lanes := by
  cases a with
  | array lanes => exact ⟨lanes, rfl⟩
  | boxPtr _ len => cases v <;> cases len <;> cases h
  | optionVal o => cases v <;> cases o <;> cases h
  | _ => cases v <;> cases h

private theorem scalar_shape {a : Val} {w : IntWidth} {s : Bool}
    (h : checkValV2 a (.int w s) = true) : ∃ x, a = .scalar x := by
  cases a with
  | scalar x => exact ⟨x, rfl⟩
  | boxPtr _ len => cases len <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

private theorem one {args : List Val} {s : MirTy}
    (h : checkArgsMatchV2 args [s] = true) :
    ∃ a, args = [a] ∧ checkValV2 a s = true := by
  cases args with
  | nil => nomatch h
  | cons a args =>
    cases args with
    | nil => exact ⟨a, rfl, bool_and_left h⟩
    | cons => exact nomatch bool_and_right h

private theorem two {args : List Val} {s t : MirTy}
    (h : checkArgsMatchV2 args [s, t] = true) :
    ∃ a b, args = [a, b] ∧ checkValV2 a s = true ∧ checkValV2 b t = true := by
  cases args with
  | nil => nomatch h
  | cons a args =>
    let ⟨b, e, hb⟩ := one (bool_and_right h)
    exact ⟨a, b, congrArg (a :: ·) e, bool_and_left h, hb⟩

private theorem zipped : ∀ (tys : List MirTy) (args : List Val),
    checkArgsMatchV2 args tys = true →
    (tys.zip args).map Prod.fst = tys ∧ (tys.zip args).map Prod.snd = args ∧
      (tys.zip args).all (fun a => checkValV2 a.2 a.1) = true
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | t :: tys, a :: args, h => by
    let ⟨hf, hs, ha⟩ := zipped tys args (bool_and_right h)
    refine ⟨congrArg (t :: ·) hf, congrArg (a :: ·) hs, ?_⟩
    change (checkValV2 a t &&
      (tys.zip args).all (fun a => checkValV2 a.2 a.1)) = true
    rw [bool_and_left h, ha]
    rfl

/-- The operations that work on registers only, with an immediate of 8 bits. -/
@[expose] def Register : X86Op → Prop
  | .mm512MaskzLoaduEpi8 | .mm512MaskStoreuEpi8 => False
  | .mm512Gf2p8affineEpi64Epi8 imm => Nat.blt imm 256 = true
  | .set1Epi8 _ | .shuffleEpi8 _ | .mm256AndnotSi256 | .mm256CmpeqEpi8
  | .mm512BroadcastI32x4 | .mm512MaskzMovEpi8 | .bextr2U32 => True

theorem admitted {op : X86Op} (hop : Register op) {args : List Val}
    (h : checkArgsMatchV2 args (x86Signature op).1 = true) :
    x86OpAdmitted op ((x86Signature op).1.zip args) (x86Signature op).2 =
      true := by
  let ⟨hf, _, ha⟩ := zipped _ args h
  unfold x86OpAdmitted
  rw [hf, ha, Anneal.MirWp.mirTy_beqList_refl, Anneal.MirWp.mirTy_beq_refl]
  cases op with
  | mm512Gf2p8affineEpi64Epi8 imm => exact hop
  | _ => rfl

private theorem field_ok {a : ScalarVal}
    (h : checkValV2 (.scalar a) (.int .i32 false) = true) (start len : Nat) :
    checkValV2 (.scalar ⟨.i32, false, BitVec.ofNat 128
      (Nat.mod (Nat.shiftRight a.bits.toNat start) (Nat.pow 2 len))⟩)
      (.int .i32 false) = true := by
  let ⟨bits, e, wf⟩ := Anneal.MirWp.checkVal_int_iff.mp h
  have bound : ∀ x : BitVec 128,
      (truncateBits .i32 x).toNat = Nat.mod x.toNat (Nat.pow 2 32) :=
    fun x => Anneal.MirWp.toNat_truncateBits .i32 x
  have hx : a.bits.toNat < Nat.pow 2 32 := by
    cases e
    rw [← wf, bound]
    exact nat_mod_lt _ (by decide)
  let n := Nat.mod (Nat.shiftRight a.bits.toNat start) (Nat.pow 2 len)
  have hn : n < Nat.pow 2 32 := by
    refine Nat.lt_of_le_of_lt (Nat.le_trans (nat_mod_le _ _) ?_) hx
    exact Nat.le_trans (Nat.le_of_eq (Nat.shiftRight_eq_div_pow _ start))
      (nat_div_le_self _ _)
  refine Anneal.MirWp.checkVal_int_iff.mpr ⟨BitVec.ofNat 128 n, rfl, ?_⟩
  apply Anneal.BitVec.eq_of_toNat_eq
  rw [bound, Anneal.BitVec.toNat_ofNat]
  have h128 : Nat.mod n (Nat.pow 2 128) = n :=
    nat_mod_eq_of_lt (Nat.lt_trans hn (by decide))
  exact (congrArg (Nat.mod · (Nat.pow 2 32)) h128).trans
    ((nat_mod_eq_of_lt hn).trans h128.symm)

/-- Each register operation returns a well-formed value for all well-formed
arguments, and leaves the memory alone. -/
theorem total {op : X86Op} (hop : Register op) (m : MemoryState)
    {args : List Val}
    (h : checkArgsMatchV2 args (x86Signature op).1 = true) :
    ∃ v, execX86OpV2 m op ((x86Signature op).1.zip args) (x86Signature op).2 =
        .ok (v, m) ∧
      checkValV2 v (x86Signature op).2 = true := by
  unfold execX86OpV2
  rw [admitted hop h, (zipped _ args h).2.1]
  cases op with
  | set1Epi8 v =>
    let ⟨a, e, ha⟩ := one h
    let ⟨x, ex⟩ := scalar_shape ha
    subst e
    subst ex
    exact ⟨_, rfl, ofBytes_ok v _⟩
  | shuffleEpi8 v =>
    let ⟨a, b, e, ha, hb⟩ := two h
    let ⟨x, ex⟩ := vector_shape ha
    let ⟨y, ey⟩ := vector_shape hb
    subst e
    subst ex
    subst ey
    exact ⟨_, rfl, ofBytes_ok v _⟩
  | mm256AndnotSi256 | mm256CmpeqEpi8 =>
    let ⟨a, b, e, ha, hb⟩ := two h
    let ⟨x, ex⟩ := vector_shape (v := .m256i) ha
    let ⟨y, ey⟩ := vector_shape (v := .m256i) hb
    subst e
    subst ex
    subst ey
    exact ⟨_, rfl, ofBytes_ok .m256i _⟩
  | mm512BroadcastI32x4 =>
    let ⟨a, e, ha⟩ := one h
    let ⟨x, ex⟩ := vector_shape (v := .m128i) ha
    subst e
    subst ex
    exact ⟨_, rfl, ofBytes_ok .m512i _⟩
  | mm512MaskzMovEpi8 =>
    let ⟨a, b, e, ha, hb⟩ := two h
    let ⟨x, ex⟩ := scalar_shape ha
    let ⟨y, ey⟩ := vector_shape (v := .m512i) hb
    subst e
    subst ex
    subst ey
    exact ⟨_, rfl, ofBytes_ok .m512i _⟩
  | mm512Gf2p8affineEpi64Epi8 imm =>
    let ⟨a, b, e, ha, hb⟩ := two h
    let ⟨x, ex⟩ := vector_shape (v := .m512i) ha
    let ⟨y, ey⟩ := vector_shape (v := .m512i) hb
    subst e
    subst ex
    subst ey
    exact ⟨_, rfl, ofBytes_ok .m512i _⟩
  | mm512MaskzLoaduEpi8 | mm512MaskStoreuEpi8 => exact hop.elim
  | bextr2U32 =>
    let ⟨a, b, e, ha, hb⟩ := two h
    let ⟨x, ex⟩ := scalar_shape ha
    let ⟨y, ey⟩ := scalar_shape hb
    subst e
    subst ex
    subst ey
    exact ⟨_, rfl, field_ok ha _ _⟩

/-! ## Examples -/

@[expose] def vec (lanes : List Nat) : Val :=
  .array (lanes.map (fun n => .scalar ⟨.i64, true, BitVec.ofNat 128 n⟩))

@[expose] def int (w : IntWidth) (s : Bool) (n : Nat) : Val :=
  .scalar ⟨w, s, BitVec.ofNat 128 n⟩

/-- The bits of an integer. Another value gives a number that no lane has. -/
@[expose] def laneBits : Val → Nat
  | .scalar x => x.bits.toNat
  | .array _ | .ptr _ | .slicePtr _ _ | .dynPtr _ _ | .dynMeta _ | .vec _ _ _
  | .boxPtr _ _ | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _
  | .bool _ | .char _ | .ordering _ | .unit | .enumVal _ _ | .adtVal _ _
  | .tuple _ | .bytes _ => Nat.pow 2 128

/-- The bits of an integer, or of each lane of a vector. -/
@[expose] def lanesOf : Val → List Nat
  | .array vs => vs.map laneBits
  | .scalar x => [x.bits.toNat]
  | .ptr _ | .slicePtr _ _ | .dynPtr _ _ | .dynMeta _ | .vec _ _ _ | .boxPtr _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .bool _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .adtVal _ _ | .tuple _ | .bytes _ => []

/-- The outcome of `op` for arguments and a result of its types. -/
@[expose] noncomputable def run (m : MemoryState) (op : X86Op)
    (args : List Val) : Except FaultKind (Val × MemoryState) :=
  execX86OpV2 m op ((x86Signature op).1.zip args) (x86Signature op).2

/-- Whether `op` returns the vector or integer with these lanes. -/
@[expose] noncomputable def gives (op : X86Op) (args : List Val)
    (lanes : List Nat) : Bool :=
  match run MemoryState.empty op args with
  | .ok (v, _) => Trusted.MirAst.natListBeq (lanesOf v) lanes
  | .error _ => false

theorem set1_repeats_the_byte :
    gives (.set1Epi8 .m128i) [int .i8 true 0xFE]
      [0xFEFEFEFEFEFEFEFE, 0xFEFEFEFEFEFEFEFE] = true ∧
    gives (.set1Epi8 .m256i) [int .i8 true 0xFE]
      (List.replicate 4 0xFEFEFEFEFEFEFEFE) = true ∧
    gives (.set1Epi8 .m512i) [int .i8 true 0xFE]
      (List.replicate 8 0xFEFEFEFEFEFEFEFE) = true :=
  ⟨rfl, rfl, rfl⟩

/-- An index selects a byte of its own 16-byte block. Bits 4 to 6 are ignored,
and bit 7 clears the result. -/
theorem shuffle_stays_in_its_block :
    let table := [0x0706050403020100, 0x0F0E0D0C0B0A0908, 0x1716151413121110,
      0x1F1E1D1C1B1A1918, 0x2726252423222120, 0x2F2E2D2C2B2A2928,
      0x3736353433323130, 0x3F3E3D3C3B3A3938]
    let index := [0xFF7F100F800F0100, 0x4908070605040302]
    let first := [0x000F000F000F0100, 0x0908070605040302]
    let second := [0x001F101F001F1110, 0x1918171615141312]
    let rest := [0x002F202F002F2120, 0x2928272625242322,
      0x003F303F003F3130, 0x3938373635343332]
    gives (.shuffleEpi8 .m128i) [vec (table.take 2), vec index] first = true ∧
    gives (.shuffleEpi8 .m256i) [vec (table.take 4), vec (index ++ index)]
      (first ++ second) = true ∧
    gives (.shuffleEpi8 .m512i)
      [vec table, vec (index ++ index ++ index ++ index)]
      (first ++ second ++ rest) = true :=
  ⟨rfl, rfl, rfl⟩

theorem bytes_are_combined_in_place :
    let a := vec [0x0706050403020100, 0x0F0E0D0C0B0A0908, 0, 0xFFFFFFFFFFFFFFFF]
    let b := vec [0x0706050403020180, 0xF00E0D0C0B0A0908, 0, 0x7FFFFFFFFFFFFFFE]
    -- The first argument is the one that is inverted.
    gives .mm256AndnotSi256 [a, b]
      [0x0000000000000080, 0xF000000000000000, 0, 0] = true ∧
    gives .mm256CmpeqEpi8 [a, b]
      [0xFFFFFFFFFFFFFF00, 0x00FFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
        0x00FFFFFFFFFFFF00] = true ∧
    gives .mm512BroadcastI32x4 [vec [1, 2]] [1, 2, 1, 2, 1, 2, 1, 2] = true ∧
    gives .mm512MaskzMovEpi8 [int .i64 false 0x8000000000000201,
        vec [0x0807060504030201, 0x100F0E0D0C0B0A09, 3, 4, 5, 6, 7,
          0x403F3E3D3C3B3A39]]
      [1, 0x0A00, 0, 0, 0, 0, 0, 0x4000000000000000] = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- One matrix keeps a byte and the other reverses its bits. The immediate is
added to every result. -/
theorem affine_multiplies_by_a_matrix :
    let keep := 0x0102040810204080
    let reverse := 0x8040201008040201
    gives (.mm512Gf2p8affineEpi64Epi8 0x63)
      [vec [0x0706050403020100, 0xF0E0D0C0B0A09080, 1, 2, 3, 4, 5, 6],
        vec [keep, reverse, keep, keep, keep, keep, keep, 0]]
      [0x6465666760616263, 0x6C6468606E666A62, 0x6363636363636362,
        0x6363636363636361, 0x6363636363636360, 0x6363636363636367,
        0x6363636363636366, 0x6363636363636363] = true :=
  rfl

theorem bextr_extracts_a_field :
    let bextr := fun control field =>
      gives .bextr2U32 [int .i32 false 0x89ABCDEF, int .i32 false control]
        [field] = true
    bextr 0x0804 0xDE ∧ bextr 0xFFFF0804 0xDE ∧ bextr 0x201C 0x8 ∧
    bextr 0x2000 0x89ABCDEF ∧ bextr 0xFF00 0x89ABCDEF ∧ bextr 0x0020 0 ∧
    bextr 0xFF20 0 ∧ bextr 0xFFFF 0 ∧ bextr 0x0010 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Intrinsics on `__m128i` and others that have no `X86Op`. -/
theorem shared_operations :
    let xmm := x86VectorTy .m128i
    let ymm := x86VectorTy .m256i
    let x := vec [0x80000000000000F1, 0x10]
    execCoreCallOp MemoryState.empty (.x86SrliEpi64 xmm 4) [(xmm, x)] xmm =
      .ok (vec [0x080000000000000F, 1]) ∧
    execCoreCallOp MemoryState.empty (.x86SrliEpi64 xmm 64) [(xmm, x)] xmm =
      .ok (vec [0, 0]) ∧
    -- Capture maps no other operation on 64-bit lanes to `__m128i`.
    execCoreCallOp MemoryState.empty (.x86SlliEpi64 xmm 4) [(xmm, x)] xmm =
      .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.memZeroed ymm) [] ymm =
      .ok (vec [0, 0, 0, 0]) ∧
    execCoreCallOp MemoryState.empty (.simdSplat ymm)
      [(.int .i64 true, int .i64 true 7)] ymm = .ok (vec [7, 7, 7, 7]) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Immediates of more than 8 bits, other types, malformed values, and a wrong
number of arguments. -/
theorem other_calls_are_unsupported :
    let xmm := x86VectorTy .m128i
    let ymm := x86VectorTy .m256i
    let zmm := x86VectorTy .m512i
    let z := vec [1, 2, 3, 4, 5, 6, 7, 8]
    let refused := fun op args dst =>
      execX86OpV2 MemoryState.empty op args dst = .error .unsupported
    refused (.mm512Gf2p8affineEpi64Epi8 256) [(zmm, z), (zmm, z)] zmm ∧
    refused (.shuffleEpi8 .m256i) [(zmm, z), (zmm, z)] zmm ∧
    refused (.shuffleEpi8 .m512i) [(zmm, z), (zmm, z)] ymm ∧
    refused (.shuffleEpi8 .m512i) [(zmm, z)] zmm ∧
    refused (.shuffleEpi8 .m512i) [(zmm, z), (zmm, z), (zmm, z)] zmm ∧
    refused (.shuffleEpi8 .m512i) [(zmm, z), (zmm, vec [1, 2])] zmm ∧
    refused .mm512BroadcastI32x4 [(xmm, vec [1, 0x10000000000000000])] zmm ∧
    refused (.set1Epi8 .m128i) [(.int .i8 false, int .i8 false 1)] xmm ∧
    refused (.set1Epi8 .m128i) [(.int .i8 true, int .i8 true 256)] xmm ∧
    refused .bextr2U32
      [(.int .i64 false, int .i64 false 1), (.int .i32 false, int .i32 false 1)]
      (.int .i32 false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Masked accesses

The memory has the bytes 10, 11, 12, 13, and 14 in allocation 1. -/

@[expose] def mem (mu : Mutability) (bytes : List AllocByte) : MemoryState :=
  { allocations := [⟨1, 0, mu, bytes, true⟩], nextAllocId := 2 }

@[expose] def five : List AllocByte :=
  [.init 10, .init 11, .init 12, .init 13, .init 14]

@[expose] def at_ (offset : UInt64) : Val := .ptr ⟨some 1, offset, .isize⟩
@[expose] def null : Val := .ptr ⟨none, 0, .isize⟩

/-- Whether a masked load from `bytes` returns a vector whose first lane is
`lane` and whose other lanes are 0. -/
@[expose] noncomputable def loads (bytes : List AllocByte) (k : Nat) (p : Val)
    (lane : Nat) : Bool :=
  match run (mem .shared bytes) .mm512MaskzLoaduEpi8 [int .i64 false k, p] with
  | .ok (v, _) =>
    Trusted.MirAst.natListBeq (lanesOf v) [lane, 0, 0, 0, 0, 0, 0, 0]
  | .error _ => false

@[expose] noncomputable def loadFault (bytes : List AllocByte) (k : Nat)
    (p : Val) : Option FaultKind :=
  match run (mem .shared bytes) .mm512MaskzLoaduEpi8 [int .i64 false k, p] with
  | .error e => some e
  | .ok _ => none

/-- Only the selected bytes must be in bounds, initialized, and free of
provenance. The pointer needs no alignment, and it may wrap around. -/
theorem masked_loads :
    loads five 0b1111 (at_ 1) 0x0E0D0C0B = true ∧
    loads five 0b1001 (at_ 1) 0x0E00000B = true ∧
    loads five 0b110 (at_ 0xFFFFFFFFFFFFFFFF) 0x0B0A00 = true ∧
    loads five 0 null 0 = true ∧
    loads [.init 10, .uninit, .init 12] 0b101 (at_ 0) 0x0C000A = true ∧
    loads [.init 10, .init 0 (some 1), .init 12] 0b101 (at_ 0) 0x0C000A = true ∧
    loadFault five 0b10000 (at_ 1) = some .undefined ∧
    loadFault five 0x8000000000000000 (at_ 1) = some .undefined ∧
    loadFault five 0b1 (at_ 0xFFFFFFFFFFFFFFFF) = some .undefined ∧
    loadFault five 0b1 null = some .undefined ∧
    loadFault [.init 10, .uninit] 0b10 (at_ 0) = some .undefined ∧
    loadFault [.init 10, .init 0 (some 1)] 0b10 (at_ 0) = some .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose] def data : Val :=
  vec [0x6766656463626160, 1, 2, 3, 4, 5, 6, 7]

@[expose] noncomputable def bytesOf (m : MemoryState) : List Nat :=
  match findAllocation 1 m.allocations with
  | some a => a.bytes.map (fun b =>
      match b with
      | .init b none => b.toNat
      | .init _ (some _) | .uninit => 256)
  | none => []

@[expose] noncomputable def stores (bytes : List AllocByte) (k : Nat) (p : Val)
    (after : List Nat) : Bool :=
  match run (mem .mut bytes) .mm512MaskStoreuEpi8
      [p, int .i64 false k, data] with
  | .ok (v, m) =>
    checkValV2 v .unit && Trusted.MirAst.natListBeq (bytesOf m) after
  | .error _ => false

@[expose] noncomputable def storeFault (mu : Mutability) (k : Nat) (p : Val) :
    Option FaultKind :=
  match run (mem mu five) .mm512MaskStoreuEpi8 [p, int .i64 false k, data] with
  | .error e => some e
  | .ok _ => none

/-- Only the selected bytes are written, and only they must be writable. -/
theorem masked_stores :
    stores five 0b1111 (at_ 1) [10, 0x60, 0x61, 0x62, 0x63] = true ∧
    stores five 0b1001 (at_ 1) [10, 0x60, 12, 13, 0x63] = true ∧
    stores five 0b110 (at_ 0xFFFFFFFFFFFFFFFF) [0x61, 0x62, 12, 13, 14] = true ∧
    stores five 0 null [10, 11, 12, 13, 14] = true ∧
    stores [.uninit, .init 0 (some 1), .init 12] 0b11 (at_ 0)
      [0x60, 0x61, 12] = true ∧
    storeFault .mut 0b10000 (at_ 1) = some .undefined ∧
    storeFault .mut 0b1 null = some .undefined ∧
    storeFault .shared 0b1 (at_ 1) = some .undefined ∧
    storeFault .shared 0 (at_ 1) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The accesses need pointers to `i8` with the right mutability. -/
theorem masked_accesses_have_one_signature :
    let zmm := x86VectorTy .m512i
    let k := (MirTy.int .i64 false, int .i64 false 1)
    let refused := fun op args dst =>
      execX86OpV2 (mem .mut five) op args dst = .error .unsupported
    refused .mm512MaskzLoaduEpi8
      [k, (.rawPtr .mut (.int .i8 true), at_ 1)] zmm ∧
    refused .mm512MaskzLoaduEpi8
      [k, (.rawPtr .shared (.int .i8 false), at_ 1)] zmm ∧
    refused .mm512MaskStoreuEpi8
      [(.rawPtr .shared (.int .i8 true), at_ 1), k, (zmm, data)] .unit ∧
    refused .mm512MaskStoreuEpi8
      [(.rawPtr .mut (.int .i8 true), at_ 1), k, (zmm, data)] zmm :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.Simd.X86Ops
end
