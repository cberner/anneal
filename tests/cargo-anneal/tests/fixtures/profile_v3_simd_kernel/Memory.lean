-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Nat.Range
import Init.Data.List.Nat.TakeDrop
import Init.Data.Nat.Lemmas
import Init.Omega
import States
import Anneal.Core.BitVecMirBridge
import Anneal.Core.BitVecMirBridgeExt
import Anneal.MirWp.Scalars
import Anneal.MiriTreeBorrows.Usize
import Anneal.Simd.X86Ops

/-! The bytes of the slice, whole and masked accesses to them, and the integers
that the kernel computes. -/

namespace Kernel

open Trusted.Framework Trusted.MirAst Trusted.MirSemantics Anneal.Core
open Anneal.Framework Anneal.Generic Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Unaligned Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Entry
open Anneal.MiriTreeBorrows.Ranges Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps

/-! ## Arithmetic on `usize` -/

theorem of_bv (x : BitVec (8 * IntWidth.isize.byteSize)) :
    .scalar (bvToScalar .isize false x) = usize x.toNat := by
  unfold usize bvToScalar
  refine congrArg (fun b => Val.scalar ⟨.isize, false, b⟩) ?_
  refine bitVec_eq_of_toNat_eq ?_
  rw [usize_bits x.isLt, toNat_bvZeroExtend_of_le (by decide)]

theorem to_bv {n : Nat} (h : n < Nat.pow 2 64) : usize n =
    .scalar (bvToScalar .isize false
      (BitVec.ofNat (8 * IntWidth.isize.byteSize) n)) := by
  rw [of_bv]
  exact congrArg usize (Nat.mod_eq_of_lt h).symm

theorem bv_toNat {n : Nat} (h : n < Nat.pow 2 64) :
    (BitVec.ofNat (8 * IntWidth.isize.byteSize) n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem usize_div {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64)
    (h0 : b ≠ 0) :
    evalBinOp .div (usize a) (usize b) = .ok (usize (a / b)) := by
  rw [to_bv ha, to_bv hb, evalBinOp_div_unsigned_eq_udiv _
    (by rw [bv_toNat hb]; exact h0), of_bv, Anneal.BitVec.toNat_udiv,
    bv_toNat ha, bv_toNat hb]
  rfl

theorem usize_rem {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64)
    (h0 : b ≠ 0) :
    evalBinOp .rem (usize a) (usize b) = .ok (usize (a % b)) := by
  rw [to_bv ha, to_bv hb, evalBinOp_rem_unsigned_eq_urem _
    (by rw [bv_toNat hb]; exact h0), of_bv, Anneal.BitVecArith.toNat_urem,
    bv_toNat ha, bv_toNat hb]
  rfl

theorem usize_gt {a b : Nat} (ha : a < Nat.pow 2 64) (hb : b < Nat.pow 2 64) :
    evalBinOp .gt (usize a) (usize b) = .ok (.bool (decide (b < a))) := by
  rw [to_bv ha, to_bv hb, evalBinOp_gt_unsigned_eq, bv_toNat ha, bv_toNat hb]

/-- `a - b` without overflow. -/
theorem usize_sub {a b : Nat} (ha : a < Nat.pow 2 64) (h : b ≤ a) :
    evalBinOp .sub (usize a) (usize b) = .ok (usize (a - b)) := by
  have hb : b < Nat.pow 2 64 := Nat.lt_of_le_of_lt h ha
  have hsub := evalBinOp_sub_unsigned_eq .isize
    (b₁ := BitVec.ofNat 128 a) (b₂ := BitVec.ofNat 128 b)
    (by rw [usize_bits ha]; exact ha) (by rw [usize_bits hb]; exact hb)
  rw [usize_bits ha, usize_bits hb] at hsub
  refine hsub.trans (congrArg (fun n => Except.ok (usize n)) ?_)
  change (a + (2 ^ 64 - b)) % 2 ^ 64 = a - b
  have ha : a < 2 ^ 64 := ha
  omega

/-! ## Arithmetic on `u64` -/

noncomputable abbrev u64 (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

theorem u64_valid {n : Nat} (h : n < Nat.pow 2 64) :
    checkValV2 (u64 n) (.int .i64 false) = true :=
  checkVal_scalar_of_toNat_lt (w := .i64) (s := false)
    (x := BitVec.ofNat 128 n) (by rw [usize_bits h]; exact h)

/-- `1 << r` for a `u64` -/
theorem u64_shl {r : Nat} (hr : r < 64) :
    evalBinOp .shl (u64 1) (usize r) = .ok (u64 (2 ^ r)) := by
  have hr' : r < Nat.pow 2 64 := Nat.lt_trans hr (by decide)
  have h := evalBinOp_shl_unsigned_eq .i64 .isize
    (b₁ := BitVec.ofNat 128 1) (b₂ := BitVec.ofNat 128 r)
    (by rw [usize_bits (by decide)]; decide)
    (by rw [usize_bits hr']; exact hr')
  rw [usize_bits hr', usize_bits (n := 1) (by decide)] at h
  refine h.trans (congrArg (fun n => Except.ok (u64 n)) ?_)
  change (1 <<< (r % 64)) % 2 ^ 64 = 2 ^ r
  rw [Nat.mod_eq_of_lt hr, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hr)

/-- `a - b` without overflow. -/
theorem u64_sub {a b : Nat} (ha : a < Nat.pow 2 64) (h : b ≤ a) :
    evalBinOp .sub (u64 a) (u64 b) = .ok (u64 (a - b)) := by
  have hb : b < Nat.pow 2 64 := Nat.lt_of_le_of_lt h ha
  have hsub := evalBinOp_sub_unsigned_eq .i64
    (b₁ := BitVec.ofNat 128 a) (b₂ := BitVec.ofNat 128 b)
    (by rw [usize_bits ha]; exact ha) (by rw [usize_bits hb]; exact hb)
  rw [usize_bits ha, usize_bits hb] at hsub
  refine hsub.trans (congrArg (fun n => Except.ok (u64 n)) ?_)
  change (a + (2 ^ 64 - b)) % 2 ^ 64 = a - b
  have ha : a < 2 ^ 64 := ha
  omega

/-! ## Memory -/

/-- `m` with another allocation. -/
noncomputable def withAlloc (m : MemoryState) (x : Allocation) : MemoryState :=
  { nextAllocId := m.nextAllocId + 1, allocations := m.allocations ++ [x]
    exposedAllocs := m.exposedAllocs }

/-- The slice has the `len` bytes at `off` of the allocation `a` of the memory
`given`. -/
structure Buf where
  given : MemoryState
  a : Allocation
  off : Nat
  len : Nat

namespace Buf

/-- The allocation if the slice has the bytes `bs`. -/
noncomputable def holding (s : Buf) (bs : List UInt8) : Allocation :=
  { s.a with bytes := s.a.bytes.take s.off ++ plain bs ++
      s.a.bytes.drop (s.off + s.len) }

/-- The memory of the caller if the slice has the bytes `bs`. -/
noncomputable def mem (s : Buf) (bs : List UInt8) : MemoryState :=
  { s.given with allocations :=
      replaceAllocation (s.holding bs) s.given.allocations }

structure Valid (s : Buf) : Prop where
  canon : CanonicalMem s.given
  find : findAllocation s.a.allocId s.given.allocations = some s.a
  live : s.a.live = true
  writable : 0 < s.len → s.a.mutability = .mut
  bounds : s.off + s.len ≤ s.a.bytes.length
  small : s.off + s.len < 2 ^ 64
  short : s.len < isizeMaxBytes

end Buf

/-- `bs` with `new` at `p`. -/
def splice (bs : List UInt8) (p : Nat) (new : List UInt8) : List UInt8 :=
  bs.take p ++ new ++ bs.drop (p + new.length)

theorem splice_length {bs new : List UInt8} {p : Nat}
    (h : p + new.length ≤ bs.length) :
    (splice bs p new).length = bs.length := by
  unfold splice
  rw [List.length_append, List.length_append, List.length_take,
    List.length_drop]
  omega

theorem replace_append {x : Allocation} : ∀ {xs ys : List Allocation}
    {a : Allocation}, findAllocation x.allocId xs = some a →
      replaceAllocation x (xs ++ ys) = replaceAllocation x xs ++ ys
  | [], _, _, h => nomatch h
  | y :: xs, ys, a, h => by
    unfold findAllocation at h
    rw [List.cons_append]
    unfold replaceAllocation
    cases he : Nat.beq y.allocId x.allocId with
    | true => rfl
    | false =>
      rw [he] at h
      rw [replace_append h]
      rfl

theorem replace_cons (x y : Allocation) (xs : List Allocation) :
    replaceAllocation x (y :: xs) = if Nat.beq y.allocId x.allocId then x :: xs
      else y :: replaceAllocation x xs := rfl

theorem replace_twice {x y : Allocation} (hid : y.allocId = x.allocId) :
    ∀ xs : List Allocation,
      replaceAllocation y (replaceAllocation x xs) = replaceAllocation y xs
  | [] => rfl
  | z :: xs => by
    rw [replace_cons, replace_cons, hid]
    cases he : Nat.beq z.allocId x.allocId with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, replace_cons, hid,
        Anneal.InitLemmas.nat_beq_refl, ite_eq_left rfl]
    | false =>
      rw [ite_eq_right (fun h => nomatch h), ite_eq_right (fun h => nomatch h),
        replace_cons, hid, he, ite_eq_right (fun h => nomatch h),
        replace_twice hid xs]

theorem replace_last {x a : Allocation} (hid : x.allocId = a.allocId) :
    ∀ {xs : List Allocation}, findAllocation a.allocId xs = none →
      replaceAllocation x (xs ++ [a]) = xs ++ [x]
  | [], _ => by
    rw [List.nil_append, replace_cons, hid, Anneal.InitLemmas.nat_beq_refl]
    rfl
  | y :: xs, h => by
    unfold findAllocation at h
    rw [List.cons_append, replace_cons, hid]
    cases he : Nat.beq y.allocId a.allocId with
    | true => rw [he] at h; cases h
    | false =>
      rw [he] at h
      rw [replace_last hid h]
      rfl

theorem replace_same {a : Allocation} : ∀ {xs : List Allocation},
    findAllocation a.allocId xs = some a → replaceAllocation a xs = xs
  | [], h => nomatch h
  | y :: xs, h => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases he : Nat.beq y.allocId a.allocId with
    | true => rw [he] at h; cases h; rfl
    | false =>
      rw [he] at h
      rw [replace_same h]
      rfl

theorem find_none {x : Allocation} {aid : AllocId} :
    ∀ {xs : List Allocation}, findAllocation aid xs = none →
      findAllocation aid (replaceAllocation x xs) = none
  | [], _ => rfl
  | y :: xs, h => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases hy : Nat.beq y.allocId aid with
    | true => rw [hy] at h; cases h
    | false =>
      rw [hy] at h
      cases he : Nat.beq y.allocId x.allocId with
      | true =>
        change findAllocation aid (x :: xs) = none
        unfold findAllocation
        rw [← nat_eq_of_beq he, hy]
        exact h
      | false =>
        change findAllocation aid (y :: replaceAllocation x xs) = none
        unfold findAllocation
        rw [hy]
        exact find_none h

theorem plain_len (bs : List UInt8) : (plain bs).length = bs.length :=
  List.length_map _

theorem plain_append (xs ys : List UInt8) :
    plain (xs ++ ys) = plain xs ++ plain ys := List.map_append

theorem plain_take (n : Nat) (xs : List UInt8) :
    (plain xs).take n = plain (xs.take n) := List.map_take.symm

theorem plain_drop (n : Nat) (xs : List UInt8) :
    (plain xs).drop n = plain (xs.drop n) := List.map_drop.symm

theorem splice_lists {α : Type} (T P D N : List α) {p : Nat}
    (hp : p + N.length ≤ P.length) :
    (T ++ P ++ D).take (T.length + p) ++ N ++
        (T ++ P ++ D).drop (T.length + p + N.length) =
      T ++ (P.take p ++ N ++ P.drop (p + N.length)) ++ D := by
  rw [List.append_assoc T P D, List.take_length_add_append,
    Nat.add_assoc T.length p, List.drop_length_add_append,
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length hp]
  simp only [List.append_assoc]

/-- The slice has no byte without a value. -/
theorem plain_init : ∀ bs : List UInt8, isSliceAllInit (plain bs) = true
  | [] => rfl
  | _ :: bs => plain_init bs

section

variable {s : Buf} (h : s.Valid) {bs : List UInt8} (hbs : bs.length = s.len)

include h hbs

theorem bytes_length : (s.holding bs).bytes.length = s.a.bytes.length := by
  have hb := h.bounds
  unfold Buf.holding
  rw [List.length_append, List.length_append, plain_len, List.length_take,
    List.length_drop]
  omega

/-- The bytes of a part of the slice. -/
theorem part {p n : Nat} (hp : p + n ≤ s.len) :
    ((s.holding bs).bytes.drop (s.off + p)).take n =
      plain ((bs.drop p).take n) := by
  have hb := h.bounds
  have ht : (s.a.bytes.take s.off).length = s.off := by
    rw [List.length_take]
    omega
  unfold Buf.holding
  dsimp only
  rw [List.append_assoc, List.drop_append, ht,
    List.drop_eq_nil_of_le (by rw [ht]; omega), List.nil_append,
    show s.off + p - s.off = p by omega, List.drop_append, plain_drop,
    List.take_append, plain_take, plain_len, List.length_drop, plain_len,
    hbs, show n - (s.len - p) = 0 by omega, List.take_zero, List.append_nil]

/-- The allocation after a write to the slice. -/
theorem written_holding {p : Nat} {new : List UInt8}
    (hp : p + new.length ≤ s.len) :
    { s.holding bs with
      bytes := (s.holding bs).bytes.take (s.off + p) ++ plain new ++
        (s.holding bs).bytes.drop (s.off + p + (plain new).length) } =
      s.holding (splice bs p new) := by
  have hb := h.bounds
  have ht : (s.a.bytes.take s.off).length = s.off := by
    rw [List.length_take]
    omega
  have hbytes := splice_lists (s.a.bytes.take s.off) (plain bs)
    (s.a.bytes.drop (s.off + s.len)) (plain new) (p := p)
    (by rw [plain_len, plain_len, hbs]; exact hp)
  rw [ht, plain_take, plain_drop, plain_len, ← plain_append,
    ← plain_append] at hbytes
  rw [plain_len]
  unfold Buf.holding splice
  dsimp only
  rw [hbytes]

end

section

variable {s : Buf} (h : s.Valid) (x : Allocation) {bs : List UInt8}

include h

theorem find_slice : findAllocation s.a.allocId
    (withAlloc (s.mem bs) x).allocations = some (s.holding bs) :=
  Anneal.Generic.findAllocation_append_left
    (findAllocation_replaceAllocation_self (a' := s.holding bs) h.find)

theorem fresh : findAllocation s.given.nextAllocId (s.mem bs).allocations =
    none :=
  find_none (findAllocation_none_of_canonicalMem_ge h.canon (Nat.le_refl _))

theorem find_new (hx : x.allocId = s.given.nextAllocId) :
    findAllocation s.given.nextAllocId
      (withAlloc (s.mem bs) x).allocations = some x := by
  rw [← hx]
  exact findAllocation_append_singleton_self (by rw [hx]; exact fresh h)

theorem replace_new {x y : Allocation} (hx : x.allocId = s.given.nextAllocId)
    (hy : y.allocId = s.given.nextAllocId) :
    replaceAllocation y (withAlloc (s.mem bs) x).allocations =
      (s.mem bs).allocations ++ [y] :=
  replace_last (hy.trans hx.symm) (by rw [hx]; exact fresh h)

theorem live_slice (req : Mutability) :
    Live (withAlloc (s.mem bs) x) req ⟨s.a.allocId, s.off, s.len⟩ :=
  ⟨_, find_slice h x, h.live, fun _ hn => h.writable hn⟩

theorem live_part (req : Mutability) {p n : Nat} (hp : p + n ≤ s.len) :
    Live (withAlloc (s.mem bs) x) req ⟨s.a.allocId, s.off + p, n⟩ :=
  ⟨_, find_slice h x, h.live, fun _ hn => h.writable (by
    have hn : 0 < n := hn
    omega)⟩

/-- A write to the slice. -/
theorem write (hbs : bs.length = s.len) {p : Nat} {new : List UInt8}
    (hp : p + new.length ≤ s.len) (hnew : new ≠ []) :
    writeBytes (withAlloc (s.mem bs) x) ⟨s.a.allocId, s.off + p⟩ 0 (plain new) =
      .ok (withAlloc (s.mem (splice bs p new)) x) := by
  have hpos : 0 < new.length := List.length_pos_iff.mpr hnew
  have hb := h.bounds
  refine (writeBytes_nonempty_ok_of_alloc (m := withAlloc (s.mem bs) x)
    (place := ⟨s.a.allocId, s.off + p⟩) (by
      rw [plain_len]
      exact bool_eq_false_of_ne_true fun hb =>
        Nat.ne_of_gt hpos (nat_eq_of_beq hb))
    (find_slice h x) h.live (h.writable (by omega)) (by
      unfold isInBounds
      rw [bytes_length h hbs, plain_len]
      exact Nat.ble_eq_true_of_le (by dsimp only; omega))
    (isAligned_zero _ _)).trans ?_
  refine congrArg Except.ok ?_
  unfold withAlloc Buf.mem
  dsimp only
  rw [written_holding h hbs hp, replace_append (a := s.holding bs)
      (x := s.holding (splice bs p new))
      (findAllocation_replaceAllocation_self (a' := s.holding bs) h.find),
    replace_twice (x := s.holding bs) (y := s.holding (splice bs p new)) rfl]

/-- The slice is valid. -/
theorem valid_slice (hbs : bs.length = s.len) (req : Mutability) :
    refValidInMem (withAlloc (s.mem bs) x) req (.slice byte)
      (.slicePtr ⟨some s.a.allocId, UInt64.ofNat s.off, .isize⟩
        (UInt64.ofNat s.len)) = .ok () := by
  have hsmall := h.small
  have hb := h.bounds
  have hoff : (UInt64.ofNat s.off).toNat = s.off :=
    toNat_uint64_ofNat_lt (show s.off < 2 ^ 64 by omega)
  have hlen : (UInt64.ofNat s.len).toNat = s.len :=
    toNat_uint64_ofNat_lt (show s.len < 2 ^ 64 by omega)
  refine refValidInMem_of_sliceCheck (v := .slicePtr
    ⟨some s.a.allocId, UInt64.ofNat s.off, .isize⟩ (UInt64.ofNat s.len)) ?_
  have hraw : sliceRefRawCheck (withAlloc (s.mem bs) x)
      (Mutability.beq req .mut) 1 0
      ⟨some s.a.allocId, UInt64.ofNat s.off, .isize⟩ (UInt64.ofNat s.len) =
        .ok (some (s.holding bs)) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [hlen, hoff, Nat.mul_one, nat_blt_true h.short,
      find_slice h x]
    dsimp only
    have hin : isInBounds (s.holding bs) s.off s.len = true := by
      unfold isInBounds
      rw [bytes_length h hbs]
      exact Nat.ble_eq_true_of_le hb
    rw [show (s.holding bs).live = true from h.live, hin, isAligned_zero]
    have hmut : (Mutability.beq req .mut && Nat.blt 0 s.len &&
        !Mutability.beq (s.holding bs).mutability .mut) = false := by
      cases hpos : Nat.blt 0 s.len with
      | false => rw [Bool.and_false]; rfl
      | true =>
        rw [show (s.holding bs).mutability = .mut from
          h.writable ((nat_blt_iff _ _).mp hpos)]
        exact Bool.and_false _
    rw [hmut]
    rfl
  unfold sliceFromRawPartsCheck
  rw [hraw]
  dsimp only
  rw [hlen, hoff, Nat.mul_one, show ((s.holding bs).bytes.drop s.off).take
      s.len = plain ((bs.drop 0).take s.len) from
        part h hbs (p := 0) (by omega), plain_init]
  rfl

end

/-! ## Masked accesses to the first `r` bytes -/

/-- The mask that selects the first `r` elements. -/
abbrev lowMask (r : Nat) : Nat := 2 ^ r - 1

theorem lowMask_bits : ∀ r, r < 64 → ∀ i, i < 64 →
    Nat.beq (x86Bit (lowMask r) i) 0 = !Nat.blt i r := by
  have h : ((List.range 64).all fun r => (List.range 64).all fun i =>
      Nat.beq (x86Bit (lowMask r) i) 0 == !Nat.blt i r) = true := by
    decide +kernel
  intro r hr i hi
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h r
    (List.mem_range.mpr hr)) i (List.mem_range.mpr hi))

theorem lowMask_lt {r : Nat} (hr : r < 64) : lowMask r < 2 ^ 64 := by
  have h : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hr
  unfold lowMask
  omega

/-- The places of `n` bytes from `off`. -/
def placesFrom (aid : AllocId) : Nat → Nat → List MemPlace
  | _, 0 => []
  | off, n + 1 => ⟨aid, off⟩ :: placesFrom aid (off + 1) n

theorem placesFrom_snoc (aid : AllocId) : ∀ (n off : Nat),
    placesFrom aid off (n + 1) = placesFrom aid off n ++ [⟨aid, off + n⟩]
  | 0, _ => rfl
  | n + 1, off => by
    change ⟨aid, off⟩ :: placesFrom aid (off + 1) (n + 1) = _
    rw [placesFrom_snoc aid n (off + 1), show off + 1 + n = off + (n + 1) by
      omega]
    rfl

/-- Element `i` from the byte `off` is at `off + i`. -/
theorem element_place {aid : AllocId} {off i : Nat} (h : off + i < 2 ^ 64) :
    x86ElementPlace ⟨some aid, UInt64.ofNat off, .isize⟩ i =
      some ⟨aid, off + i⟩ := by
  unfold x86ElementPlace ptrWrappingAdd
  dsimp only
  rw [Nat.mul_one, toNat_uint64_ofNat_lt (show off < 2 ^ 64 by omega),
    toNat_uint64_ofNat_lt h]

/-- The places that the mask selects. -/
theorem masked_places {aid : AllocId} {off r : Nat} (hr : r < 64)
    (h : off + r ≤ 2 ^ 64) :
    ((List.range 64).filterMap fun i =>
      if Nat.beq (x86Bit (lowMask r) i) 0 then none
      else x86ElementPlace ⟨some aid, UInt64.ofNat off, .isize⟩ i) =
        placesFrom aid off r := by
  have hall : ∀ n, n ≤ 64 → ((List.range n).filterMap fun i =>
      if Nat.beq (x86Bit (lowMask r) i) 0 then none
      else x86ElementPlace ⟨some aid, UInt64.ofNat off, .isize⟩ i) =
        placesFrom aid off (min n r) := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.zero_min]; rfl
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.filterMap_append, ih (by omega),
        List.filterMap_cons, lowMask_bits r hr n (by omega)]
      cases Nat.decLt n r with
      | isTrue hlt =>
        rw [nat_blt_true hlt, Nat.min_eq_left (by omega),
          Nat.min_eq_left (by omega), placesFrom_snoc,
          element_place (by omega)]
        rfl
      | isFalse hge =>
        rw [show Nat.blt n r = false from bool_eq_false_of_ne_true fun hb =>
            hge ((nat_blt_iff _ _).mp hb), Nat.min_eq_right (by omega),
          Nat.min_eq_right (by omega)]
        exact List.append_nil _
  rw [hall 64 (Nat.le_refl _), Nat.min_eq_right (by omega)]

/-- The accesses in the borrow trees. -/
theorem access_places {aid : AllocId} {tag : Nat} {kind : MiriAccessKind} :
    ∀ {n off : Nat} {st : StateTb} {tb : MiriTbState}, st.memTags = [] →
      accessBytes aid tag kind off n st.tbState = .ok tb →
      tbAccessPlaces kind (some tag) 1 (placesFrom aid off n) st =
        .ok { st with tbState := tb }
  | 0, _, _, _, _, h => by cases h; rfl
  | n + 1, off, st, tb, hm, h => by
    unfold accessBytes at h
    cases h1 : miriPerformRangedAccess st.tbState aid tag off 1 kind
        .visitChildrenOfAccessed with
    | err _ _ => rw [h1] at h; cases h
    | ok tb1 =>
      rw [h1] at h
      dsimp only [placesFrom, tbAccessPlaces, tbAccessMem]
      rw [h1]
      dsimp only
      have hrest := access_places (st := { st with tbState := tb1 }) hm h
      cases kind with
      | read => exact hrest
      | write =>
        dsimp only
        rw [show tbClearMemTagsRange aid off 1 st.memTags = st.memTags by
          rw [hm]
          rfl]
        exact hrest

section

variable {s : Buf} (h : s.Valid) (x : Allocation) {bs : List UInt8}

include h

/-- One byte of the slice. -/
theorem read_byte (hbs : bs.length = s.len) {p : Nat} (hp : p < s.len) :
    ∃ b, readBytes (withAlloc (s.mem bs) x) ⟨s.a.allocId, s.off + p⟩ 1 0 =
      .ok [.init b none] := by
  have hb := h.bounds
  have hread := readBytes_ok_of_alloc (m := withAlloc (s.mem bs) x)
    (place := ⟨s.a.allocId, s.off + p⟩) (size := 1) (alignLog2 := 0)
    (find_slice h x) h.live (by
      unfold isInBounds
      rw [bytes_length h hbs]
      exact Nat.ble_eq_true_of_le (by dsimp only; omega)) (isAligned_zero _ _)
  refine ⟨bs[p], hread.trans (congrArg Except.ok ?_)⟩
  refine (part h hbs (p := p) (n := 1) (by omega)).trans ?_
  rw [List.drop_eq_getElem_cons (by omega)]
  rfl

/-- The masked load of the `r` bytes at `p`. -/
theorem masked_load (hbs : bs.length = s.len) {p r : Nat} (hr : r < 64)
    (hp : p + r ≤ s.len) : ∃ bytes, x86MaskedLoad (withAlloc (s.mem bs) x)
      (lowMask r) ⟨some s.a.allocId, UInt64.ofNat (s.off + p), .isize⟩ 64 =
        .ok bytes := by
  have hsmall := h.small
  have hall : ∀ n, n ≤ 64 → ∃ bytes, x86MaskedLoad (withAlloc (s.mem bs) x)
      (lowMask r) ⟨some s.a.allocId, UInt64.ofNat (s.off + p), .isize⟩ n =
        .ok bytes := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], rfl⟩
    | succ n ih =>
      intro hn
      let ⟨bytes, hbytes⟩ := ih (by omega)
      unfold x86MaskedLoad
      rw [hbytes, lowMask_bits r hr n (by omega)]
      dsimp only
      cases Nat.decLt n r with
      | isTrue hlt =>
        let ⟨b, hb⟩ := read_byte h x hbs (p := p + n) (by omega)
        rw [nat_blt_true hlt, element_place (by omega)]
        dsimp only [Bool.not]
        rw [ite_false_of (fun h => nomatch h), Nat.add_assoc, hb]
        exact ⟨_, rfl⟩
      | isFalse hge =>
        rw [show Nat.blt n r = false from bool_eq_false_of_ne_true fun hb =>
            hge ((nat_blt_iff _ _).mp hb)]
        exact ⟨_, rfl⟩
  exact hall 64 (Nat.le_refl _)

/-- The masked store to the `r` bytes at `p`. -/
theorem masked_store (hbs : bs.length = s.len) {p r : Nat} {a : List Val}
    (hr : r < 64) (hp : p + r ≤ s.len) :
    ∃ bs', bs'.length = s.len ∧ x86MaskedStore (withAlloc (s.mem bs) x)
      (lowMask r) ⟨some s.a.allocId, UInt64.ofNat (s.off + p), .isize⟩ a 64 =
        .ok (withAlloc (s.mem bs') x) := by
  have hsmall := h.small
  have hall : ∀ n, n ≤ 64 → ∃ bs', bs'.length = s.len ∧
      x86MaskedStore (withAlloc (s.mem bs) x) (lowMask r)
        ⟨some s.a.allocId, UInt64.ofNat (s.off + p), .isize⟩ a n =
          .ok (withAlloc (s.mem bs') x) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨bs, hbs, rfl⟩
    | succ n ih =>
      intro hn
      let ⟨bs', hbs', hstore⟩ := ih (by omega)
      unfold x86MaskedStore
      rw [hstore, lowMask_bits r hr n (by omega)]
      dsimp only
      cases Nat.decLt n r with
      | isTrue hlt =>
        have hin : p + n + [UInt8.ofNat (x86Byte a n)].length ≤ s.len := by
          change p + n + 1 ≤ s.len
          omega
        rw [nat_blt_true hlt, element_place (by omega)]
        dsimp only [Bool.not]
        rw [ite_false_of (fun h => nomatch h), Nat.add_assoc]
        exact ⟨_, (splice_length (by rw [hbs']; exact hin)).trans hbs',
          write h x hbs' hin (fun h => nomatch h)⟩
      | isFalse hge =>
        rw [show Nat.blt n r = false from bool_eq_false_of_ne_true fun hb =>
            hge ((nat_blt_iff _ _).mp hb)]
        exact ⟨bs', hbs', rfl⟩
  exact hall 64 (Nat.le_refl _)

end

/-! ## The slice and the range of the loop in memory -/

/-- The pointer to byte `p` of the slice. -/
noncomputable abbrev Buf.ptr (s : Buf) (p : Nat) : PtrVal :=
  ⟨some s.a.allocId, UInt64.ofNat (s.off + p), .isize⟩

/-- The allocation of the range `lo..hi` of the loop. -/
noncomputable abbrev Buf.loopVar (s : Buf) (lo hi : Nat) : Allocation :=
  slotOf s.given 3 (rangeBytes lo hi)

section

variable {s : Buf} (h : s.Valid) (x : Allocation) {bs : List UInt8}

include h

theorem ptr_slice (hbs : bs.length = s.len) {p : Nat} (hp : p ≤ s.len) :
    ptrAddInMem (withAlloc (s.mem bs) x) 1 (s.ptr 0) p = .ok (s.ptr p) := by
  have hb := h.bounds
  have hsmall := h.small
  have hshort := h.short
  unfold ptrAddInMem
  dsimp only
  rw [Nat.mul_one, nat_blt_true (Nat.lt_of_le_of_lt hp hshort), find_slice h x]
  dsimp only
  rw [toNat_uint64_ofNat_lt (show s.off + 0 < 2 ^ 64 by omega),
    bytes_length h hbs, show (s.holding bs).live = true from h.live,
    Nat.ble_eq_true_of_le (show s.off + 0 + p ≤ s.a.bytes.length by omega)]
  rfl

/-- The load of the 64 bytes at `p`. -/
theorem load_chunk (hbs : bs.length = s.len) {p : Nat} (hp : p + 64 ≤ s.len) :
    ∃ v, checkValV2 v vec = true ∧
      execCoreCallOpWithMemOutcome (withAlloc (s.mem bs) x)
        (.ptrReadUnaligned .shared vec) [(.rawPtr .shared vec, .ptr (s.ptr p))]
        vec = .ok v (withAlloc (s.mem bs) x) := by
  have hb := h.bounds
  have hsmall := h.small
  have hoff : (UInt64.ofNat (s.off + p)).toNat = s.off + p :=
    toNat_uint64_ofNat_lt (show s.off + p < 2 ^ 64 by omega)
  have hlen : ((bs.drop p).take 64).length = 8 * 8 := by
    rw [List.length_take, List.length_drop]
    omega
  exact ⟨_, valid_vector (n := 8) rfl (unpack_length 8 _),
    load (n := 8) (a := 6) (alloc := s.holding bs) rfl (find_slice h x) h.live
      (by
        unfold isInBounds
        rw [bytes_length h hbs, hoff]
        exact Nat.ble_eq_true_of_le (by omega))
      (by rw [hoff]; exact part h hbs hp)⟩

/-- The store of a vector to the 64 bytes at `p`. -/
theorem store_chunk (hbs : bs.length = s.len) {p : Nat} (hp : p + 64 ≤ s.len)
    {v : Val} (hv : checkValV2 v vec = true) :
    ∃ bs', bs'.length = s.len ∧
      execCoreCallOpWithMemOutcome (withAlloc (s.mem bs) x)
        (.ptrWriteUnaligned vec) [(.rawPtr .mut vec, .ptr (s.ptr p)), (vec, v)]
        .unit = .ok .unit (withAlloc (s.mem bs') x) := by
  have hb := h.bounds
  have hsmall := h.small
  have hoff : (UInt64.ofNat (s.off + p)).toNat = s.off + p :=
    toNat_uint64_ofNat_lt (show s.off + p < 2 ^ 64 by omega)
  let ⟨xs, he, hxs⟩ := vector_of_valid hv
  have hlen : (pack xs).length = 64 := by
    rw [← plain_len, packed_length, hxs]
  subst he
  have hin : p + (pack xs).length ≤ s.len := by rw [hlen]; exact hp
  exact ⟨splice bs p (pack xs),
    (splice_length (by rw [hbs]; exact hin)).trans hbs,
    store_bits (.simd rfl) hv (encode_vector rfl hxs) (by
      rw [hoff]
      exact write h x hbs hin fun hn => by
        rw [hn] at hlen
        cases hlen)⟩

omit x

/-- The range in memory. -/
theorem is_range {lo hi : Nat} (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    IsRange (withAlloc (s.mem bs) (s.loopVar lo hi)) s.given.nextAllocId
      (s.loopVar lo hi) lo hi where
  find := find_new h _ rfl
  live := rfl
  writable := rfl
  align := rfl
  bytes := rfl
  start := hlo
  end_ := hhi

/-- `next` replaces the start of the range. -/
theorem range_after {lo hi : Nat} :
    IsRange.after (withAlloc (s.mem bs) (s.loopVar lo hi)) (s.loopVar lo hi)
      lo = withAlloc (s.mem bs) (s.loopVar (lo + 1) hi) := by
  unfold IsRange.after spliced
  dsimp only
  rw [replace_new h rfl rfl]
  rfl

/-- The memory after the loop. -/
theorem range_ended {lo hi : Nat} :
    Locals.ended (withAlloc (s.mem bs) (s.loopVar lo hi)) (s.loopVar lo hi) =
      withAlloc (s.mem bs) { s.loopVar lo hi with live := false } := by
  unfold Locals.ended
  rw [replace_new h rfl rfl]
  rfl

end

/-! ## The masked operations under Tree Borrows -/

section

variable {s : Buf} (h : s.Valid) {x : Allocation} {bs : List UInt8}
  {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {F : List MiriFrameProtectors} {ops : List Op} {st : StateTb}
  {i tag r p : Nat} {d : LocalId} {recv : MiriTypeFacts}

include h

theorem masked_load_call (hbs : bs.length = s.len) (hr : r < 64)
    (hp : p + r ≤ s.len) (hmem : st.mem = withAlloc (s.mem bs) x)
    (htags : st.memTags = [])
    (hrun : Runs spans root tags st.tbState F (.access i tag .read :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨s.a.allocId, s.off + p, r⟩) :
    ∃ v tb, checkValV2 v vec = true ∧
      execCoreCallTb {} d recv st (.x86 .mm512MaskzLoaduEpi8)
        [(.int .i64 false, u64 (lowMask r)),
          (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))]
        [.none, .ptrTag (some (tagsFrom (root s.a.allocId) tags tag))] vec [] =
          (.ok v st.mem, .none, { st with tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  have hsmall := h.small
  have hbits : (BitVec.ofNat 128 (lowMask r)).toNat = lowMask r :=
    usize_bits (lowMask_lt hr)
  let ⟨bytes, hbytes⟩ := masked_load h x hbs hr hp
  rw [← hmem] at hbytes
  let ⟨tb, hacc, hrun'⟩ := hrun.bytes hi
  rw [hspan] at hacc
  have hplaces : tbRawAccesses? (.x86 .mm512MaskzLoaduEpi8)
      [(.int .i64 false, u64 (lowMask r)),
        (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))]
      [.none, .ptrTag (some (tagsFrom (root s.a.allocId) tags tag))] =
        some (.read, some (tagsFrom (root s.a.allocId) tags tag), 1,
          (List.range 64).filterMap fun i =>
            if Nat.beq (x86Bit (BitVec.ofNat 128 (lowMask r)).toNat i) 0
            then none else x86ElementPlace (s.ptr p) i) := rfl
  rw [hbits, masked_places hr (by omega)] at hplaces
  let f : Nat → Nat := fun i =>
    match Trusted.MirSemantics.getElem? bytes i with
    | some byte => byte
    | none => 0
  have hexec : execX86OpV2 st.mem .mm512MaskzLoaduEpi8
      [(.int .i64 false, u64 (lowMask r)),
        (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))] vec =
          .ok (x86OfBytes .m512i f, st.mem) := by
    have hadm : x86OpAdmitted .mm512MaskzLoaduEpi8
        [(.int .i64 false, u64 (lowMask r)),
          (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))] vec = true := by
      change (checkValV2 (u64 (lowMask r)) (.int .i64 false) && true && true) =
        true
      rw [u64_valid (lowMask_lt hr)]
      rfl
    unfold execX86OpV2
    rw [hadm]
    change (match x86MaskedLoad st.mem (BitVec.ofNat 128 (lowMask r)).toNat
        (s.ptr p) 64 with
      | .ok bytes => (.ok (x86OfBytes .m512i fun i =>
          match Trusted.MirSemantics.getElem? bytes i with
          | some byte => byte
          | none => 0, st.mem) : Except FaultKind (Val × MemoryState))
      | .error e => .error e) = _
    rw [hbits, hbytes]
  have hcall : execCoreCallOpWithMemOutcome st.mem (.x86 .mm512MaskzLoaduEpi8)
      [(.int .i64 false, u64 (lowMask r)),
        (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))] vec =
          .ok (x86OfBytes .m512i f) st.mem := by
    have hcall : execCoreCallOpWithMemOutcome st.mem (.x86 .mm512MaskzLoaduEpi8)
        [(.int .i64 false, u64 (lowMask r)),
          (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))] vec =
      match execX86OpV2 st.mem .mm512MaskzLoaduEpi8
          [(.int .i64 false, u64 (lowMask r)),
            (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))] vec with
      | .ok (v, m) => .ok v m
      | .error k => .fault k := rfl
    rw [hcall, hexec]
  refine ⟨x86OfBytes .m512i f, tb, Anneal.Simd.X86Ops.ofBytes_ok .m512i f, ?_,
    hrun'⟩
  have hop : execCoreCallTb {} d recv st (.x86 .mm512MaskzLoaduEpi8)
      [(.int .i64 false, u64 (lowMask r)),
        (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))]
      [.none, .ptrTag (some (tagsFrom (root s.a.allocId) tags tag))] vec [] =
    execRawAccessTb st (.x86 .mm512MaskzLoaduEpi8)
      [(.int .i64 false, u64 (lowMask r)),
        (.rawPtr .shared (.int .i8 true), .ptr (s.ptr p))]
      [.none, .ptrTag (some (tagsFrom (root s.a.allocId) tags tag))] vec := rfl
  rw [hop]
  unfold execRawAccessTb
  rw [hplaces]
  dsimp only
  rw [hcall]
  dsimp only
  rw [access_places htags hacc]

theorem masked_store_call (hbs : bs.length = s.len) (hr : r < 64)
    (hp : p + r ≤ s.len) {v : Val} (hv : checkValV2 v vec = true)
    (hmem : st.mem = withAlloc (s.mem bs) x) (htags : st.memTags = [])
    (hrun : Runs spans root tags st.tbState F (.access i tag .write :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨s.a.allocId, s.off + p, r⟩) :
    ∃ bs' tb, bs'.length = s.len ∧
      execCoreCallTb {} d recv st (.x86 .mm512MaskStoreuEpi8)
        [(.rawPtr .mut (.int .i8 true), .ptr (s.ptr p)),
          (.int .i64 false, u64 (lowMask r)), (vec, v)]
        [.ptrTag (some (tagsFrom (root s.a.allocId) tags tag)), .none, .none]
        .unit [] =
          (.ok .unit (withAlloc (s.mem bs') x), .none,
            { st with tbState := tb, mem := withAlloc (s.mem bs') x }) ∧
      Runs spans root tags tb F ops := by
  have hsmall := h.small
  have hbits : (BitVec.ofNat 128 (lowMask r)).toNat = lowMask r :=
    usize_bits (lowMask_lt hr)
  let ⟨xs, he, _⟩ := vector_of_valid hv
  subst he
  let args : List (MirTy × Val) := [
    (.rawPtr .mut (.int .i8 true), .ptr (s.ptr p)),
    (.int .i64 false, u64 (lowMask r)), (vec, vector xs)]
  let argTags : List TbTagVal :=
    [.ptrTag (some (tagsFrom (root s.a.allocId) tags tag)), .none, .none]
  let ⟨bs', hbs', hstore⟩ :=
    masked_store h x (a := xs.map lane) hbs hr hp
  rw [← hmem] at hstore
  let ⟨tb, hacc, hrun'⟩ := hrun.bytes hi
  rw [hspan] at hacc
  have hplaces : tbRawAccesses? (.x86 .mm512MaskStoreuEpi8) args argTags =
      some (.write, some (tagsFrom (root s.a.allocId) tags tag), 1,
        (List.range 64).filterMap fun i =>
          if Nat.beq (x86Bit (BitVec.ofNat 128 (lowMask r)).toNat i) 0
          then none else x86ElementPlace (s.ptr p) i) := rfl
  rw [hbits, masked_places hr (by omega)] at hplaces
  have hexec : execX86OpV2 st.mem .mm512MaskStoreuEpi8 args .unit =
      .ok (.unit, withAlloc (s.mem bs') x) := by
    have hadm : x86OpAdmitted .mm512MaskStoreuEpi8 args .unit = true := by
      change (checkValV2 (u64 (lowMask r)) (.int .i64 false) &&
        (checkValV2 (vector xs) vec && true) && true) = true
      rw [u64_valid (lowMask_lt hr), hv]
      rfl
    unfold execX86OpV2
    rw [hadm]
    change (match x86MaskedStore st.mem (BitVec.ofNat 128 (lowMask r)).toNat
        (s.ptr p) (xs.map lane) 64 with
      | .ok m => (.ok (.unit, m) : Except FaultKind (Val × MemoryState))
      | .error e => .error e) = _
    rw [hbits, hstore]
  have hcall : execCoreCallOpWithMemOutcome st.mem (.x86 .mm512MaskStoreuEpi8)
      args .unit = .ok .unit (withAlloc (s.mem bs') x) := by
    have hcall : execCoreCallOpWithMemOutcome st.mem
        (.x86 .mm512MaskStoreuEpi8) args .unit =
      match execX86OpV2 st.mem .mm512MaskStoreuEpi8 args .unit with
      | .ok (v, m) => .ok v m
      | .error k => .fault k := rfl
    rw [hcall, hexec]
  refine ⟨bs', tb, hbs', ?_, hrun'⟩
  have hop : execCoreCallTb {} d recv st (.x86 .mm512MaskStoreuEpi8) args
      argTags .unit [] =
    execRawAccessTb st (.x86 .mm512MaskStoreuEpi8) args argTags .unit := rfl
  refine hop.trans ?_
  unfold execRawAccessTb
  rw [hplaces]
  dsimp only
  rw [hcall]
  dsimp only
  rw [access_places htags hacc]

end

end Kernel
