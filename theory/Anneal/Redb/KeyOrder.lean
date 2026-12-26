-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Decode
public import Anneal.Redb.Contents
public import Anneal.InitLemmas
public import Anneal.MirWp.Scalars
public import Trusted.MirSemantics
import Anneal.MirWp.V2Memory.Refs

@[expose] public section

namespace Anneal.Redb.KeyOrder

open Trusted.MirSemantics Anneal.InitLemmas

/-!
Concrete comparisons for redb c64caaa41b960e0daa5bb3e06e91f88387c39dda,
src/types.rs:541-562 and 940-992. Both orders are total on valid keys.
Rust's u64 comparison requires both keys to be eight bytes wide.
The byte-slice comparison reads only the common-length prefix. Valid
slices of plain bytes suffice for these reads, even when they overlap.
-/

private theorem byte_same (x : UInt8) : byteCmp x x = .eq := by
  unfold byteCmp
  rw [nat_blt_false (Nat.le_refl _)]
  rfl

private theorem byte_less {x y : UInt8} (lt : x.toNat < y.toNat) :
    byteCmp x y = .lt := by
  unfold byteCmp
  rw [nat_blt_true lt]
  rfl

private theorem byte_greater {x y : UInt8} (lt : y.toNat < x.toNat) :
    byteCmp x y = .gt := by
  unfold byteCmp
  rw [nat_blt_false (Nat.le_of_lt lt), nat_blt_true lt]
  rfl

private theorem strip (x : UInt8) (xs ys : Bytes) :
    byteListCmp (x :: xs) (x :: ys) = byteListCmp xs ys := by
  rw [byteListCmp, byte_same]

private theorem self_cmp (xs : Bytes) : byteListCmp xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [strip, ih]

private theorem cmp_cases (xs ys : Bytes) :
    (byteListCmp xs ys = .lt ∧ byteListCmp ys xs = .gt) ∨ xs = ys ∨
      (byteListCmp xs ys = .gt ∧ byteListCmp ys xs = .lt) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | cons y ys =>
      cases Nat.lt_or_ge x.toNat y.toNat with
      | inl lt =>
        rw [byteListCmp, byteListCmp, byte_less lt, byte_greater lt]
        exact Or.inl ⟨rfl, rfl⟩
      | inr le =>
        cases Nat.lt_or_eq_of_le le with
        | inl gt =>
          rw [byteListCmp, byteListCmp, byte_greater gt, byte_less gt]
          exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | inr eq =>
          have e := u8_eq_of_toNat_eq eq
          subst y
          rw [strip, strip]
          cases ih ys with
          | inl less => exact Or.inl less
          | inr rest =>
            cases rest with
            | inl same => subst ys; exact Or.inr (Or.inl rfl)
            | inr greater => exact Or.inr (Or.inr greater)

private theorem first_le {x y : UInt8} {xs ys : Bytes}
    (h : byteListCmp (x :: xs) (y :: ys) = .lt) : x.toNat ≤ y.toNat := by
  cases Nat.lt_or_ge y.toNat x.toNat with
  | inr le => exact le
  | inl gt => rw [byteListCmp, byte_greater gt] at h; cases h

private theorem cmp_trans {xs ys zs : Bytes} (a : byteListCmp xs ys = .lt)
    (b : byteListCmp ys zs = .lt) : byteListCmp xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases a
    | cons y ys =>
      cases zs with
      | nil => cases b
      | cons _ _ => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases a
    | cons y ys =>
      cases zs with
      | nil => cases b
      | cons z zs =>
        have xy := first_le a
        have yz := first_le b
        cases Nat.lt_or_eq_of_le (Nat.le_trans xy yz) with
        | inl lt => rw [byteListCmp, byte_less lt]
        | inr eq =>
          have xz := u8_eq_of_toNat_eq eq
          subst z
          have e := u8_eq_of_toNat_eq (Nat.le_antisymm xy yz)
          subst y
          rw [strip] at a b
          rw [strip]
          exact ih a b

noncomputable def lex (xs ys : Bytes) : Bool :=
  match byteListCmp xs ys with
  | .lt => true
  | _ => false

private theorem lex_iff {xs ys : Bytes} :
    lex xs ys = true ↔ byteListCmp xs ys = .lt := by
  unfold lex
  cases byteListCmp xs ys with
  | lt => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | eq => exact ⟨(fun h => by cases h), fun h => by cases h⟩
  | gt => exact ⟨(fun h => by cases h), fun h => by cases h⟩

private theorem le_cases {xs ys : Bytes} (h : lex ys xs = false) :
    byteListCmp xs ys = .lt ∨ xs = ys := by
  cases cmp_cases xs ys with
  | inl less => exact Or.inl less.1
  | inr rest =>
    cases rest with
    | inl same => exact Or.inr same
    | inr greater =>
      rw [lex_iff.mpr greater.2] at h
      cases h

/-- Lexicographic comparison of unsigned bytes, including prefix keys. -/
noncomputable def byteSlices : KeyOrder where
  lt := lex
  irrefl x := by unfold lex; rw [self_cmp]
  asymm x y lt := by
    have xy := lex_iff.mp lt
    cases cmp_cases x y with
    | inl less => unfold lex; rw [less.2]
    | inr rest =>
      cases rest with
      | inl same => subst y; rw [self_cmp] at xy; cases xy
      | inr gt => rw [gt.1] at xy; cases xy
  le_lt x y z le lt := by
    cases le_cases le with
    | inl less => exact lex_iff.mpr (cmp_trans less (lex_iff.mp lt))
    | inr same => subst y; exact lt
  lt_le x y z lt le := by
    cases le_cases le with
    | inl less => exact lex_iff.mpr (cmp_trans (lex_iff.mp lt) less)
    | inr same => subst z; exact lt

theorem byte_lt {xs ys : Bytes} :
    byteSlices.lt xs ys = true ↔ byteListCmp xs ys = .lt := lex_iff

theorem byte_equiv {xs ys : Bytes} :
    equivalent byteSlices xs ys = true ↔ xs = ys := by
  constructor
  · intro eq
    unfold equivalent at eq
    cases cmp_cases xs ys with
    | inl less => rw [byte_lt.mpr less.1] at eq; cases eq
    | inr rest =>
      cases rest with
      | inl same => exact same
      | inr gt =>
        rw [byte_lt.mpr gt.2] at eq
        cases h : byteSlices.lt xs ys <;> rw [h] at eq <;> cases eq
  · intro same
    subst ys
    unfold equivalent
    rw [byteSlices.irrefl xs]
    rfl

/-- The dispatcher's eight-byte unrolling agrees with the structural
comparison at every input length. -/
theorem unroll : ∀ xs ys, byteListCmp8 xs ys = byteListCmp xs ys
  | a :: b :: c :: d :: e :: f :: g :: h :: xs,
    i :: j :: k :: l :: m :: n :: o :: p :: ys => by
    rw [byteListCmp8, byteListCmp, byteListCmp, byteListCmp, byteListCmp,
      byteListCmp, byteListCmp, byteListCmp, byteListCmp, unroll xs ys]
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [_, _, _, _, _, _, _] => rfl

private theorem min_left {a b : Nat} (le : a ≤ b) : Nat.min a b = a := by
  change (if a ≤ b then a else b) = a
  rw [ite_eq_left le]

private theorem min_right {a b : Nat} (gt : b < a) : Nat.min a b = b := by
  change (if a ≤ b then a else b) = b
  rw [ite_eq_right (Nat.not_le_of_lt gt)]

private theorem min_succ (a b : Nat) : Nat.min (a + 1) (b + 1) = Nat.min a b + 1 := by
  cases Nat.lt_or_ge b a with
  | inl h => rw [min_right h, min_right (Nat.succ_lt_succ h)]
  | inr h => rw [min_left h, min_left (Nat.succ_le_succ h)]

open Trusted.MirAst

noncomputable def natOrder (a b : Nat) : OrderingVal :=
  cmpOrderingOfInt (Int.ofNat a) (Int.ofNat b)

private theorem nat_less {x y : Nat} (lt : x < y) : natOrder x y = .less := by
  unfold natOrder cmpOrderingOfInt
  rw [decide_eq_true ((int_ofNat_lt_iff x y).mpr lt)]
  rfl

private theorem nat_equal (x : Nat) : natOrder x x = .equal := by
  unfold natOrder cmpOrderingOfInt
  rw [decide_eq_false (fun lt => Nat.lt_irrefl x ((int_ofNat_lt_iff x x).mp lt)),
    decide_eq_true (Eq.refl (Int.ofNat x))]
  rfl

private theorem nat_greater {x y : Nat} (gt : y < x) : natOrder x y = .greater := by
  unfold natOrder cmpOrderingOfInt
  have ne : Int.ofNat x ≠ Int.ofNat y := by
    intro eq
    have e : x = y := Int.ofNat.inj eq
    subst y
    exact Nat.lt_irrefl x gt
  rw [decide_eq_false (fun lt => Nat.lt_asymm gt ((int_ofNat_lt_iff x y).mp lt)),
    decide_eq_false ne]
  rfl

private theorem nat_succ (x y : Nat) : natOrder (x + 1) (y + 1) = natOrder x y := by
  cases Nat.lt_or_ge x y with
  | inl h => rw [nat_less h, nat_less (Nat.succ_lt_succ h)]
  | inr h =>
    cases Nat.lt_or_eq_of_le h with
    | inl gt => rw [nat_greater gt, nat_greater (Nat.succ_lt_succ gt)]
    | inr e => subst y; rw [nat_equal, nat_equal]

def ordering : ByteCmp → OrderingVal
  | .lt => .less
  | .gt => .greater
  | .eq => .equal

def tie (c : ByteCmp) (fallback : OrderingVal) : OrderingVal :=
  match c with
  | .lt => .less
  | .gt => .greater
  | .eq => fallback

private theorem prefix_order (xs ys : Bytes) :
    let n := Nat.min xs.length ys.length
    tie (byteListCmp (xs.take n) (ys.take n)) (natOrder xs.length ys.length) =
      ordering (byteListCmp xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact nat_less (Nat.succ_pos _)
  | cons x xs ih =>
    cases ys with
    | nil => exact nat_greater (Nat.succ_pos _)
    | cons y ys =>
      dsimp only
      change tie (byteListCmp ((x :: xs).take (Nat.min (xs.length + 1) (ys.length + 1)))
          ((y :: ys).take (Nat.min (xs.length + 1) (ys.length + 1))))
        (natOrder (xs.length + 1) (ys.length + 1)) = _
      rw [min_succ, List.take_succ_cons, List.take_succ_cons, nat_succ, byteListCmp, byteListCmp]
      cases byteCmp x y with
      | lt => rfl
      | gt => rfl
      | eq => exact ih ys

/-- If the permitted prefix reads yield the two decoded keys' prefixes,
the MIR operation compares the full keys and preserves the memory. -/
theorem exec_byte_cmp (m : MemoryState) (l r : PtrVal × UInt64) (xs ys : Bytes)
    (hx : l.2.toNat = xs.length) (hy : r.2.toNat = ys.length)
    (a : byteCmpRead m l.1 (Nat.min xs.length ys.length) =
      .ok (xs.take (Nat.min xs.length ys.length)))
    (b : byteCmpRead m r.1 (Nat.min xs.length ys.length) =
      .ok (ys.take (Nat.min xs.length ys.length))) :
    execByteCmp m .cmp l r .ordering = .ok (.ordering (ordering (byteListCmp xs ys)), m) := by
  dsimp only [execByteCmp, byteCmpReadSize]
  rw [hx, hy, a, b]
  dsimp only
  rw [unroll]
  exact congrArg (fun o => Except.ok (Val.ordering o, m)) (prefix_order xs ys)

/-- A valid shared slice whose contents have no symbolic pointer provenance.
Only the slice at the given offset is constrained. A valid empty slice
may have no backing allocation. -/
structure PlainSlice (m : MemoryState) (s : PtrVal × UInt64) (xs : Bytes) : Prop where
  valid : refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr s.1 s.2) = .ok ()
  size : s.2.toNat = xs.length
  contents : ∀ aid a, s.1.allocId = some aid → findAllocation aid m.allocations = some a →
    (a.bytes.drop s.1.offsetBytes.toNat).take s.2.toNat =
      xs.map (fun x => .init x none)

private theorem plain_prefix (xs : Bytes) (n : Nat) :
    let bs := (xs.map (fun x => AllocByte.init x none)).take n
    anyByteHasProv bs = false ∧ initBytes? bs = some (xs.take n) := by
  induction n generalizing xs with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs =>
      refine ⟨(ih xs).1, ?_⟩
      dsimp only [List.map, List.take, initBytes?]
      rw [(ih xs).2]

open Anneal.MirWp in
theorem PlainSlice.read {m : MemoryState} {s : PtrVal × UInt64} {xs : Bytes}
    (h : PlainSlice m s xs) {n : Nat} (le : n ≤ xs.length) :
    byteCmpRead m s.1 n = .ok (xs.take n) := by
  rw [← h.size] at le
  cases n with
  | zero => rfl
  | succ n =>
    let ⟨_, _, empty, backed⟩ := sliceFromRawPartsCheck_u8_inv
      (sliceCheck_of_refValidInMem h.valid)
    cases e : s.1.allocId with
    | none =>
      rw [(empty e).2] at le
      exact False.elim (Nat.not_succ_le_zero _ le)
    | some aid =>
      let ⟨a, found, live, bound, _, _⟩ := backed aid e
      have read := readBytes_ok_of_alloc (m := m) (place := ⟨aid, s.1.offsetBytes.toNat⟩)
        (size := n + 1) found live
        (nat_ble_true (Nat.le_trans (Nat.add_le_add_left le _) bound))
        (isAligned_zero a _)
      dsimp only at read
      rw [← V2Memory.Internal.list_take_take_le _ _ _ le, h.contents aid a e found] at read
      unfold byteCmpRead
      rw [ite_bool_false (show Nat.beq (n + 1) 0 = false from rfl), e]
      dsimp only
      rw [read]
      dsimp only
      rw [(plain_prefix xs (n + 1)).1, (plain_prefix xs (n + 1)).2]
      rfl

/-- The direct slice comparison in redb's byte-key implementation returns
lexicographic order and leaves the caller's memory unchanged. -/
theorem exec_byte_slice_cmp {m : MemoryState} {l r : PtrVal × UInt64} {xs ys : Bytes}
    (left : PlainSlice m l xs) (right : PlainSlice m r ys) :
    execCoreCallOpWithMemOutcome m (.byteSliceCmp .cmp false)
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr l.1 l.2),
       (.ref .shared (.slice (.int .i8 false)), .slicePtr r.1 r.2)] .ordering =
      .ok (.ordering (ordering (byteListCmp xs ys))) m := by
  have bounds : Nat.min xs.length ys.length ≤ xs.length ∧
      Nat.min xs.length ys.length ≤ ys.length := by
    cases Nat.lt_or_ge ys.length xs.length with
    | inl gt => rw [min_right gt]; exact ⟨Nat.le_of_lt gt, Nat.le_refl _⟩
    | inr le => rw [min_left le]; exact ⟨Nat.le_refl _, le⟩
  have cmp := exec_byte_cmp m l r xs ys left.size right.size
    (left.read bounds.1) (right.read bounds.2)
  change CoreCallOutcome.ofExcept (match byteCmpSlice m false
      (.ref .shared (.slice (.int .i8 false)), .slicePtr l.1 l.2), byteCmpSlice m false
      (.ref .shared (.slice (.int .i8 false)), .slicePtr r.1 r.2) with
    | .error k, _ | _, .error k => .error k
    | .ok a, .ok b => execByteCmp m .cmp a b .ordering) = _
  dsimp only [byteCmpSlice]
  rw [left.valid, right.valid]
  dsimp only
  rw [cmp]
  rfl

/-- Extend the little-endian rank to arbitrary byte lists so the order
laws are unconditional. Only width-eight lists encode a Rust u64. -/
def littleEndian (xs : Bytes) : Nat :=
  xs.foldr (fun b n => b.toNat + 256 * n) 0

def unsigned64 : KeyOrder where
  lt x y := Nat.blt (littleEndian x) (littleEndian y)
  irrefl _ := nat_blt_false (Nat.le_refl _)
  asymm _ _ h := nat_blt_false (Nat.le_of_lt ((nat_blt_iff _ _).mp h))
  le_lt _ _ _ le lt :=
    nat_blt_true (Nat.lt_of_le_of_lt ((nat_blt_false_iff _ _).mp le)
      ((nat_blt_iff _ _).mp lt))
  lt_le _ _ _ lt le :=
    nat_blt_true (Nat.lt_of_lt_of_le ((nat_blt_iff _ _).mp lt)
      ((nat_blt_false_iff _ _).mp le))

private theorem take_all (xs : Bytes) : xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: xs.take xs.length = x :: xs
    rw [ih]

theorem read_u64 {xs : Bytes} (width : xs.length = 8) :
    readWord xs 0 8 = some (littleEndian xs) := by
  unfold readWord
  have bound : 0 + 8 ≤ xs.length := by rw [width]; exact Nat.le_refl _
  rw [ite_eq_left bound]
  have all : xs.take 8 = xs := by rw [← width, take_all]
  change some ((xs.take 8).foldr (fun b n => b.toNat + 256 * n) 0) = _
  rw [all]
  rfl

private theorem little_bound (xs : Bytes) :
    littleEndian xs < Nat.pow 256 xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    have byte : x.toNat < 256 := x.toBitVec.toFin.isLt
    have grow : Nat.pow 256 (xs.length + 1) = Nat.pow 256 xs.length * 256 :=
      Nat.pow_succ 256 xs.length
    change x.toNat + 256 * littleEndian xs < Nat.pow 256 (xs.length + 1)
    rw [grow, Nat.mul_comm _ 256, Nat.add_comm]
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left byte _)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ih

theorem u64_bound {xs : Bytes} (width : xs.length = 8) :
    littleEndian xs < Nat.pow 2 64 := by
  have h := little_bound xs
  rw [width] at h
  exact h

theorem u64_lt {xs ys : Bytes} :
    unsigned64.lt xs ys = true ↔ littleEndian xs < littleEndian ys :=
  nat_blt_iff _ _

private theorem tail_bound (x : UInt8) (xs : Bytes) :
    littleEndian (x :: xs) < 256 * (littleEndian xs + 1) := by
  change x.toNat + 256 * littleEndian xs < _
  rw [Nat.mul_succ, Nat.add_comm x.toNat]
  exact Nat.add_lt_add_left x.toBitVec.toFin.isLt _

private theorem tail_le {x y : UInt8} {xs ys : Bytes}
    (eq : littleEndian (x :: xs) = littleEndian (y :: ys)) :
    littleEndian xs ≤ littleEndian ys := by
  cases Nat.lt_or_ge (littleEndian ys) (littleEndian xs) with
  | inr le => exact le
  | inl gt =>
    have bad : littleEndian (y :: ys) < littleEndian (x :: xs) :=
      Nat.lt_of_lt_of_le (tail_bound y ys)
        (Nat.le_trans (Nat.mul_le_mul_left 256 gt) (Nat.le_add_left _ x.toNat))
    rw [eq] at bad
    exact False.elim (Nat.lt_irrefl _ bad)

private theorem little_inj {xs ys : Bytes} (width : xs.length = ys.length)
    (eq : littleEndian xs = littleEndian ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases width
  | cons x xs ih =>
    cases ys with
    | nil => cases width
    | cons y ys =>
      have tail := Nat.le_antisymm (tail_le eq) (tail_le eq.symm)
      have e := ih (Nat.succ.inj width) tail
      subst ys
      change x.toNat + 256 * littleEndian xs = y.toNat + 256 * littleEndian xs at eq
      rw [u8_eq_of_toNat_eq (Nat.add_right_cancel eq)]

/-- On valid u64 encodings, comparison equivalence is byte equality. -/
theorem u64_equiv {xs ys : Bytes} (wx : xs.length = 8) (wy : ys.length = 8) :
    equivalent unsigned64 xs ys = true ↔ xs = ys := by
  constructor
  · intro h
    unfold equivalent at h
    cases a : unsigned64.lt xs ys with
    | true => rw [a] at h; cases h
    | false =>
      cases b : unsigned64.lt ys xs with
      | true => rw [a, b] at h; cases h
      | false =>
        exact little_inj (Eq.trans wx wy.symm)
          (Nat.le_antisymm ((nat_blt_false_iff _ _).mp b) ((nat_blt_false_iff _ _).mp a))
  · intro h
    subst ys
    unfold equivalent
    rw [unsigned64.irrefl xs]
    rfl

abbrev word (xs : Bytes) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 (littleEndian xs)⟩

def byteValue (x : UInt8) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩

private theorem array_values (xs : Bytes) :
    byteArrayVals? (xs.map byteValue) = some xs ∧ (xs.map byteValue).length = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have bound := u8_toNat_lt x
    have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
      (show Nat.pow 2 8 < Nat.pow 2 128 from by decide))
    have small : (BitVec.ofNat 128 x.toNat).toNat < Anneal.MirWp.intWidthModulus .i8 := by
      rw [toNat]
      exact bound
    have wf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ = true := by
      unfold ScalarVal.wf
      dsimp only
      rw [Anneal.MirWp.truncateBits_of_toNat_lt small]
      exact beq_self_eq_true _
    have value : UInt8.ofNat x.toNat = x := u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt bound)
    refine ⟨?_, congrArg Nat.succ ih.2⟩
    change (if true && true && ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ then
      match byteArrayVals? (xs.map byteValue) with
      | some bs => some (UInt8.ofNat (BitVec.ofNat 128 x.toNat).toNat :: bs)
      | none => none
      else none) = some (x :: xs)
    rw [wf, ih.1, toNat, value]
    rfl

private theorem decode_le (xs : Bytes) : natOfLeBytes xs = littleEndian xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [natOfLeBytes, ih]
    rfl

/-- The conversion used by redb's from_bytes, on an array of the exact
size required by u64::from_le_bytes. -/
theorem exec_from_le {xs : Bytes} (width : xs.length = 8) :
    execIntFromBytes .little .i64 false
      [(.array (.int .i8 false) 8, .array (xs.map byteValue))] (.int .i64 false) =
      .ok (word xs) := by
  have values := array_values xs
  have bound := u64_bound width
  have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
    (show Nat.pow 2 64 < Nat.pow 2 128 from by decide))
  have small : (BitVec.ofNat 128 (littleEndian xs)).toNat <
      Anneal.MirWp.intWidthModulus .i64 := by rw [toNat]; exact bound
  dsimp only [execIntFromBytes]
  rw [values.1, values.2, width]
  dsimp only [decodeUInt]
  rw [decode_le, Anneal.MirWp.truncateBits_of_toNat_lt small]
  rfl

private theorem decode_word {xs : Bytes} (width : xs.length = 8) :
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 (littleEndian xs)⟩ =
      Int.ofNat (littleEndian xs) := by
  have h := u64_bound width
  have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans h (show Nat.pow 2 64 < Nat.pow 2 128
    from by decide))
  have bounded : (BitVec.ofNat 128 (littleEndian xs)).toNat <
      Anneal.MirWp.intWidthModulus .i64 := by rw [toNat]; exact h
  rw [Anneal.MirWp.decodeScalar_unsigned_of_lt bounded, toNat]

/-- After decoding two eight-byte keys, scalar comparison orders their
numeric values. In particular, a carry between bytes changes key order
differently from lexicographic comparison. -/
theorem exec_u64_cmp {xs ys : Bytes} (wx : xs.length = 8) (wy : ys.length = 8) :
    evalBinOp .cmp (word xs) (word ys) =
      .ok (.ordering (natOrder (littleEndian xs) (littleEndian ys))) := by
  change Except.ok (Val.ordering (cmpOrderingOfInt
    (decodeScalar ⟨.i64, false, BitVec.ofNat 128 (littleEndian xs)⟩)
    (decodeScalar ⟨.i64, false, BitVec.ofNat 128 (littleEndian ys)⟩))) =
    (Except.ok _ : Except FaultKind Val)
  rw [decode_word wx, decode_word wy]
  rfl

theorem exec_byte_less (m : MemoryState) (l r : PtrVal × UInt64) (xs ys : Bytes)
    (hx : l.2.toNat = xs.length) (hy : r.2.toNat = ys.length)
    (a : byteCmpRead m l.1 (Nat.min xs.length ys.length) =
      .ok (xs.take (Nat.min xs.length ys.length)))
    (b : byteCmpRead m r.1 (Nat.min xs.length ys.length) =
      .ok (ys.take (Nat.min xs.length ys.length))) :
    execByteCmp m .cmp l r .ordering = .ok (.ordering .less, m) ↔
      byteSlices.lt xs ys = true := by
  rw [exec_byte_cmp m l r xs ys hx hy a b, byte_lt]
  cases byteListCmp xs ys with
  | lt => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | eq => exact ⟨(fun h => by cases h), fun h => by cases h⟩
  | gt => exact ⟨(fun h => by cases h), fun h => by cases h⟩

theorem exec_u64_less {xs ys : Bytes} (wx : xs.length = 8) (wy : ys.length = 8) :
    evalBinOp .cmp (word xs) (word ys) = .ok (.ordering .less) ↔
      unsigned64.lt xs ys = true := by
  rw [exec_u64_cmp wx wy, u64_lt]
  constructor
  · intro h
    cases Nat.lt_or_ge (littleEndian xs) (littleEndian ys) with
    | inl lt => exact lt
    | inr le =>
      cases Nat.lt_or_eq_of_le le with
      | inl gt => rw [nat_greater gt] at h; cases h
      | inr same => rw [same, nat_equal] at h; cases h
  · intro lt
    rw [nat_less lt]

/-- Count equal byte pairs until a mismatch or either slice ends. -/
noncomputable def common : Bytes → Bytes → Nat
  | x :: xs, y :: ys =>
    match byteCmp x y with
    | .eq => common xs ys + 1
    | _ => 0
  | _, _ => 0

/-- The byte-slice implementation uses the first distinguishing byte
of the right key only when this saves space over both original keys. -/
noncomputable def separator (xs ys : Bytes) : Bytes :=
  let n := common xs ys + 1
  if n < xs.length ∧ n < ys.length then ys.take n else xs

/-- Both order checks used by branch_separator in
src/tree_store/btree_base.rs:86-103, together with its space bound. -/
structure ValidSeparator (ord : KeyOrder) (left right sep : Bytes) : Prop where
  short : sep.length ≤ left.length
  lower : ord.lt sep left = false
  upper : ord.lt sep right = true

/-- Fixed-width keys, including u64, always use the complete left key. -/
theorem fixed_width {ord : KeyOrder} {xs ys : Bytes} (lt : ord.lt xs ys = true) :
    ValidSeparator ord xs ys xs :=
  ⟨Nat.le_refl _, ord.irrefl _, lt⟩

private theorem cons_separator (x : UInt8) (xs ys : Bytes) :
    separator (x :: xs) (x :: ys) = x :: separator xs ys := by
  have size : common (x :: xs) (x :: ys) = common xs ys + 1 := by
    rw [common, byte_same]
  unfold separator
  rw [size]
  let n := common xs ys + 1
  change (if n.succ < xs.length.succ ∧ n.succ < ys.length.succ then
    (x :: ys).take n.succ else x :: xs) =
      x :: (if n < xs.length ∧ n < ys.length then ys.take n else xs)
  cases h : decide (n < xs.length ∧ n < ys.length) with
  | true =>
    have pos := of_decide_eq_true h
    have longer : n.succ < xs.length.succ ∧ n.succ < ys.length.succ :=
      ⟨Nat.succ_lt_succ pos.1, Nat.succ_lt_succ pos.2⟩
    rw [ite_eq_left longer, ite_eq_left pos]
    rfl
  | false =>
    have neg := of_decide_eq_false h
    have longer : ¬(n.succ < xs.length.succ ∧ n.succ < ys.length.succ) :=
      fun h => neg ⟨Nat.lt_of_succ_lt_succ h.1, Nat.lt_of_succ_lt_succ h.2⟩
    rw [ite_eq_right longer, ite_eq_right neg]

private theorem distinct_separator {x y : UInt8} (xs ys : Bytes) (lt : x.toNat < y.toNat) :
    ValidSeparator byteSlices (x :: xs) (y :: ys) (separator (x :: xs) (y :: ys)) := by
  have neq : common (x :: xs) (y :: ys) = 0 := by
    rw [common, byte_less lt]
  have ordered : byteSlices.lt (x :: xs) (y :: ys) = true := by
    apply byte_lt.mpr
    rw [byteListCmp, byte_less lt]
  unfold separator
  rw [neq]
  change ValidSeparator _ _ _ (if 1 < (x :: xs).length ∧ 1 < (y :: ys).length then
    (y :: ys).take 1 else x :: xs)
  cases h : decide (1 < (x :: xs).length ∧ 1 < (y :: ys).length) with
  | false =>
    rw [ite_eq_right (of_decide_eq_false h)]
    exact fixed_width ordered
  | true =>
    have pos := of_decide_eq_true h
    rw [ite_eq_left pos]
    have ⟨small, proper⟩ := pos
    refine ⟨Nat.le_of_lt small, ?_, byte_lt.mpr ?_⟩
    · change lex [y] (x :: xs) = false
      unfold lex
      rw [byteListCmp, byte_greater lt]
    · change byteListCmp [y] (y :: ys) = .lt
      rw [strip]
      cases ys with
      | nil => exact False.elim (Nat.lt_irrefl 1 proper)
      | cons _ _ => rfl

theorem separator_valid {xs ys : Bytes} (lt : byteSlices.lt xs ys = true) :
    ValidSeparator byteSlices xs ys (separator xs ys) := by
  induction xs generalizing ys with
  | nil =>
    have empty : separator [] ys = [] := by
      unfold separator
      rw [ite_eq_right (fun h => Nat.not_lt_zero _ h.1)]
    rw [empty]
    exact fixed_width lt
  | cons x xs ih =>
    cases ys with
    | nil => cases lt
    | cons y ys =>
      have heads := first_le (byte_lt.mp lt)
      cases Nat.lt_or_eq_of_le heads with
      | inl h => exact distinct_separator xs ys h
      | inr e =>
        have same := u8_eq_of_toNat_eq e
        subst y
        have ordered := byte_lt.mp lt
        rw [strip] at ordered
        have tail := ih (byte_lt.mpr ordered)
        rw [cons_separator]
        refine ⟨Nat.succ_le_succ tail.short, ?_, byte_lt.mpr ?_⟩
        · change lex (x :: separator xs ys) (x :: xs) = false
          unfold lex
          rw [strip]
          exact tail.lower
        · rw [strip]
          exact byte_lt.mp tail.upper

/-- From extrema of two adjacent children, recover exactly the partition
predicate required by Row.join. The separator need not be a binding. -/
theorem ValidSeparator.separates {ord : KeyOrder} {a b sep : Bytes}
    (h : ValidSeparator ord a b sep) {xs ys : List Entry}
    (greatest : ∀ x, x ∈ xs → ord.lt a x.1 = false)
    (least : ∀ y, y ∈ ys → ord.lt y.1 b = false) : Separates ord xs sep ys := by
  refine ⟨?_, fun y hy => ord.lt_le sep b y.1 h.upper (least y hy)⟩
  intro x hx
  cases e : ord.lt sep x.1 with
  | false => rfl
  | true =>
    have bad := ord.lt_le sep x.1 a e (greatest x hx)
    rw [h.lower] at bad
    cases bad

/-- Separator and comparison examples on both sides of a byte carry. -/
theorem examples :
    let a : Bytes := [255, 0, 0, 0, 0, 0, 0, 0]
    let b : Bytes := [0, 1, 0, 0, 0, 0, 0, 0]
    unsigned64.lt a b = true ∧ byteSlices.lt b a = true ∧
    separator [1, 2, 3] [1, 4, 5] = [1, 4] ∧
    separator [1, 2, 3] [1, 4] = [1, 2, 3] ∧
    separator [1, 2] [1, 2, 3] = [1, 2] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Redb.KeyOrder
