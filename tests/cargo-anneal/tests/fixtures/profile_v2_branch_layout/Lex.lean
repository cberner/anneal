-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Anneal.InitLemmas
import Anneal.MirWp.Scalars
import Init.Data.List.Nat.TakeDrop
import Init.Data.UInt.Lemmas

/-!
# Byte-string key comparison

The comparator for leaf and branch keys has a strict total order. The
model of slice comparison implements that order on readable byte slices,
even when it examines only a proper prefix of one of the operands.
-/

namespace ByteKeys
open Spec Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

private theorem smaller {a b : UInt8} {xs ys : List UInt8}
    (lt : a.toNat < b.toNat) :
    byteListCmp (a :: xs) (b :: ys) = .lt := by
  rw [byteListCmp, byteCmp, nat_blt_true lt]
  rfl

private theorem greater {a b : UInt8} {xs ys : List UInt8}
    (lt : b.toNat < a.toNat) :
    byteListCmp (a :: xs) (b :: ys) = .gt := by
  rw [byteListCmp, byteCmp, nat_blt_false (Nat.le_of_lt lt), nat_blt_true lt]
  rfl

private theorem same (a : UInt8) (xs ys : List UInt8) :
    byteListCmp (a :: xs) (a :: ys) = byteListCmp xs ys := by
  rw [byteListCmp, byteCmp, nat_blt_false (Nat.le_refl _)]
  rfl

private theorem less {a b : UInt8} {xs ys : List UInt8} :
    byteListCmp (a :: xs) (b :: ys) = .lt ↔
      a.toNat < b.toNat ∨ (a = b ∧ byteListCmp xs ys = .lt) := by
  constructor
  · intro h
    cases Nat.lt_trichotomy a.toNat b.toNat with
    | inl lt => exact .inl lt
    | inr ge =>
      cases ge with
      | inl eq =>
        have e := UInt8.toNat_inj.mp eq
        cases e
        rw [same] at h
        exact .inr ⟨rfl, h⟩
      | inr gt => rw [greater gt] at h; cases h
  · intro h
    cases h with
    | inl lt => exact smaller lt
    | inr eq => rw [eq.1, same]; exact eq.2

private theorem trans {xs ys zs : List UInt8}
    (xy : byteListCmp xs ys = .lt) (yz : byteListCmp ys zs = .lt) :
    byteListCmp xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases xy
    | cons b ys => cases zs with
      | nil => cases yz
      | cons _ _ => rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases xy
    | cons b ys =>
      cases zs with
      | nil => cases yz
      | cons c zs =>
        cases less.mp xy with
        | inl lt =>
          cases less.mp yz with
          | inl gt => exact smaller (Nat.lt_trans lt gt)
          | inr eq => rw [← eq.1]; exact smaller lt
        | inr eq =>
          rw [eq.1]
          cases less.mp yz with
          | inl lt => exact smaller lt
          | inr he => rw [he.1, same]; exact ih eq.2 he.2

private theorem reflect (xs ys : List UInt8) :
    byteListCmp xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => constructor <;> intro h <;> cases h
  | cons a xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons b ys =>
      constructor
      · intro h
        cases Nat.lt_trichotomy a.toNat b.toNat with
        | inl lt => rw [smaller lt] at h; cases h
        | inr ge =>
          cases ge with
          | inl eq =>
            have e := UInt8.toNat_inj.mp eq
            cases e
            rw [same] at h
            rw [(ih ys).mp h]
          | inr gt => rw [greater gt] at h; cases h
      · intro h
        cases h
        rw [same]
        exact (ih xs).mpr rfl

private theorem swap (xs ys : List UInt8) :
    byteListCmp xs ys = .gt ↔ byteListCmp ys xs = .lt := by
  induction xs generalizing ys with
  | nil => cases ys <;> constructor <;> intro h <;> cases h <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons b ys =>
      cases Nat.lt_trichotomy a.toNat b.toNat with
      | inl lt =>
        rw [smaller lt, greater lt]
        constructor <;> intro h <;> cases h
      | inr ge =>
        cases ge with
        | inl eq =>
          have e := UInt8.toNat_inj.mp eq
          cases e
          rw [same, same]
          exact ih ys
        | inr gt =>
          rw [greater gt, smaller gt]
          exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem round_trip (xs : Bytes) :
    (xs.map UInt8.ofBitVec).map UInt8.toBitVec = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, ih]

private theorem round_trip' (xs : List UInt8) :
    (xs.map UInt8.toBitVec).map UInt8.ofBitVec = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, ih]

private theorem is_less (v : ByteCmp) :
    order v = .less ↔ v = .lt := by
  cases v <;> constructor <;> intro h <;> cases h <;> rfl

private theorem is_greater (v : ByteCmp) :
    order v = .greater ↔ v = .gt := by
  cases v <;> constructor <;> intro h <;> cases h <;> rfl

private theorem is_equal (v : ByteCmp) :
    order v = .equal ↔ v = .eq := by
  cases v <;> constructor <;> intro h <;> cases h <;> rfl

theorem total (c : Config) : KeyOrder (byteKeys c) compareBytes := by
  refine ⟨?_, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro a b d ab bd
    exact (is_less _).mpr (trans ((is_less _).mp ab) ((is_less _).mp bd))
  · intro a b
    unfold compareBytes
    rw [is_equal, reflect]
    constructor
    · intro h
      have e := congrArg (List.map UInt8.toBitVec) h
      rw [round_trip, round_trip] at e
      exact e
    · intro h; cases h; rfl
  · intro a b
    change compareBytes a b = .greater ↔ compareBytes b a = .less
    unfold compareBytes
    rw [is_greater, is_less, swap]

-- The core operation compares eight bytes per recursive call. Expanding
-- one block gives the same chain of tests as the one-byte definition.
private theorem block : ∀ xs ys, byteListCmp8 xs ys = byteListCmp xs ys
  | a :: b :: c :: d :: e :: f :: g :: h :: xs,
    i :: j :: k :: l :: m :: n :: o :: p :: ys => by
    unfold byteListCmp8
    rw [block xs ys]
    rfl
  | [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, [] => rfl
  | _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ :: [] => rfl
  | _ :: _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ :: _ :: [] => rfl
  | _ :: _ :: _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: [] => rfl
  | _ :: _ :: _ :: _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: [] => rfl
  | _ :: _ :: _ :: _ :: _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _,
    _ :: _ :: _ :: _ :: _ :: [] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _,
    _ :: _ :: _ :: _ :: _ :: _ :: [] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: [], _ => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _,
    _ :: _ :: _ :: _ :: _ :: _ :: _ :: [] => rfl

private noncomputable def tie (r : ByteCmp) (x y : Nat) : OrderingVal :=
  match r with
  | .lt => .less
  | .gt => .greater
  | .eq => cmpOrderingOfInt (Int.ofNat x) (Int.ofNat y)

private theorem succ_tie (r : ByteCmp) (x y : Nat) :
    tie r (x + 1) (y + 1) = tie r x y := by
  cases r with
  | lt | gt => rfl
  | eq =>
    dsimp only [tie, cmpOrderingOfInt]
    change (if decide ((↑(x + 1) : Int) < ↑(y + 1)) then OrderingVal.less
      else if decide ((↑(x + 1) : Int) = ↑(y + 1)) then .equal
      else .greater) = (if decide ((↑x : Int) < ↑y) then .less
      else if decide ((↑x : Int) = ↑y) then .equal else .greater)
    simp only [Int.ofNat_lt, Int.ofNat_inj, Nat.succ_lt_succ_iff,
      Nat.succ.injEq]

private theorem prefix_order (xs ys : List UInt8) :
    let n := min xs.length ys.length
    tie (byteListCmp (xs.take n) (ys.take n)) xs.length ys.length =
      order (byteListCmp xs ys) := by
  dsimp only
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ ys =>
      rw [List.length_nil, Nat.zero_min, List.take_zero, List.take_zero]
      change cmpOrderingOfInt 0 (Int.ofNat (ys.length + 1)) = .less
      unfold cmpOrderingOfInt
      have pos : (0 : Int) < Int.ofNat (ys.length + 1) :=
        Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
      rw [ite_bool_true (decide_eq_true pos)]
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [List.length_nil, Nat.min_zero, List.take_zero, List.take_zero]
      change cmpOrderingOfInt (Int.ofNat (xs.length + 1)) 0 = .greater
      unfold cmpOrderingOfInt
      have pos : (0 : Int) < Int.ofNat (xs.length + 1) :=
        Int.ofNat_lt.mpr (Nat.zero_lt_succ _)
      rw [decide_eq_false (Int.not_lt_of_ge (Int.le_of_lt pos)),
        decide_eq_false (Int.ne_of_gt pos)]
      rfl
    | cons y ys =>
      rw [List.length_cons, List.length_cons, Nat.succ_min_succ,
        List.take_succ_cons, List.take_succ_cons, succ_tie]
      cases Nat.lt_trichotomy x.toNat y.toNat with
      | inl lt => rw [smaller lt, smaller lt]; rfl
      | inr ge =>
        cases ge with
        | inl eq =>
          have he := UInt8.toNat_inj.mp eq
          cases he
          rw [same, same]
          exact ih ys
        | inr gt => rw [greater gt, greater gt]; rfl

private theorem shorten {xs : List AllocByte} {ys : List UInt8}
    (clean : anyByteHasProv xs = false) (init : initBytes? xs = some ys)
    (n : Nat) :
    anyByteHasProv (xs.take n) = false ∧
      initBytes? (xs.take n) = some (ys.take n) := by
  induction xs generalizing ys n with
  | nil => cases init; rw [List.take_nil, List.take_nil]; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases x with
    | uninit => cases init
    | init b prov =>
      cases prov with
      | some _ => cases clean
      | none =>
        rw [initBytes?] at init
        cases tail : initBytes? xs with
        | none => rw [tail] at init; cases init
        | some bs =>
          rw [tail] at init
          cases init
          cases n with
          | zero => exact ⟨rfl, rfl⟩
          | succ n =>
            let ⟨hc, hi⟩ := ih clean tail n
            refine ⟨hc, ?_⟩
            rw [List.take_succ_cons, initBytes?, hi]
            rfl

private theorem prefix_read {m : MemoryState} {pl : MemPlace} {n k : Nat}
    {bs : List AllocByte} (le : k ≤ n)
    (read : readBytes m pl (n + 1) 0 = .ok bs) :
    readBytes m pl (k + 1) 0 = .ok (bs.take (k + 1)) := by
  unfold readBytes at read
  unfold readBytes
  cases found : findAllocation pl.allocId m.allocations with
  | none => rw [found] at read; cases read
  | some a =>
    rw [found] at read
    dsimp only
    dsimp only at read
    rw [ite_bool_false (rfl : Nat.beq (n + 1) 0 = false)] at read
    rw [ite_bool_false (rfl : Nat.beq (k + 1) 0 = false)]
    cases live : a.live with
    | false => rw [live] at read; cases read
    | true =>
      rw [live] at read
      cases h : isInBounds a pl.offset (n + 1) with
      | false => rw [h] at read; cases read
      | true =>
        rw [h] at read
        have lt : isInBounds a pl.offset (k + 1) = true :=
          nat_ble_true (Nat.le_trans (Nat.add_le_add_left
            (Nat.succ_le_succ le) _) ((nat_ble_iff _ _).mp h))
        rw [lt]
        cases al : isAligned a pl.offset 0 with
        | false => rw [al] at read; cases read
        | true =>
          rw [al] at read
          cases read
          rw [List.take_take, Nat.min_eq_left (Nat.succ_le_succ le)]
          rfl

private theorem prefix_slice {m : MemoryState} {p : PtrVal} {n k : Nat}
    {xs : List UInt8} (read : byteCmpRead m p n = .ok xs) (le : k ≤ n) :
    byteCmpRead m p k = .ok (xs.take k) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases n with
    | zero => cases le
    | succ n =>
      unfold byteCmpRead at read
      unfold byteCmpRead
      rw [ite_bool_false (rfl : Nat.beq (n + 1) 0 = false)] at read
      rw [ite_bool_false (rfl : Nat.beq (k + 1) 0 = false)]
      cases id : p.allocId with
      | none => rw [id] at read; cases read
      | some a =>
        rw [id] at read
        dsimp only
        dsimp only at read
        cases he : readBytes m ⟨a, p.offsetBytes.toNat⟩ (n + 1) 0 with
        | error _ => rw [he] at read; cases read
        | ok bs =>
          rw [he] at read
          dsimp only at read
          cases clean : anyByteHasProv bs with
          | true => rw [clean] at read; cases read
          | false =>
            rw [ite_bool_false clean] at read
            cases hi : initBytes? bs with
            | none => rw [hi] at read; cases read
            | some ys =>
              rw [hi] at read
              cases read
              let ⟨hc, good⟩ := shorten clean hi (k + 1)
              rw [prefix_read (Nat.le_of_succ_le_succ le) he]
              dsimp only
              rw [ite_bool_false hc, good]

theorem byte_law : ByteLaw := by
  refine ⟨total, ?_⟩
  intro cm p n a r l b left right
  cases left with
  | slice _ _ xs rl len =>
    cases right with
    | slice _ _ ys rr size =>
      have hx := prefix_slice rl (Nat.min_le_left _ l.toNat)
      have hy := prefix_slice rr (Nat.min_le_right n.toNat _)
      unfold execByteCmp compareBytes
      dsimp only [byteCmpReadSize]
      rw [hx, hy, round_trip', round_trip']
      dsimp only
      rw [block, ← len, ← size]
      exact congrArg (fun o => Except.ok
        (Val.ordering o, entryMemoryWithCaller cm)) (prefix_order xs ys)

-- A proper prefix is less than its source. A prefix of the right
-- key that retains the first difference is also above the left key.
private theorem proper (xs : Bytes) (i : Nat) (lt : i < xs.length) :
    compareBytes (xs.take i) xs = .less := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons b xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      unfold compareBytes
      rw [List.take_succ_cons, List.map_cons, List.map_cons, same]
      exact ih i (Nat.lt_of_succ_lt_succ lt)

private theorem keep_diff {a b : Bytes} (lt : compareBytes a b = .less) :
    compareBytes a (b.take (common a b + 1)) = .less := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => cases lt
    | cons _ _ => rfl
  | cons x xs ih =>
    cases b with
    | nil => cases lt
    | cons y ys =>
      unfold compareBytes at lt ⊢
      rw [List.map_cons, List.map_cons, is_less, less] at lt
      rw [List.take_succ_cons, List.map_cons, List.map_cons, is_less, less]
      cases lt with
      | inl small => exact .inl small
      | inr eq =>
        have he : x = y := congrArg UInt8.toBitVec eq.1
        cases he
        rw [common, ite_eq_left (Eq.refl x)]
        have tail : compareBytes xs ys = .less := (is_less _).mpr eq.2
        exact .inr ⟨rfl, (is_less _).mp (ih tail)⟩

theorem separates (c : Config) :
    Separates (byteKeys c) (byteSeparator c.keyWidth) := by
  intro a b lt
  change compareBytes a b = .less at lt
  unfold byteSeparator
  by_cases fixed : c.keyWidth.isSome = true
  · rw [ite_eq_left fixed]
    exact ⟨.inl rfl, lt, Nat.le_refl _, fun _ => rfl⟩
  rw [ite_eq_right fixed]
  dsimp only
  by_cases cut : common a b + 1 < a.length ∧ common a b + 1 < b.length
  · rw [ite_eq_left cut]
    refine ⟨.inr (keep_diff lt), proper b _ cut.2, ?_,
      fun h => False.elim (fixed h)⟩
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt cut.2)]
    exact Nat.le_of_lt cut.1
  rw [ite_eq_right cut]
  exact ⟨.inl rfl, lt, Nat.le_refl _, fun _ => rfl⟩

-- The first two bytes differ from the left key and leave room on
-- the right. Keeping the full right key would violate strictness.
theorem shorter :
    byteSeparator none [7, 8, 9] [7, 9, 0] = [7, 9] ∧
    byteSeparator none [7, 8, 9] [7, 9] = [7, 8, 9] ∧
    byteSeparator none [7] [7, 9, 0] = [7] ∧
    byteSeparator (some 3) [7, 8, 9] [7, 9, 0] = [7, 8, 9] :=
  ⟨rfl, rfl, rfl, rfl⟩

end ByteKeys
