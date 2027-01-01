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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.AutoV2.Bytes
public import Anneal.AutoV2.Ints
public import Anneal.EquivV2.Arith
public import Anneal.EquivV2.Operand
public import Anneal.EquivV2.Table
public import Anneal.MirWp.Scalars

public section

/-!
# Shifts and masks (`Anneal.EquivV2.Shift`)

For an unsigned integer, `x >> k` is `x / 2^k`, `x << k` is `x * 2^k`, and
`x & (2^k - 1)` is `x % 2^k`.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-- The number that an integer stands for, if it is not negative. -/
@[expose] noncomputable def natOf : Val → Option Nat
  | .scalar sv =>
    match decodeScalar sv with
    | .ofNat n =>
      match Nat.beq n sv.bits.toNat with
      | true => some n
      | false => none
    | .negSucc _ => none
  | _ => none

/-- The number that a constant stands for. -/
@[expose] noncomputable def constNat : Operand → Option Nat
  | .constant c =>
    match constOk c, evalOperandToSlotV2 [] [] .empty (.constant c) with
    | true, .ok (_, some v, _, _) => natOf v
    | _, _ => none
  | _ => none

/-- The width of an entry with an unsigned integer. -/
@[expose] noncomputable def uintOf (es : List Entry) :
    Operand → Option IntWidth
  | .copy pl =>
    match pl.projection, nth es pl.localId with
    | [], some e =>
      match e.mem, e.ty with
      | false, .int w false => some w
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The constant `n` of an unsigned type. -/
@[expose] def uint (w : IntWidth) (n : Nat) : Operand :=
  .constant ⟨.int w false, .scalar (BitVec.ofNat 128 n)⟩

/-- `exponentFrom n fuel k` is the least number from `k` to `k + fuel` whose
power of two is at least `n`, or `k + fuel` if there is none. -/
@[expose] noncomputable def exponentFrom (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    match Nat.ble n (Nat.pow 2 k) with
    | true => k
    | false => exponentFrom n fuel (k + 1)

/-- The exponent of `n`, if `n` is a power of two up to `2 ^ 128`. -/
@[expose] noncomputable def exponent (n : Nat) : Nat := exponentFrom n 128 0

/-- `op a n` as an operation with a power of two. -/
@[expose] noncomputable def asPower (op : BinOp) (w : IntWidth) (n : Nat) :
    Option (BinOp × Nat) :=
  match op with
  | .shr =>
    match Nat.blt n w.bitWidth && Nat.blt (Nat.pow 2 n) (intWidthModulus w) with
    | true => some (.div, Nat.pow 2 n)
    | false => none
  | .shl =>
    match Nat.blt n w.bitWidth && Nat.blt (Nat.pow 2 n) (intWidthModulus w) with
    | true => some (.mul, Nat.pow 2 n)
    | false => none
  | .bitAnd =>
    match Nat.beq (Nat.pow 2 (exponent (n + 1))) (n + 1) &&
        Nat.blt (n + 1) (intWidthModulus w) with
    | true => some (.rem, n + 1)
    | false => none
  | _ => none

/-- A shift by a constant, or a mask, as a multiplication, a division or a
remainder. -/
@[expose] noncomputable def strength (es : List Entry) (op : BinOp)
    (a b : Operand) : Option Rvalue :=
  match uintOf es a, constNat b with
  | some w, some n =>
    match asPower op w n with
    | some (op', k) => some (.binaryOp op' a (uint w k))
    | none => none
  | _, _ => none

section
variable {w : IntWidth} {b1 b2 : BitVec 128}

theorem toNat_ofNat {n : Nat} (h : n < intWidthModulus w) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (intWidthModulus_le_pow_128 w))

theorem truncate_ofNat {n : Nat} (h : n < intWidthModulus w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_of_toNat_lt (by rw [toNat_ofNat h]; exact h)

/-- Unsigned division and remainder by a number that is not zero. -/
theorem evalBinOp_divRem {op : BinOp} (hop : op = .div ∨ op = .rem)
    (h1 : b1.toNat < intWidthModulus w) (h2 : b2.toNat < intWidthModulus w)
    (hp : 0 < b2.toNat) :
    evalBinOp op (.scalar ⟨w, false, b1⟩) (.scalar ⟨w, false, b2⟩) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128
        (match op with
          | .div => Nat.div b1.toNat b2.toNat
          | _ => Nat.mod b1.toNat b2.toNat)⟩) := by
  have hNe : (Int.ofNat b2.toNat == 0) = false := by
    refine (AutoV2.int_ofNat_beq b2.toNat 0).trans ?_
    cases hb : Nat.beq b2.toNat 0 with
    | false => rfl
    | true =>
      rw [nat_eq_of_beq hb] at hp
      exact absurd hp (Nat.lt_irrefl 0)
  have hGo : ∀ {q : Nat}, q < intWidthModulus w →
      (match truncateScalar w false (Int.ofNat q) with
        | .error k => Except.error k
        | .ok (val, lossy) =>
          if ((decide (Int.ofNat q < 0) ||
              decide (Int.ofNat q ≥ HPow.hPow (2 : Int) 128)) || lossy) &&
              false then
            Except.error FaultKind.undefined
          else .ok (Val.scalar val)) =
        .ok (.scalar ⟨w, false, BitVec.ofNat 128 q⟩) := by
    intro q hq
    have hT : truncateScalar w false (Int.ofNat q) =
        .ok (⟨w, false, truncateBits w (BitVec.ofNat 128 q)⟩,
          truncateBits w (BitVec.ofNat 128 q) != BitVec.ofNat 128 q) := by
      have hB : bvOfInt 128 (Int.ofNat q) = BitVec.ofNat 128 q :=
        bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 q)
      unfold truncateScalar
      rw [hB]
      rfl
    rw [hT, truncate_ofNat hq]
    dsimp only
    rw [Bool.and_false]
    rfl
  induction hop with
  | inl h =>
    subst h
    refine Eq.trans ?_ (hGo (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1))
    change (if !(IntWidth.beq w w && true) then _
      else if true && (decodeScalar ⟨w, false, b2⟩ == 0) then _ else _) = _
    rw [AutoV2.beq_self_int, decodeScalar_unsigned_of_lt h1,
      decodeScalar_unsigned_of_lt h2, hNe]
    rfl
  | inr h =>
    subst h
    refine Eq.trans ?_ (hGo (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h1))
    change (if !(IntWidth.beq w w && true) then _
      else if true && (decodeScalar ⟨w, false, b2⟩ == 0) then _ else _) = _
    rw [AutoV2.beq_self_int, decodeScalar_unsigned_of_lt h1,
      decodeScalar_unsigned_of_lt h2, hNe]
    rfl

theorem natOf_inv {v : Val} {n : Nat} (h : natOf v = some n) :
    ∃ w s b, v = .scalar ⟨w, s, b⟩ ∧ b.toNat = n ∧
      decodeScalar ⟨w, s, b⟩ = Int.ofNat b.toNat := by
  cases v with
  | scalar sv =>
    exact match sv, h with
    | ⟨w, s, b⟩, h => by
      unfold natOf at h
      dsimp only at h
      cases hD : decodeScalar ⟨w, s, b⟩ with
      | negSucc k => rw [hD] at h; injection h
      | ofNat k =>
        rw [hD] at h
        dsimp only at h
        cases hB : Nat.beq k b.toNat with
        | false => rw [hB] at h; injection h
        | true =>
          rw [hB] at h
          injection h with h
          have hk := nat_eq_of_beq hB
          exact ⟨w, s, b, rfl, hk.symm.trans h,
            hD.trans (congrArg Int.ofNat hk)⟩
  | _ => injection h

theorem asPower_ne {op op' : BinOp} {n k : Nat}
    (hA : asPower op w n = some (op', k)) :
    op ≠ .offset ∧ op' ≠ .offset ∧ k < intWidthModulus w := by
  have hG : ∀ {g : Bool} {o : BinOp} {j : Nat}, o ≠ .offset →
      op ≠ .offset → (match g && Nat.blt j (intWidthModulus w) with
        | true => some (o, j)
        | false => none) = some (op', k) →
      op ≠ .offset ∧ op' ≠ .offset ∧ k < intWidthModulus w := by
    intro g o j ho hop h
    cases hB : g && Nat.blt j (intWidthModulus w) with
    | false => rw [hB] at h; injection h
    | true =>
      rw [hB] at h
      injection h with h
      injection h with h2 h3
      subst h2
      subst h3
      exact ⟨hop, ho, (nat_blt_iff _ _).mp (bool_and_right hB)⟩
  cases op with
  | shr => exact hG (fun h => by injection h) (fun h => by injection h) hA
  | shl => exact hG (fun h => by injection h) (fun h => by injection h) hA
  | bitAnd => exact hG (fun h => by injection h) (fun h => by injection h) hA
  | _ => injection hA

/-- `asPower` computes the same as `op`. -/
theorem asPower_ok {op op' : BinOp} {n k : Nat}
    (hA : asPower op w n = some (op', k)) (h1 : b1.toNat < intWidthModulus w)
    {y v : Val} (hy : natOf y = some n)
    (hv : evalBinOp op (.scalar ⟨w, false, b1⟩) y = .ok v) :
    evalBinOp op' (.scalar ⟨w, false, b1⟩)
      (.scalar ⟨w, false, BitVec.ofNat 128 k⟩) = .ok v := by
  exact match natOf_inv hy with
  | ⟨wy, sy, b, hyv, hn, hD⟩ => by
    subst hyv
    subst hn
    have hPos : ∀ j, 0 < Nat.pow 2 j := fun j =>
      Nat.pow_pos (Nat.zero_lt_succ 1)
    unfold asPower at hA
    cases op with
    | shr =>
      dsimp only at hA
      cases hG : Nat.blt b.toNat w.bitWidth &&
          Nat.blt (Nat.pow 2 b.toNat) (intWidthModulus w) with
      | false => rw [hG] at hA; injection hA
      | true =>
        rw [hG] at hA
        injection hA with hA
        injection hA with h2 h3
        subst h2
        subst h3
        have hk := (nat_blt_iff _ _).mp (bool_and_right hG)
        have hMod : Nat.mod b.toNat w.bitWidth = b.toNat :=
          Nat.mod_eq_of_lt ((nat_blt_iff _ _).mp (bool_and_left hG))
        rw [evalBinOp_shr_unsigned_of_decode_eq w wy sy h1 hD, hMod] at hv
        rw [evalBinOp_divRem (.inl rfl) h1 (by rw [toNat_ofNat hk]; exact hk)
          (by rw [toNat_ofNat hk]; exact hPos _), toNat_ofNat hk, ← hv]
        dsimp only
        rw [show Nat.shiftRight b1.toNat b.toNat =
          Nat.div b1.toNat (Nat.pow 2 b.toNat) from
            Nat.shiftRight_eq_div_pow _ _]
    | shl =>
      dsimp only at hA
      cases hG : Nat.blt b.toNat w.bitWidth &&
          Nat.blt (Nat.pow 2 b.toNat) (intWidthModulus w) with
      | false => rw [hG] at hA; injection hA
      | true =>
        rw [hG] at hA
        injection hA with hA
        injection hA with h2 h3
        subst h2
        subst h3
        have hk := (nat_blt_iff _ _).mp (bool_and_right hG)
        have hMod : Nat.mod b.toNat w.bitWidth = b.toNat :=
          Nat.mod_eq_of_lt ((nat_blt_iff _ _).mp (bool_and_left hG))
        rw [evalBinOp_shl_unsigned_of_decode_eq w wy sy h1 hD, hMod] at hv
        rw [evalBinOp_mul_unsigned_eq w h1 (by rw [toNat_ofNat hk]; exact hk),
          toNat_ofNat hk, ← hv]
        rw [show Nat.shiftLeft b1.toNat b.toNat =
          b1.toNat * Nat.pow 2 b.toNat from Nat.shiftLeft_eq _ _]
    | bitAnd =>
      dsimp only at hA
      cases hG : Nat.beq (Nat.pow 2 (exponent (b.toNat + 1))) (b.toNat + 1) &&
          Nat.blt (b.toNat + 1) (intWidthModulus w) with
      | false => rw [hG] at hA; injection hA
      | true =>
        rw [hG] at hA
        injection hA with hA
        injection hA with h2 h3
        subst h2
        subst h3
        have hk := (nat_blt_iff _ _).mp (bool_and_right hG)
        have hPow := nat_eq_of_beq (bool_and_left hG)
        cases hTy : (IntWidth.beq w wy && (false == sy)) with
        | false => rw [evalBinOp_scalar rfl _ _ _ _ _ _ hTy] at hv; injection hv
        | true =>
          exact match scalarTy_eq hTy with
          | ⟨h2, h3⟩ => by
            subst h2
            subst h3
            have hb : b.toNat < intWidthModulus w :=
              Nat.lt_trans (Nat.lt_succ_self _) hk
            have hSub : b.toNat = Nat.pow 2 (exponent (b.toNat + 1)) - 1 := by
              rw [hPow]
              rfl
            have hLand : Nat.land b1.toNat b.toNat =
                Nat.mod b1.toNat (b.toNat + 1) := by
              have h := NatBitwise.land_two_pow_sub_one_eq_mod b1.toNat
                (exponent (b.toNat + 1))
              rw [← hSub, hPow] at h
              exact h
            have hLt : Nat.mod b1.toNat (b.toNat + 1) < intWidthModulus w :=
              Nat.lt_of_le_of_lt (Nat.mod_le _ _) h1
            rw [evalBinOp_bitAnd_eq w false _ _ h1 hb, hLand,
              truncate_ofNat hLt] at hv
            rw [evalBinOp_divRem (.inr rfl) h1
              (by rw [toNat_ofNat hk]; exact hk)
              (by rw [toNat_ofNat hk]; exact Nat.zero_lt_succ _),
              toNat_ofNat hk, ← hv]
    | _ => injection hA

/-- The value of `uint w n`. -/
theorem uint_ok {n : Nat} (h : n < intWidthModulus w) {τ : List MirTy}
    {ls : List LocalSlot} {mm : MemoryState} :
    evalPrimitiveOperandV2 τ ls mm (uint w n) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 n⟩, ls, mm) := by
  have hL : evalConstLit (.int w false) (.scalar (BitVec.ofNat 128 n)) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 n⟩) := by
    unfold evalConstLit
    dsimp only
    rw [truncate_ofNat h]
    have hN : (BitVec.ofNat 128 n != BitVec.ofNat 128 n) = false := by
      rw [bne, beq_self_eq_true]
      rfl
    rw [hN]
    rfl
  have hE : evalOperandToSlotV2 τ ls mm (uint w n) =
      .ok (.int w false, some (.scalar ⟨w, false, BitVec.ofNat 128 n⟩), ls,
        mm) := by
    unfold evalOperandToSlotV2 uint
    dsimp only
    rw [hL]
  unfold evalPrimitiveOperandV2
  rw [hE]
  rfl

end

theorem constNat_ok {a : Operand} {n : Nat} (h : constNat a = some n)
    {τ : List MirTy} {ρ ls : List LocalSlot} {m m1 : MemoryState} {x : Val}
    (he : evalPrimitiveOperandV2 τ ρ m a = .ok (x, ls, m1)) :
    natOf x = some n := by
  cases a with
  | constant c =>
    unfold constNat at h
    dsimp only at h
    cases hc : constOk c with
    | false => rw [hc] at h; injection h
    | true =>
      rw [hc] at h
      have hR := const_relist [] τ [] ρ .empty m hc
      unfold evalPrimitiveOperandV2 at he
      rw [hR] at he
      cases hE : evalOperandToSlotV2 [] [] .empty (.constant c) with
      | error k => rw [hE] at h; injection h
      | ok q =>
        exact match q, hE with
        | (t, none, _, _), hE => by rw [hE] at h; injection h
        | (t, some v, _, _), hE => by
          rw [hE] at h he
          have he : (if !isPrimitiveReadableTy t then
              Except.error FaultKind.unsupported
            else .ok (v, ρ, m)) = .ok (x, ls, m1) := he
          cases hP : !isPrimitiveReadableTy t with
          | true => rw [hP] at he; injection he
          | false =>
            rw [hP] at he
            injection he with he
            injection he with he _
            subst he
            exact h
  | _ => injection h

/-- The value of an entry with an unsigned integer. -/
theorem uintOf_ok {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
    {ρ : List LocalSlot} (h : TableOk vt m es ρ) {a : Operand} {w : IntWidth}
    (hU : uintOf es a = some w) {τ : List MirTy} {ls : List LocalSlot}
    {mm : MemoryState} (hτ : Grows (tysOf es) τ) (hρ : Grows ρ ls) {x : Val}
    (he : evalPrimitiveOperandV2 τ ls mm a = .ok (x, ls, mm)) :
    ∃ b, x = .scalar ⟨w, false, b⟩ ∧ b.toNat < intWidthModulus w := by
  cases a with
  | copy pl =>
    exact match pl, hU, he with
    | ⟨_, _ :: _⟩, hU, _ => by injection hU
    | ⟨n, []⟩, hU, he => by
      unfold uintOf at hU
      dsimp only at hU
      cases hn : Trusted.MirSemantics.getElem? es n with
      | none => rw [nth_eq, hn] at hU; injection hU
      | some e =>
        rw [nth_eq, hn] at hU
        dsimp only at hU
        have hT : e.mem = false ∧ e.ty = .int w false := by
          cases hM : e.mem with
          | true => rw [hM] at hU; injection hU
          | false =>
            rw [hM] at hU
            cases hTy : e.ty with
            | int w' s =>
              rw [hTy] at hU
              cases s with
              | true => injection hU
              | false =>
                injection hU with hU
                subst hU
                exact ⟨rfl, rfl⟩
            | _ => rw [hTy] at hU; injection hU
        exact match h.slot hn with
        | ⟨s, h1, h2⟩ => by
          unfold Entry.Ok at h2
          rw [hT.1] at h2
          exact match h2 with
          | ⟨v, h3, h4, _⟩ => by
            subst h3
            rw [hT.2] at h4
            exact match AutoV2.int_check_inv h4 with
            | ⟨b, hv, hb⟩ => by
              subst hv
              have hE : evalOperandToSlotV2 τ ls mm (.copy ⟨n, []⟩) =
                  .ok (.int w false, some (.scalar ⟨w, false, b⟩), ls, mm) := by
                change readPlaceV2 τ ls mm false ⟨n, []⟩ = _
                rw [readPlace_imm mm false (hρ h1), hτ (tysOf_get hn), hT.2]
                rfl
              unfold evalPrimitiveOperandV2 at he
              rw [hE] at he
              injection he with he
              injection he with he _
              refine ⟨b, he.symm, ?_⟩
              rw [← hb, toNat_truncateBits]
              exact Nat.mod_lt _ (intWidth_modulus_pos w)
  | _ => injection hU

end Anneal.EquivV2
