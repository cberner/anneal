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
public import Anneal.MirWp.Scalars
public import Anneal.EquivV2.Arith
public import Anneal.EquivV2.Binary
public import Anneal.EquivV2.Built
public import Anneal.EquivV2.Shift

public section

/-!
# Operations with zero and one (`Anneal.EquivV2.Neutral`)

For an unsigned integer `x`, `x + 0`, `x | 0`, `x << 0` and `x * 1` are `x`, and
`x * 0` and `x & 0` are zero. `neutralOp` finds the operand that such an
operation returns.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-- Whether `op` returns its first operand (`true`) or its second one (`false`)
if the second one is `n`. -/
@[expose] def returns (op : BinOp) (n : Nat) : Option Bool :=
  match op, n with
  | .add, 0 | .sub, 0 | .bitOr, 0 | .bitXor, 0 | .shl, 0 | .shr, 0
  | .mul, 1 | .div, 1 => some true
  | .mul, 0 | .bitAnd, 0 => some false
  | _, _ => none

/-- The number that an operand of an unsigned type is known to be. -/
@[expose] noncomputable def knownNat (es : List Entry) : Operand → Option Nat
  | .copy pl =>
    match uintOf es (.copy pl), nth es pl.localId with
    | some _, some e =>
      match e.fact with
      | .is n => some n
      | _ => none
    | _, _ => none
  | .constant c =>
    match isPrimitiveReadableTy c.ty with
    | true => constNat (.constant c)
    | false => none
  | .move _ => none

/-- The operand that `op a b` returns, if `b` is zero or one. -/
@[expose] noncomputable def neutralTo (es : List Entry) (op : BinOp)
    (a b : Operand) : Option Operand :=
  match uintOf es a, knownNat es b with
  | some _, some n =>
    match returns op n with
    | some true => some a
    | some false => some b
    | none => none
  | _, _ => none

/-- The operand that an operation with zero or one returns. -/
@[expose] noncomputable def neutralOp (es : List Entry) : Rvalue → Option Operand
  | .binaryOp op a b =>
    match neutralTo es op a b with
    | some c => some c
    | none =>
      match commutes op with
      | true => neutralTo es op b a
      | false => none
  | _ => none

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot}

theorem uintOf_inv {a : Operand} {w : IntWidth} (h : uintOf es a = some w) :
    ∃ n e, a = .copy ⟨n, []⟩ ∧ nth es n = some e ∧ e.mem = false ∧
      e.ty = .int w false := by
  cases a with
  | copy pl =>
    exact match pl, h with
    | ⟨_, _ :: _⟩, h => by injection h
    | ⟨n, []⟩, h => by
      unfold uintOf at h
      dsimp only at h
      cases hn : nth es n with
      | none => rw [hn] at h; injection h
      | some e =>
        rw [hn] at h
        dsimp only at h
        cases hM : e.mem with
        | true => rw [hM] at h; injection h
        | false =>
          rw [hM] at h
          cases hT : e.ty with
          | int w' s =>
            rw [hT] at h
            cases s with
            | true => injection h
            | false =>
              injection h with h
              subst h
              exact ⟨n, e, rfl, hn, hM, hT⟩
          | _ => rw [hT] at h; injection h
  | _ => injection h

theorem uintOf_read {a : Operand} {w : IntWidth} (h : uintOf es a = some w) :
    isRead es a = true := by
  exact match uintOf_inv h with
  | ⟨n, e, h1, h2, h3, _⟩ => by
    subst h1
    unfold isRead
    dsimp only
    rw [h2]
    dsimp only
    rw [h3]
    rfl

/-- The value of an entry with an unsigned integer. -/
theorem uintOf_val (h : TableOk vt m es ρ) {n : Nat} {e : Entry} {w : IntWidth}
    (hn : nth es n = some e) (hM : e.mem = false) (hT : e.ty = .int w false) :
    ∃ b, b.toNat < intWidthModulus w ∧
      e.fact.Holds (.scalar ⟨w, false, b⟩) ∧
      evalPrimitiveOperandV2 (tysOf es) ρ m (.copy ⟨n, []⟩) =
        .ok (.scalar ⟨w, false, b⟩, ρ, m) := by
  rw [nth_eq] at hn
  exact match h.slot hn with
  | ⟨s, h1, h2⟩ => by
    unfold Entry.Ok at h2
    rw [hM] at h2
    exact match h2 with
    | ⟨v, h3, h4, h5, _⟩ => by
      subst h3
      rw [hT] at h4
      exact match AutoV2.int_check_inv h4 with
      | ⟨b, hv, hb⟩ => by
        subst hv
        refine ⟨b, ?_, h5, ?_⟩
        · rw [← hb, toNat_truncateBits]
          exact Nat.mod_lt _ (intWidth_modulus_pos w)
        · have hE : evalOperandToSlotV2 (tysOf es) ρ m (.copy ⟨n, []⟩) =
              .ok (.int w false, some (.scalar ⟨w, false, b⟩), ρ, m) := by
            change readPlaceV2 (tysOf es) ρ m false ⟨n, []⟩ = _
            rw [readPlace_imm m false h1, tysOf_get hn, hT]
            rfl
          rw [prim_of hE]
          rfl

theorem natOf_unsigned {w : IntWidth} {b : BitVec 128}
    (h : b.toNat < intWidthModulus w) :
    natOf (.scalar ⟨w, false, b⟩) = some b.toNat := by
  unfold natOf
  dsimp only
  rw [decodeScalar_unsigned_of_lt h]
  dsimp only
  rw [nat_beq_refl]

/-- An operand that is known to be `n` reads as `n`. -/
theorem knownNat_ok (h : TableOk vt m es ρ) {a : Operand} {n : Nat}
    (hK : knownNat es a = some n) : isRead es a = true ∧
      ∃ y, evalPrimitiveOperandV2 (tysOf es) ρ m a = .ok (y, ρ, m) ∧
        natOf y = some n := by
  cases a with
  | move pl => injection hK
  | copy pl =>
    unfold knownNat at hK
    dsimp only at hK
    cases hU : uintOf es (.copy pl) with
    | none => rw [hU] at hK; injection hK
    | some w =>
      refine ⟨uintOf_read hU, ?_⟩
      exact match uintOf_inv hU with
      | ⟨j, e, h1, h2, h3, h4⟩ => by
        injection h1 with h1
        subst h1
        rw [hU, h2] at hK
        dsimp only at hK
        cases hF : e.fact with
        | is c =>
          rw [hF] at hK
          injection hK with hK
          subst hK
          exact match uintOf_val h h2 h3 h4 with
          | ⟨b, h5, h6, h7⟩ => by
            rw [hF] at h6
            exact match h6 with
            | ⟨sv, h8, h9⟩ => by
              injection h8 with h8
              subst h8
              refine ⟨_, h7, (natOf_unsigned h5).trans (congrArg some ?_)⟩
              rw [← h9]
              unfold bitsOf
              dsimp only
              rw [truncateBits_of_toNat_lt h5]
        | _ => rw [hF] at hK; injection hK
  | constant c =>
    unfold knownNat at hK
    dsimp only at hK
    cases hP : isPrimitiveReadableTy c.ty with
    | false => rw [hP] at hK; injection hK
    | true =>
      rw [hP] at hK
      have hK : constNat (.constant c) = some n := hK
      have hN := hK
      unfold constNat at hK
      dsimp only at hK
      cases hc : constOk c with
      | false => rw [hc] at hK; injection hK
      | true =>
        rw [hc] at hK
        have hR := const_relist [] (tysOf es) [] ρ .empty m hc
        cases hE : evalOperandToSlotV2 [] [] .empty (.constant c) with
        | error k => rw [hE] at hK; injection hK
        | ok q =>
          exact match q, hE with
          | (t, none, _, _), hE => by rw [hE] at hK; injection hK
          | (t, some y, _, _), hE => by
            rw [hE] at hK hR
            have hR : evalOperandToSlotV2 (tysOf es) ρ m (.constant c) =
              .ok (t, some y, ρ, m) := hR
            refine ⟨hc, y, ?_, hK⟩
            rw [prim_of hR, const_ty _ _ _ hc hR, hP]
            rfl

theorem ofNat_toNat {w : IntWidth} {b : BitVec 128}
    (h : b.toNat < intWidthModulus w) : BitVec.ofNat 128 b.toNat = b :=
  bitVec_eq_of_toNat_eq (toNat_ofNat h)

/-- `op` returns the operand that `returns` says. -/
theorem returns_ok {op : BinOp} {w : IntWidth} {b1 : BitVec 128} {y v : Val}
    {n : Nat} {l : Bool} (hR : returns op n = some l)
    (h1 : b1.toNat < intWidthModulus w) (hy : natOf y = some n)
    (hv : evalBinOp op (.scalar ⟨w, false, b1⟩) y = .ok v) :
    op ≠ .offset ∧
      v = match l with | true => .scalar ⟨w, false, b1⟩ | false => y := by
  exact match natOf_inv hy with
  | ⟨wy, sy, b, hyv, hn, hD⟩ => by
    subst hyv
    have hB := ofNat_toNat h1
    have hM := intWidth_modulus_pos w
    -- Operators on two integers of the same type.
    have hSame : op.isShift = false → n < intWidthModulus w →
        b.toNat < intWidthModulus w ∧ w = wy ∧ false = sy := by
      intro hS hLt
      refine ⟨hn.symm ▸ hLt, ?_⟩
      cases hTy : (IntWidth.beq w wy && (false == sy)) with
      | false => rw [evalBinOp_scalar hS _ _ _ _ _ _ hTy] at hv; injection hv
      | true => exact scalarTy_eq hTy
    -- The result of an operator that returns its first or its second operand.
    have hFst : ∀ {k : Nat}, k = b1.toNat → (.ok (.scalar ⟨w, false,
        BitVec.ofNat 128 k⟩) : Except FaultKind Val) = .ok v →
          v = .scalar ⟨w, false, b1⟩ := by
      intro k hk h
      rw [hk, hB] at h
      injection h with h
      exact h.symm
    have hSnd : ∀ {k : Nat}, k = b.toNat → b.toNat < intWidthModulus w →
        (.ok (.scalar ⟨w, false, BitVec.ofNat 128 k⟩) :
          Except FaultKind Val) = .ok v → v = .scalar ⟨w, false, b⟩ := by
      intro k hk hb h
      rw [hk, ofNat_toNat hb] at h
      injection h with h
      exact h.symm
    have hOne : 1 < intWidthModulus w := by cases w <;> decide
    refine ⟨fun h => (by subst h; injection hR), ?_⟩
    cases op with
    | add =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        exact match hSame rfl hM with
        | ⟨h2, h3, h4⟩ => by
          subst h3
          subst h4
          rw [evalBinOp_add_unsigned_eq w h1 h2, hn] at hv
          exact hFst (Nat.mod_eq_of_lt h1) hv
    | sub =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        exact match hSame rfl hM with
        | ⟨h2, h3, h4⟩ => by
          subst h3
          subst h4
          rw [evalBinOp_sub_unsigned_eq w h1 h2, hn] at hv
          exact hFst ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt h1)) hv
    | mul =>
      cases n with
      | zero =>
        injection hR with hR
        subst hR
        exact match hSame rfl hM with
        | ⟨h2, h3, h4⟩ => by
          subst h3
          subst h4
          rw [evalBinOp_mul_unsigned_eq w h1 h2] at hv
          refine hSnd ?_ h2 hv
          rw [hn]
          exact Nat.zero_mod _
      | succ k =>
        cases k with
        | succ k => injection hR
        | zero =>
          injection hR with hR
          subst hR
          exact match hSame rfl hOne with
          | ⟨h2, h3, h4⟩ => by
            subst h3
            subst h4
            rw [evalBinOp_mul_unsigned_eq w h1 h2, hn] at hv
            refine hFst ?_ hv
            rw [Nat.mul_one]
            exact Nat.mod_eq_of_lt h1
    | div =>
      cases n with
      | zero => injection hR
      | succ k =>
        cases k with
        | succ k => injection hR
        | zero =>
          injection hR with hR
          subst hR
          exact match hSame rfl hOne with
          | ⟨h2, h3, h4⟩ => by
            subst h3
            subst h4
            rw [evalBinOp_divRem (.inl rfl) h1 h2
              (hn.symm ▸ Nat.zero_lt_succ 0), hn] at hv
            exact hFst (Nat.div_one _) hv
    | shl =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        rw [evalBinOp_shl_unsigned_of_decode_eq w wy sy h1 hD, hn] at hv
        refine hFst ?_ hv
        rw [show Nat.mod 0 w.bitWidth = 0 from Nat.zero_mod _]
        exact Nat.mod_eq_of_lt h1
    | shr =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        rw [evalBinOp_shr_unsigned_of_decode_eq w wy sy h1 hD, hn] at hv
        refine hFst ?_ hv
        rw [show Nat.mod 0 w.bitWidth = 0 from Nat.zero_mod _]
        rfl
    | bitOr =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        exact match hSame rfl hM with
        | ⟨h2, h3, h4⟩ => by
          subst h3
          subst h4
          rw [evalBinOp_bitOr_eq w false _ _ h1 h2, hn,
            NatBitwise.lor_zero_right, truncate_ofNat h1] at hv
          exact hFst rfl hv
    | bitXor =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        exact match hSame rfl hM with
        | ⟨h2, h3, h4⟩ => by
          subst h3
          subst h4
          rw [evalBinOp_bitXor_eq w false _ _ h1 h2, hn,
            NatBitwise.xor_zero_right, truncate_ofNat h1] at hv
          exact hFst rfl hv
    | bitAnd =>
      cases n with
      | succ k => injection hR
      | zero =>
        injection hR with hR
        subst hR
        exact match hSame rfl hM with
        | ⟨h2, h3, h4⟩ => by
          subst h3
          subst h4
          rw [evalBinOp_bitAnd_eq w false _ _ h1 h2, hn,
            NatBitwise.land_zero_right, truncate_ofNat hM] at hv
          exact hSnd hn.symm h2 hv
    | _ => injection hR

/-- What `neutralTo` finds. -/
theorem neutralTo_ok (h : TableOk vt m es ρ) {op : BinOp} {a b c : Operand}
    (hN : neutralTo es op a b = some c) :
    op ≠ .offset ∧ isRead es c = true ∧
      ∃ x y, evalPrimitiveOperandV2 (tysOf es) ρ m a = .ok (x, ρ, m) ∧
        evalPrimitiveOperandV2 (tysOf es) ρ m b = .ok (y, ρ, m) ∧
        ∀ {v : Val}, evalBinOp op x y = .ok v →
          evalPrimitiveOperandV2 (tysOf es) ρ m c = .ok (v, ρ, m) := by
  unfold neutralTo at hN
  cases hU : uintOf es a with
  | none => rw [hU] at hN; injection hN
  | some w =>
    cases hK : knownNat es b with
    | none => rw [hU, hK] at hN; injection hN
    | some n =>
      rw [hU, hK] at hN
      dsimp only at hN
      have hA := uintOf_read hU
      exact match uintOf_inv hU, knownNat_ok h hK with
      | ⟨j, e, h1, h2, h3, h4⟩, ⟨hB, y, h5, h6⟩ => by
        subst h1
        exact match uintOf_val h h2 h3 h4 with
        | ⟨b1, h7, _, h8⟩ => by
          cases hR : returns op n with
          | none => rw [hR] at hN; injection hN
          | some l =>
            rw [hR] at hN
            have hOff : op ≠ .offset := fun hc => by subst hc; injection hR
            cases l with
            | true =>
              injection hN with hN
              subst hN
              exact ⟨hOff, hA, _, y, h8, h5, fun hv =>
                (returns_ok hR h7 h6 hv).2 ▸ h8⟩
            | false =>
              injection hN with hN
              subst hN
              exact ⟨hOff, hB, _, y, h8, h5, fun hv =>
                (returns_ok hR h7 h6 hv).2 ▸ h5⟩

theorem neutralOp_inv {rv : Rvalue} {c : Operand}
    (h : neutralOp es rv = some c) : ∃ op a b, rv = .binaryOp op a b ∧
      (neutralTo es op a b = some c ∨
        commutes op = true ∧ neutralTo es op b a = some c) := by
  cases rv with
  | binaryOp op a b =>
    refine ⟨op, a, b, rfl, ?_⟩
    unfold neutralOp at h
    dsimp only at h
    cases h1 : neutralTo es op a b with
    | some c' => rw [h1] at h; injection h with h; subst h; exact .inl rfl
    | none =>
      rw [h1] at h
      dsimp only at h
      cases h2 : commutes op with
      | false => rw [h2] at h; injection h
      | true => rw [h2] at h; exact .inr ⟨rfl, h⟩
  | _ => injection h

/-- `neutralOp` finds an operand that only reads. -/
theorem neutralOp_read (hT : TableOk vt m es ρ) {rv : Rvalue} {a : Operand}
    (h : neutralOp es rv = some a) : isRead es a = true := by
  exact match neutralOp_inv h with
  | ⟨_, _, _, _, .inl h⟩ => (neutralTo_ok hT h).2.1
  | ⟨_, _, _, _, .inr ⟨_, h⟩⟩ => (neutralTo_ok hT h).2.1

/-- `neutralOp` finds an operand with the value of the operation. -/
theorem neutralOp_ok (h : TableOk vt m es ρ) {rv : Rvalue} {a : Operand}
    (hN : neutralOp es rv = some a) {d : MirTy} {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState}
    (he : evalRvalueV2 (tysOf es) ρ m d rv vt = .ok (v, ls1, m1)) :
    ∃ t, evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, some v, ρ, m) := by
  have hOk : ∀ {r : Except FaultKind Val}, (match r with
      | .error k => Except.error k
      | .ok res => .ok (res, ρ, m)) = .ok (v, ls1, m1) → r = .ok v := by
    intro r h
    cases r with
    | error k => injection h
    | ok res =>
      injection h with h
      injection h with h _
      exact congrArg _ h
  exact match neutralOp_inv hN with
  | ⟨op, x, y, h1, .inl h2⟩ => by
    subst h1
    exact match neutralTo_ok h h2 with
    | ⟨h3, _, vx, vy, h4, h5, h6⟩ => by
      rw [evalRvalue_binary h3, h4] at he
      dsimp only at he
      rw [h5] at he
      exact prim_inv (h6 (hOk he))
  | ⟨op, x, y, h1, .inr ⟨hC, h2⟩⟩ => by
    subst h1
    exact match neutralTo_ok h h2 with
    | ⟨h3, _, vy, vx, h4, h5, h6⟩ => by
      rw [evalRvalue_binary h3, h5] at he
      dsimp only at he
      rw [h4] at he
      exact prim_inv (h6 ((evalBinOp_comm hC _ _).trans (hOk he)))

end

end Anneal.EquivV2
