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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Args
public import Anneal.EquivV2.Arith
public import Anneal.EquivV2.Binary
public import Anneal.EquivV2.Normal

public section

/-!
# Opposite conditions (`Anneal.EquivV2.Negated`)

`a < b` and `a >= b` have opposite results, as have `a == b` and `a != b`, and
`c` and `!c`. If one of them is known, then `factAt` also knows the other one.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by
  induction a with
  | ofNat x =>
    induction b with
    | ofNat y =>
      exact (int_ofNat_le_iff y x).mpr
        (Nat.le_of_not_lt fun hc => h ((int_ofNat_lt_iff x y).mpr hc))
    | negSucc y => exact int_negSucc_le_ofNat y x
  | negSucc x =>
    induction b with
    | ofNat y => exact absurd (int_negSucc_lt_ofNat x y) h
    | negSucc y =>
      exact (int_negSucc_le_negSucc_iff y x).mpr
        (Nat.le_of_not_lt fun hc => h ((int_negSucc_lt_negSucc_iff x y).mpr hc))

theorem int_le_not_lt (a b : Int) : decide (b ≤ a) = !decide (a < b) := by
  induction h : decide (a < b) with
  | true => exact decide_eq_false (int_not_le_of_gt (of_decide_eq_true h))
  | false => exact decide_eq_true (int_le_of_not_lt (of_decide_eq_false h))

/-- `a < b` and `b <= a` have opposite results. -/
theorem evalBinOp_lt_le {a b v w : Val} (h : evalBinOp .lt a b = .ok v)
    (h' : evalBinOp .le b a = .ok w) :
    ∃ x, v = .bool x ∧ w = .bool (!x) := by
  cases a with
  | scalar l =>
    cases b with
    | scalar r =>
      exact match l, r, h, h' with
      | ⟨wl, sl, bl⟩, ⟨wr, sr, br⟩, h, h' => by
        induction hTy : (IntWidth.beq wl wr && (sl == sr)) with
        | false => rw [evalBinOp_scalar rfl _ _ _ _ _ _ hTy] at h; injection h
        | true =>
          exact match scalarTy_eq hTy with
          | ⟨hw, hs⟩ => by
            subst hw
            subst hs
            unfold evalBinOp at h h'
            dsimp only at h h'
            rw [hTy] at h h'
            have h1 : (.ok (.bool (decide (decodeScalar ⟨wl, sl, bl⟩ <
              decodeScalar ⟨wl, sl, br⟩))) : Except FaultKind Val) = .ok v := h
            have h2 : (.ok (.bool (decide (decodeScalar ⟨wl, sl, br⟩ ≤
              decodeScalar ⟨wl, sl, bl⟩))) : Except FaultKind Val) = .ok w :=
                h'
            injection h1 with h1
            injection h2 with h2
            rw [int_le_not_lt] at h2
            exact ⟨_, h1.symm, h2.symm⟩
    | _ => injection h
  | bool l =>
    cases b with
    | bool r =>
      cases l <;> cases r <;> (cases h; cases h'; exact ⟨_, rfl, rfl⟩)
    | _ => injection h
  | char l =>
    cases b with
    | char r =>
      have h1 : (.ok (.bool (decide (Int.ofNat l.toNat < Int.ofNat r.toNat))) :
        Except FaultKind Val) = .ok v := h
      have h2 : (.ok (.bool (decide (Int.ofNat r.toNat ≤ Int.ofNat l.toNat))) :
        Except FaultKind Val) = .ok w := h'
      injection h1 with h1
      injection h2 with h2
      rw [int_le_not_lt] at h2
      exact ⟨_, h1.symm, h2.symm⟩
    | _ => injection h
  | _ => cases b <;> injection h

/-- `a == b` and `a != b` have opposite results. -/
theorem evalBinOp_eq_ne {a b v w : Val} (h : evalBinOp .eq a b = .ok v)
    (h' : evalBinOp .ne a b = .ok w) :
    ∃ x, v = .bool x ∧ w = .bool (!x) := by
  cases a with
  | scalar l =>
    cases b with
    | scalar r =>
      exact match l, r, h, h' with
      | ⟨wl, sl, bl⟩, ⟨wr, sr, br⟩, h, h' => by
        induction hTy : (IntWidth.beq wl wr && (sl == sr)) with
        | false => rw [evalBinOp_scalar rfl _ _ _ _ _ _ hTy] at h; injection h
        | true =>
          exact match scalarTy_eq hTy with
          | ⟨hw, hs⟩ => by
            subst hw
            subst hs
            unfold evalBinOp at h h'
            dsimp only at h h'
            rw [hTy] at h h'
            have h1 : (.ok (.bool (decodeScalar ⟨wl, sl, bl⟩ ==
              decodeScalar ⟨wl, sl, br⟩)) : Except FaultKind Val) = .ok v := h
            have h2 : (.ok (.bool (!(decodeScalar ⟨wl, sl, bl⟩ ==
              decodeScalar ⟨wl, sl, br⟩))) : Except FaultKind Val) = .ok w :=
                h'
            injection h1 with h1
            injection h2 with h2
            exact ⟨_, h1.symm, h2.symm⟩
    | _ => injection h
  | bool l =>
    cases b with
    | bool r =>
      cases l <;> cases r <;> (cases h; cases h'; exact ⟨_, rfl, rfl⟩)
    | _ => injection h
  | char l =>
    cases b with
    | char r =>
      have h1 : (.ok (.bool (Int.ofNat l.toNat == Int.ofNat r.toNat)) :
        Except FaultKind Val) = .ok v := h
      have h2 : (.ok (.bool (!(Int.ofNat l.toNat == Int.ofNat r.toNat))) :
        Except FaultKind Val) = .ok w := h'
      injection h1 with h1
      injection h2 with h2
      exact ⟨_, h1.symm, h2.symm⟩
    | _ => injection h
  | _ => cases b <;> injection h

/-- The comparison with the opposite result, for operands that are not
floats. -/
@[expose] noncomputable def opposite (es : List Entry) : Rvalue → Option Rvalue
  | .binaryOp op a b =>
    match isPrim es a && isPrim es b, op with
    | true, .lt => some (.binaryOp .le b a)
    | true, .le => some (.binaryOp .lt b a)
    | true, .eq => some (.binaryOp .ne a b)
    | true, .ne => some (.binaryOp .eq a b)
    | _, _ => none
  | _ => none

/-- The entry for `!c`, where `c` is entry `n`. -/
@[expose] noncomputable def notOf (es : List Entry) (n : Nat) : Option Nat :=
  findKey .bool (.unaryOp .not (.copy ⟨n, []⟩)) es 0

/-- The entry that a right-hand side negates. -/
@[expose] def notArg : Rvalue → Option Nat
  | .unaryOp .not (.copy pl) =>
    match pl.projection with
    | [] => some pl.localId
    | _ => none
  | _ => none

theorem notArg_inv {rv : Rvalue} {k : Nat} (h : notArg rv = some k) :
    rv = .unaryOp .not (.copy ⟨k, []⟩) := by
  induction rv with
  | unaryOp op a =>
    induction op with
    | not =>
      induction a with
      | copy pl =>
        exact match pl, h with
        | ⟨j, []⟩, h => by injection h with h; subst h; rfl
        | ⟨j, _ :: _⟩, h => nomatch h
      | _ => injection h
    | _ => injection h
  | _ => injection h

/-- An entry that is the negation of entry `n`, which has the key `key`. -/
@[expose] noncomputable def negated (es : List Entry) (n : Nat)
    (key : Option (Rvalue × Bool)) : Option Nat :=
  match key with
  | none => notOf es n
  | some (rv, _) =>
    match notArg rv with
    | some k => some k
    | none =>
      match opposite es rv with
      | none => notOf es n
      | some rv' =>
        match findKey .bool rv' es 0 with
        | some k => some k
        | none => notOf es n

/-- What is known about entry `n`, maybe from its negation. -/
@[expose] noncomputable def factAt (es : List Entry) (n : Nat) : Fact :=
  match nth es n with
  | none => .none
  | some e =>
    match e.fact, e.ty with
    | .none, .bool =>
      match negated es n e.key with
      | none => .none
      | some k =>
        match nth es k with
        | some e' =>
          match e'.mem, e'.fact with
          | false, .bool b => .bool (!b)
          | _, _ => .none
        | none => .none
    | f, _ => f

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot}

theorem prim_values (h : TableOk vt m es ρ) {op : BinOp} (hop : op ≠ .offset)
    {a b : Operand} (ha : isPrim es a = true) {v : Val}
    (he : evalRvalueV2 (tysOf es) ρ m .bool (.binaryOp op a b) vt =
      .ok (v, ρ, m)) :
    ∃ x y, evalPrimitiveOperandV2 (tysOf es) ρ m a = .ok (x, ρ, m) ∧
      evalPrimitiveOperandV2 (tysOf es) ρ m b = .ok (y, ρ, m) ∧
        evalBinOp op x y = .ok v := by
  rw [evalRvalue_binary hop] at he
  exact match prim_read h ha m (Grows.refl _) (Grows.refl _) with
  | .inr (.inr h1) => by rw [h1] at he; injection he
  | .inr (.inl ⟨k, h1, h2⟩) => by
    rw [h2] at he
    induction k with
    | undefined => injection he
    | unsupported =>
      dsimp only at he
      exact match floatBin_error (op := op) (b := b) (d := .bool) h1,
          fnPtrBin_error (op := op) (b := b) (d := .bool) h1 with
      | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
        rw [h3, h4] at he
        induction k1 <;> injection he
  | .inl ⟨x, h1⟩ => by
    rw [h1] at he
    dsimp only at he
    induction h2 : evalPrimitiveOperandV2 (tysOf es) ρ m b with
    | error k => rw [h2] at he; injection he
    | ok q =>
      exact match q, h2 with
      | (y, l, mm), h2 => by
        rw [h2] at he
        dsimp only at he
        induction h3 : evalBinOp op x y with
        | error k => rw [h3] at he; injection he
        | ok r =>
          rw [h3] at he
          injection he with he
          injection he with h4 he
          injection he with h5 h6
          subst h4
          subst h5
          subst h6
          exact ⟨x, y, h1, rfl, h3⟩

theorem opposite_ok (h : TableOk vt m es ρ) {rv rv' : Rvalue}
    (ho : opposite es rv = some rv') {v w : Val}
    (he : evalRvalueV2 (tysOf es) ρ m .bool rv vt = .ok (v, ρ, m))
    (he' : evalRvalueV2 (tysOf es) ρ m .bool rv' vt = .ok (w, ρ, m)) :
    ∃ x, v = .bool x ∧ w = .bool (!x) := by
  induction rv with
  | binaryOp op a b =>
    unfold opposite at ho
    dsimp only at ho
    induction hP : isPrim es a && isPrim es b with
    | false => rw [hP] at ho; injection ho
    | true =>
      rw [hP] at ho
      have ha := bool_and_left hP
      have hb := bool_and_right hP
      have hSame : ∀ {c : Operand} {x x' : Val},
          evalPrimitiveOperandV2 (tysOf es) ρ m c = .ok (x, ρ, m) →
          evalPrimitiveOperandV2 (tysOf es) ρ m c = .ok (x', ρ, m) →
            x = x' := by
        intro c x x' h1 h2
        rw [h1] at h2
        injection h2 with h2
        injection h2
      have hNot : ∀ {x y : Bool}, y = !x → x = !y := by
        intro x y h
        subst h
        exact (bool_not_not x).symm
      induction op with
      | lt =>
        injection ho with ho
        subst ho
        exact match prim_values h (fun hc => by injection hc) ha he,
            prim_values h (fun hc => by injection hc) hb he' with
        | ⟨x, y, h1, h2, h3⟩, ⟨y', x', h4, h5, h6⟩ => by
          rw [hSame h1 h5, hSame h2 h4] at h3
          exact evalBinOp_lt_le h3 h6
      | le =>
        injection ho with ho
        subst ho
        exact match prim_values h (fun hc => by injection hc) ha he,
            prim_values h (fun hc => by injection hc) hb he' with
        | ⟨x, y, h1, h2, h3⟩, ⟨y', x', h4, h5, h6⟩ => by
          rw [hSame h1 h5, hSame h2 h4] at h3
          exact match evalBinOp_lt_le h6 h3 with
          | ⟨r, h7, h8⟩ => ⟨!r, h8, by rw [bool_not_not]; exact h7⟩
      | eq =>
        injection ho with ho
        subst ho
        exact match prim_values h (fun hc => by injection hc) ha he,
            prim_values h (fun hc => by injection hc) ha he' with
        | ⟨x, y, h1, h2, h3⟩, ⟨x', y', h4, h5, h6⟩ => by
          rw [hSame h1 h4, hSame h2 h5] at h3
          exact evalBinOp_eq_ne h3 h6
      | ne =>
        injection ho with ho
        subst ho
        exact match prim_values h (fun hc => by injection hc) ha he,
            prim_values h (fun hc => by injection hc) ha he' with
        | ⟨x, y, h1, h2, h3⟩, ⟨x', y', h4, h5, h6⟩ => by
          rw [hSame h1 h4, hSame h2 h5] at h3
          exact match evalBinOp_eq_ne h6 h3 with
          | ⟨r, h7, h8⟩ => ⟨!r, h8, by rw [bool_not_not]; exact h7⟩
      | _ => injection ho
  | _ => injection ho

/-- The value of `!c`. -/
theorem not_value {n : Nat} {c w : Val}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some c)))
    (he : evalRvalueV2 (tysOf es) ρ m .bool (.unaryOp .not (.copy ⟨n, []⟩))
      vt = .ok (w, ρ, m)) : evalUnOp .not c = .ok w := by
  unfold evalRvalueV2 at he
  dsimp only at he
  induction hE : evalPrimitiveOperandV2 (tysOf es) ρ m (.copy ⟨n, []⟩) with
  | error k => rw [hE] at he; induction k <;> injection he
  | ok q =>
    exact match q, hE with
    | (c', l, mm), hE => by
      rw [hE] at he
      dsimp only at he
      have hc : c' = c := by
        exact match prim_inv hE with
        | ⟨t, hO⟩ => by
          have hO' : readPlaceV2 (tysOf es) ρ m false ⟨n, []⟩ =
            .ok (t, some c', l, mm) := hO
          rw [readPlace_imm m false hs] at hO'
          induction ht : Trusted.MirSemantics.getElem? (tysOf es) n with
          | none => rw [ht] at hO'; injection hO'
          | some t' =>
            rw [ht] at hO'
            dsimp only at hO'
            induction hS : unsupportedLocalReadV2 false t' with
            | true => rw [hS] at hO'; injection hO'
            | false =>
              rw [hS] at hO'
              injection hO' with hO'
              injection hO' with _ hO'
              injection hO' with hO' _
              injection hO' with hO'
              exact hO'.symm
      subst hc
      induction hU : evalUnOp .not c' with
      | error k => rw [hU] at he; injection he
      | ok r =>
        rw [hU] at he
        injection he with he
        injection he with he _
        rw [he]

theorem not_bool {c : Val} {b : Bool} (h : evalUnOp .not c = .ok (.bool b)) :
    c = .bool (!b) := by
  cases c with
  | bool x =>
    injection h with h
    injection h with h
    subst h
    rw [bool_not_not]
  | scalar sv =>
    unfold evalUnOp at h
    dsimp only at h
    induction hT : truncateScalar sv.width sv.signed (intNot (decodeScalar sv)) with
    | error k => rw [hT] at h; injection h
    | ok q => exact match q, hT with | (_, _), hT => by rw [hT] at h; cases h
  | _ => injection h

/-- The value of an entry with a key. -/
theorem key_value (h : TableOk vt m es ρ) {n : Nat} {e : Entry}
    (he : Trusted.MirSemantics.getElem? es n = some e) (hM : e.mem = false)
    {rv : Rvalue} {st : Bool} (hk : e.key = some (rv, st)) :
    ∃ v, Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)) ∧
      e.fact.Holds v ∧
      evalRvalueV2 (tysOf es) ρ m e.ty rv vt = .ok (v, ρ, m) := by
  exact match h.slot he with
  | ⟨s, h1, h2⟩ => by
    unfold Entry.Ok at h2
    rw [hM] at h2
    exact match h2 with
    | ⟨v, h3, _, h4, h5, _⟩ => by
      subst h3
      exact ⟨v, h1, h4,
        h5 hk _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)⟩

/-- If entry `k` is the negation of entry `n` and holds `b`, then entry `n`
holds `!b`. -/
theorem negated_ok (h : TableOk vt m es ρ) {n k : Nat} {e e' : Entry}
    {v : Val} {b : Bool}
    (he : Trusted.MirSemantics.getElem? es n = some e) (hM : e.mem = false)
    (hTy : e.ty = .bool)
    (hv : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v)))
    (hn : negated es n e.key = some k)
    (he' : Trusted.MirSemantics.getElem? es k = some e')
    (hM' : e'.mem = false) (hF : e'.fact = .bool b) : v = .bool (!b) := by
  have hNotOf : notOf es n = some k → v = .bool (!b) := by
    intro hN
    exact match findKey_ok hN with
    | ⟨i, e0, st, h1, h2, h3, h4, h5⟩ => by
      rw [Nat.zero_add] at h1
      subst h1
      rw [he'] at h2
      injection h2 with h2
      subst h2
      exact match key_value h he' h3 h4 with
      | ⟨w, _, h7, h8⟩ => by
        rw [hF] at h7
        have h7' : w = .bool b := h7
        subst h7'
        rw [h5] at h8
        exact not_bool (not_value hv h8)
  unfold negated at hn
  induction hK : e.key with
  | none => rw [hK] at hn; exact hNotOf hn
  | some q =>
    exact match q, hK with
    | (rv, st), hK => by
      have hEval : evalRvalueV2 (tysOf es) ρ m .bool rv vt =
          .ok (v, ρ, m) := by
        exact match key_value h he hM hK with
        | ⟨w, h1, _, h3⟩ => by
          rw [hv] at h1
          injection h1 with h1
          injection h1 with h1
          injection h1 with h1
          subst h1
          rw [hTy] at h3
          exact h3
      rw [hK] at hn
      dsimp only at hn
      induction hA : notArg rv with
      | some k' =>
        rw [hA] at hn
        injection hn with hn
        subst hn
        have hrv := notArg_inv hA
        subst hrv
        exact match h.slot he' with
        | ⟨s, h1, h2⟩ => by
          unfold Entry.Ok at h2
          rw [hM'] at h2
          exact match h2 with
          | ⟨w, h3, _, h4, _⟩ => by
            subst h3
            rw [hF] at h4
            have h4' : w = .bool b := h4
            subst h4'
            have h5 := not_value h1 hEval
            injection h5 with h5
            exact h5.symm
      | none =>
        rw [hA] at hn
        dsimp only at hn
        induction hO : opposite es rv with
        | none => rw [hO] at hn; exact hNotOf hn
        | some rv' =>
          rw [hO] at hn
          dsimp only at hn
          induction hFind : findKey .bool rv' es 0 with
          | none => rw [hFind] at hn; exact hNotOf hn
          | some k' =>
            rw [hFind] at hn
            injection hn with hn
            subst hn
            exact match findKey_ok hFind with
            | ⟨i, e0, st', h1, h2, h3, h4, h5⟩ => by
              rw [Nat.zero_add] at h1
              subst h1
              rw [he'] at h2
              injection h2 with h2
              subst h2
              exact match key_value h he' h3 h4 with
              | ⟨w, _, h7, h8⟩ => by
                rw [hF] at h7
                have h7' : w = .bool b := h7
                subst h7'
                rw [h5] at h8
                exact match opposite_ok h hO hEval h8 with
                | ⟨x, h9, h10⟩ => by
                  injection h10 with h10
                  rw [h9, h10, bool_not_not]

/-- What `factAt` says about an entry is true. -/
theorem factAt_ok (h : TableOk vt m es ρ) {n : Nat} {v : Val}
    (hv : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some v))) :
    (factAt es n).Holds v := by
  unfold factAt
  rw [nth_eq]
  induction he : Trusted.MirSemantics.getElem? es n with
  | none => exact trivial
  | some e =>
    exact match h.slot he with
    | ⟨s, h1, h2⟩ => by
      rw [hv] at h1
      injection h1 with h1
      subst h1
      unfold Entry.Ok at h2
      induction hM : e.mem with
      | true =>
        rw [hM] at h2
        exact match h2 with
        | ⟨p, hp⟩ => nomatch hp
      | false =>
        rw [hM] at h2
        exact match h2 with
        | ⟨w, h3, _, h4, _⟩ => by
          injection h3 with h3
          injection h3 with h3
          subst h3
          dsimp only
          induction hF : e.fact with
          | none =>
            cases hTy : e.ty with
            | bool =>
              dsimp only
              induction hN : negated es n e.key with
              | none => exact trivial
              | some k =>
                dsimp only
                rw [nth_eq]
                induction he' : Trusted.MirSemantics.getElem? es k with
                | none => exact trivial
                | some e' =>
                  dsimp only
                  induction hM' : e'.mem with
                  | true => exact trivial
                  | false =>
                    induction hF' : e'.fact with
                    | bool b => exact negated_ok h he hM hTy hv hN he' hM' hF'
                    | _ => exact trivial
            | _ => exact trivial
          | _ => rw [hF] at h4; exact h4

end

end Anneal.EquivV2
