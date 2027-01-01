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
public import Anneal.EquivV2.Arith
public import Anneal.EquivV2.Built
public import Anneal.EquivV2.Intern
public import Anneal.EquivV2.Neutral
public import Anneal.EquivV2.Shift
public import Anneal.EquivV2.Zero

public section

/-!
# One form for equal operators (`Anneal.EquivV2.Normal`)

`normal` orders the operands of a commutative operator and writes `>` as `<`, so
that both ways to write such a computation find the same entry. `copied` finds
the entry of a value that is only copied.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether an operand is an integer, a boolean, or a character that is not in
memory. -/
@[expose] noncomputable def isPrim (es : List Entry) : Operand → Bool
  | .constant c => constOk c && isPrimitiveReadableTy c.ty
  | .copy pl =>
    match pl.projection, nth es pl.localId with
    | [], some e => !e.mem && isPrimitiveReadableTy e.ty
    | _, _ => false
  | .move _ => false

/-- Whether `b` goes before `a`. Constants go last. -/
@[expose] def outOfOrder : Operand → Operand → Bool
  | .constant _, .copy _ => true
  | .copy p, .copy q => Nat.blt q.localId p.localId
  | _, _ => false

/-- Whether an entry is computed by `rv`. -/
@[expose] noncomputable def hasKey (rv : Rvalue) : List Entry → Bool
  | [] => false
  | e :: es =>
    match e.key with
    | some (rv', _) =>
      match rvalueEq rv' rv with
      | true => true
      | false => hasKey rv es
    | none => hasKey rv es

/-- Whether to exchange the operands of a commutative operation. If there is an
entry for it, then its order counts, because entries can get other numbers after
the operands were put in order. -/
@[expose] noncomputable def exchange (es : List Entry) (op : BinOp)
    (a b : Operand) : Bool :=
  match outOfOrder a b with
  | false =>
    match hasKey (.binaryOp op a b) es with
    | true => false
    | false => hasKey (.binaryOp op b a) es
  | true =>
    match hasKey (.binaryOp op b a) es with
    | true => true
    | false => !hasKey (.binaryOp op a b) es

/-- A comparison, or a test for equality if it compares an unsigned integer with
zero. -/
@[expose] noncomputable def zeroTest (op : BinOp) (a b : Operand) : Rvalue :=
  match op with
  | .lt =>
    match isZero a with
    | true => .binaryOp .ne b a
    | false => .binaryOp .lt a b
  | .le =>
    match isZero b with
    | true => .binaryOp .eq a b
    | false => .binaryOp .le a b
  | op => .binaryOp op a b

/-- An operation, or a simpler one with the same result. -/
@[expose] noncomputable def simpler (es : List Entry) (op : BinOp)
    (a b : Operand) : Rvalue :=
  match strength es op a b with
  | some rv => rv
  | none => zeroTest op a b

/-- The form of a right-hand side that is looked up in the table. -/
@[expose] noncomputable def normal (es : List Entry) (rv : Rvalue) : Rvalue :=
  match rv with
  | .binaryOp op a b =>
    match isPrim es a && isPrim es b with
    | false => rv
    | true =>
      match mirrored op with
      | some op' => simpler es op' b a
      | none =>
        match commutes op && exchange es op a b with
        | true => simpler es op b a
        | false => simpler es op a b
  | _ => rv

/-- Entry `n`, if it has a value of type `d`. -/
@[expose] noncomputable def holds (es : List Entry) (d : MirTy) (n : Nat) :
    Option Nat :=
  match nth es n with
  | some e =>
    match !e.mem && MirTy.beq e.ty d with
    | true => some n
    | false => none
  | none => none

/-- The entry whose value a right-hand side of type `d` returns: it copies the
entry, or borrows again what the reference in it points to. -/
@[expose] noncomputable def copied (es : List Entry) (d : MirTy) :
    Rvalue → Option Nat
  | .use (.copy pl) | .useRetag (.copy pl) =>
    match pl.projection with
    | [] => holds es d pl.localId
    | _ => none
  | .ref _ pl =>
    match pl.projection with
    | [.deref] => holds es d pl.localId
    | _ => none
  | _ => none

/-- The entry for the value of an operand of type `d` that only reads. -/
@[expose] noncomputable def readOf (es : List Entry) (d : MirTy) :
    Option Operand → Option (List Entry × Nat)
  | some (.copy pl) =>
    match holds es d pl.localId with
    | some n => some (es, n)
    | none => none
  | some (.constant c) =>
    match MirTy.beq c.ty d with
    | true => some (intern es d (.use (.constant c)) true)
    | false => none
  | _ => none

/-- The entry for the value of a right-hand side whose loads have entries. -/
@[expose] noncomputable def plainEntry (es : List Entry) (d : MirTy)
    (rv : Rvalue) (st : Bool) : List Entry × Nat :=
  match copied es d rv with
  | some n => (es, n)
  | none =>
    match readOf es d (builtOp es rv) with
    | some r => r
    | none =>
      match readOf es d (neutralOp es rv) with
      | some r => r
      | none => intern es d (normal es rv) st

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot}

/-- A primitive operand evaluates to a value, or to an error that no other
reading of the operand avoids. -/
theorem prim_read (h : TableOk vt m es ρ) {a : Operand}
    (ha : isPrim es a = true) {τ' : List MirTy} {ρ' : List LocalSlot}
    (m' : MemoryState) (hτ : Grows (tysOf es) τ') (hρ : Grows ρ ρ') :
    (∃ v, evalPrimitiveOperandV2 τ' ρ' m' a = .ok (v, ρ', m')) ∨
      (∃ k, evalOperandToSlotV2 τ' ρ' m' a = .error k ∧
        evalPrimitiveOperandV2 τ' ρ' m' a = .error k) ∨
      evalPrimitiveOperandV2 τ' ρ' m' a = .error .undefined := by
  have hOf : ∀ {t : MirTy} {o : Option Val},
      evalOperandToSlotV2 τ' ρ' m' a = .ok (t, o, ρ', m') →
      isPrimitiveReadableTy t = true →
      (∃ v, evalPrimitiveOperandV2 τ' ρ' m' a = .ok (v, ρ', m')) ∨
        (∃ k, evalOperandToSlotV2 τ' ρ' m' a = .error k ∧
          evalPrimitiveOperandV2 τ' ρ' m' a = .error k) ∨
        evalPrimitiveOperandV2 τ' ρ' m' a = .error .undefined := by
    intro t o hE hP
    rw [prim_of hE, hP]
    induction o with
    | none => exact .inr (.inr rfl)
    | some v => exact .inl ⟨v, rfl⟩
  have hErr : ∀ {k : FaultKind}, evalOperandToSlotV2 τ' ρ' m' a = .error k →
      evalPrimitiveOperandV2 τ' ρ' m' a = .error k := by
    intro k hE
    unfold evalPrimitiveOperandV2
    rw [hE]
  induction a with
  | move pl => injection ha
  | constant c =>
    have hc := bool_and_left ha
    have hR := const_relist τ' τ' ρ' ρ' m' m' hc
    induction hE : evalOperandToSlotV2 τ' ρ' m' (.constant c) with
    | error k => exact .inr (.inl ⟨k, rfl, hErr hE⟩)
    | ok q =>
      exact match q, hE with
      | (t, o, l, mm), hE => by
        rw [hE] at hR
        injection hR with hR
        injection hR with _ hR
        injection hR with _ hR
        injection hR with h1 h2
        subst h1
        subst h2
        rw [← hE]
        refine hOf hE ?_
        rw [const_ty _ _ _ hc hE]
        exact bool_and_right ha
  | copy pl =>
    exact match pl with
    | ⟨n, ps⟩ => by
      cases ps with
      | cons p ps => injection ha
      | nil =>
        unfold isPrim at ha
        dsimp only at ha
        induction he : Trusted.MirSemantics.getElem? es n with
        | none => rw [nth_eq, he] at ha; injection ha
        | some e =>
          rw [nth_eq, he] at ha
          have hM := bool_not_true_eq_false (bool_and_left ha)
          exact match h.slot he with
          | ⟨s, h1, h2⟩ => by
            unfold Entry.Ok at h2
            rw [hM] at h2
            exact match h2 with
            | ⟨v, h3, _⟩ => by
              subst h3
              have hE : evalOperandToSlotV2 τ' ρ' m' (.copy ⟨n, []⟩) =
                  if unsupportedLocalReadV2 false e.ty then .error .unsupported
                  else .ok (e.ty, some v, ρ', m') := by
                change readPlaceV2 τ' ρ' m' false ⟨n, []⟩ = _
                rw [readPlace_imm m' false (hρ h1), hτ (tysOf_get he)]
                dsimp only
                induction unsupportedLocalReadV2 false e.ty <;> rfl
              induction hU : unsupportedLocalReadV2 false e.ty with
              | true =>
                rw [hU] at hE
                exact .inr (.inl ⟨_, hE, hErr hE⟩)
              | false =>
                rw [hU] at hE
                exact hOf hE (bool_and_right ha)

/-- Exchange the operands of an operator. -/
theorem swap_ok (h : TableOk vt m es ρ) {a b : Operand}
    (ha : isPrim es a = true) (hb : isPrim es b = true) {op op' : BinOp}
    (hop : op ≠ .offset) (hop' : op' ≠ .offset)
    (hE : ∀ {τ : List MirTy} {ls : List LocalSlot} {mm : MemoryState}
      {x y : Val}, evalPrimitiveOperandV2 τ ls mm a = .ok (x, ls, mm) →
        evalPrimitiveOperandV2 τ ls mm b = .ok (y, ls, mm) →
          evalBinOp op x y = evalBinOp op' y x) {d : MirTy} {st : Bool}
    {v : Val} (hC : Computes vt m (tysOf es) ρ d (.binaryOp op a b) st v) :
    Computes vt m (tysOf es) ρ d (.binaryOp op' b a) st v := by
  intro τ' ρ' m' hτ hρ hm
  have he := hC τ' ρ' m' hτ hρ hm
  rw [evalRvalue_binary hop] at he
  rw [evalRvalue_binary hop']
  exact match prim_read h ha m' hτ hρ with
  | .inr (.inr h1) => by rw [h1] at he; injection he
  | .inr (.inl ⟨k, h1, h2⟩) => by
    rw [h2] at he
    induction k with
    | undefined => injection he
    | unsupported =>
      dsimp only at he
      exact match floatBin_error (op := op) (b := b) (d := d) h1,
          fnPtrBin_error (op := op) (b := b) (d := d) h1 with
      | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
        rw [h3, h4] at he
        induction k1 <;> injection he
  | .inl ⟨x, h1⟩ => by
    rw [h1] at he
    dsimp only at he
    exact match prim_read h hb m' hτ hρ with
    | .inr (.inr h2) => by rw [h2] at he; injection he
    | .inr (.inl ⟨k, _, h2⟩) => by rw [h2] at he; injection he
    | .inl ⟨y, h2⟩ => by
      rw [h2] at he
      rw [h2]
      dsimp only at he
      dsimp only
      rw [h1]
      dsimp only
      rw [← hE h1 h2]
      exact he

/-- `zeroTest` computes the same as the comparison. -/
theorem zeroTest_ok (h : TableOk vt m es ρ) {a b : Operand}
    (ha : isPrim es a = true) (hb : isPrim es b = true) {op : BinOp}
    {d : MirTy} {st : Bool} {v : Val}
    (hC : Computes vt m (tysOf es) ρ d (.binaryOp op a b) st v) :
    Computes vt m (tysOf es) ρ d (zeroTest op a b) st v := by
  induction op with
  | lt =>
    unfold zeroTest
    dsimp only
    induction hZ : isZero a with
    | false => exact hC
    | true =>
      exact swap_ok h ha hb (fun hc => by cases hc) (fun hc => by cases hc)
        (fun h1 _ => (compare_zero (isZero_ok hZ h1) _).1) hC
  | le =>
    unfold zeroTest
    dsimp only
    induction hZ : isZero b with
    | false => exact hC
    | true =>
      exact swap_ok h hb ha (fun hc => by cases hc) (fun hc => by cases hc)
        (fun _ _ => evalBinOp_comm rfl _ _)
        (swap_ok h ha hb (fun hc => by injection hc) (fun hc => by injection hc)
          (fun _ h2 => (compare_zero (isZero_ok hZ h2) _).2.trans
            (evalBinOp_comm rfl _ _)) hC)
  | _ => exact hC

/-- Replace an operator and its second operand. -/
theorem replace_ok (h : TableOk vt m es ρ) {a b b' : Operand}
    (ha : isPrim es a = true) (hb : isPrim es b = true) {op op' : BinOp}
    (hop : op ≠ .offset) (hop' : op' ≠ .offset)
    (hE : ∀ {τ : List MirTy} {ls : List LocalSlot} {mm : MemoryState}
      {x y u : Val}, Grows (tysOf es) τ → Grows ρ ls →
        evalPrimitiveOperandV2 τ ls mm a = .ok (x, ls, mm) →
        evalPrimitiveOperandV2 τ ls mm b = .ok (y, ls, mm) →
        evalBinOp op x y = .ok u →
        ∃ y', evalPrimitiveOperandV2 τ ls mm b' = .ok (y', ls, mm) ∧
          evalBinOp op' x y' = .ok u) {d : MirTy} {st : Bool}
    {v : Val} (hC : Computes vt m (tysOf es) ρ d (.binaryOp op a b) st v) :
    Computes vt m (tysOf es) ρ d (.binaryOp op' a b') st v := by
  intro τ' ρ' m' hτ hρ hm
  have he := hC τ' ρ' m' hτ hρ hm
  rw [evalRvalue_binary hop] at he
  rw [evalRvalue_binary hop']
  exact match prim_read h ha m' hτ hρ with
  | .inr (.inr h1) => by rw [h1] at he; injection he
  | .inr (.inl ⟨k, h1, h2⟩) => by
    rw [h2] at he
    induction k with
    | undefined => injection he
    | unsupported =>
      dsimp only at he
      exact match floatBin_error (op := op) (b := b) (d := d) h1,
          fnPtrBin_error (op := op) (b := b) (d := d) h1 with
      | ⟨k1, h3⟩, ⟨k2, h4⟩ => by
        rw [h3, h4] at he
        induction k1 <;> injection he
  | .inl ⟨x, h1⟩ => by
    rw [h1] at he
    rw [h1]
    dsimp only at he
    dsimp only
    exact match prim_read h hb m' hτ hρ with
    | .inr (.inr h2) => by rw [h2] at he; injection he
    | .inr (.inl ⟨k, _, h2⟩) => by rw [h2] at he; injection he
    | .inl ⟨y, h2⟩ => by
      rw [h2] at he
      dsimp only at he
      induction h3 : evalBinOp op x y with
      | error k => rw [h3] at he; injection he
      | ok u =>
        rw [h3] at he
        injection he with he
        injection he with he _
        subst he
        exact match hE hτ hρ h1 h2 h3 with
        | ⟨y', h4, h5⟩ => by
          rw [h4]
          dsimp only
          rw [h5]

theorem strength_ok (h : TableOk vt m es ρ) {a b : Operand}
    (ha : isPrim es a = true) (hb : isPrim es b = true) {op : BinOp}
    {rv : Rvalue} (hS : strength es op a b = some rv) {d : MirTy} {st : Bool}
    {v : Val} (hC : Computes vt m (tysOf es) ρ d (.binaryOp op a b) st v) :
    Computes vt m (tysOf es) ρ d rv st v := by
  unfold strength at hS
  induction hU : uintOf es a with
  | none => rw [hU] at hS; injection hS
  | some w =>
    induction hN : constNat b with
    | none => rw [hU, hN] at hS; injection hS
    | some n =>
      rw [hU, hN] at hS
      dsimp only at hS
      induction hA : asPower op w n with
      | none => rw [hA] at hS; injection hS
      | some q =>
        exact match q, hA with
        | (op', k), hA => by
          rw [hA] at hS
          injection hS with hS
          subst hS
          have hO := asPower_ne hA
          refine replace_ok h ha hb hO.1 hO.2.1
            (fun {τ ls mm x y u} hτ hρ h1 h2 h3 => ?_) hC
          exact match uintOf_ok h hU hτ hρ h1 with
          | ⟨b1, hx, hb1⟩ => by
            subst hx
            exact ⟨_, uint_ok hO.2.2,
              asPower_ok hA hb1 (constNat_ok hN h2) h3⟩

theorem simpler_ok (h : TableOk vt m es ρ) {a b : Operand}
    (ha : isPrim es a = true) (hb : isPrim es b = true) {op : BinOp}
    {d : MirTy} {st : Bool} {v : Val}
    (hC : Computes vt m (tysOf es) ρ d (.binaryOp op a b) st v) :
    Computes vt m (tysOf es) ρ d (simpler es op a b) st v := by
  unfold simpler
  induction hS : strength es op a b with
  | none => exact zeroTest_ok h ha hb hC
  | some rv => exact strength_ok h ha hb hS hC

theorem normal_ok (h : TableOk vt m es ρ) {d : MirTy} {rv : Rvalue} {st : Bool}
    {v : Val} (hC : Computes vt m (tysOf es) ρ d rv st v) :
    Computes vt m (tysOf es) ρ d (normal es rv) st v := by
  induction rv with
  | binaryOp op a b =>
    unfold normal
    dsimp only
    induction hP : isPrim es a && isPrim es b with
    | false => exact hC
    | true =>
      have ha := bool_and_left hP
      have hb := bool_and_right hP
      induction hM : mirrored op with
      | some op' =>
        exact simpler_ok h hb ha
          (swap_ok h ha hb (fun hc => by subst hc; injection hM)
            (fun hc => by subst hc; cases op <;> cases hM)
            (fun _ _ => evalBinOp_mirror hM _ _) hC)
      | none =>
        dsimp only
        induction hO : commutes op && exchange es op a b with
        | false => exact simpler_ok h ha hb hC
        | true =>
          have hc := bool_and_left hO
          have hop : op ≠ .offset := fun hc' => by subst hc'; injection hc
          exact simpler_ok h hb ha
            (swap_ok h ha hb hop hop (fun _ _ => evalBinOp_comm hc _ _) hC)
  | _ => exact hC

theorem holds_inv {d : MirTy} {k n : Nat} (h : holds es d k = some n) :
    k = n ∧ ∃ e, Trusted.MirSemantics.getElem? es n = some e ∧
      e.mem = false ∧ e.ty = d := by
  unfold holds at h
  induction he : Trusted.MirSemantics.getElem? es k with
  | none => rw [nth_eq, he] at h; injection h
  | some e =>
    rw [nth_eq, he] at h
    dsimp only at h
    induction hb : !e.mem && MirTy.beq e.ty d with
    | false => rw [hb] at h; injection h
    | true =>
      rw [hb] at h
      injection h with h
      subst h
      exact ⟨rfl, e, he, bool_not_true_eq_false (bool_and_left hb),
        AutoV2.mirTy_beq_sound _ _ (bool_and_right hb)⟩

/-- The right-hand sides that `copied` looks through. -/
@[expose] def IsCopy (n : Nat) (rv : Rvalue) : Prop :=
  (rv = .use (.copy ⟨n, []⟩) ∨ rv = .useRetag (.copy ⟨n, []⟩)) ∨
    ∃ mu, rv = .ref mu ⟨n, [.deref]⟩

theorem copied_inv {d : MirTy} {rv : Rvalue} {n : Nat}
    (h : copied es d rv = some n) :
    IsCopy n rv ∧ ∃ e, Trusted.MirSemantics.getElem? es n = some e ∧
      e.mem = false ∧ e.ty = d := by
  induction rv with
  | use op =>
    exact match op, h with
    | .copy ⟨k, []⟩, h => by
      have hH := holds_inv (show holds es d k = some n from h)
      rw [hH.1]
      exact ⟨.inl (.inl rfl), hH.2⟩
    | .copy ⟨_, _ :: _⟩, h => nomatch h
    | .move _, h => nomatch h
    | .constant _, h => nomatch h
  | useRetag op =>
    exact match op, h with
    | .copy ⟨k, []⟩, h => by
      have hH := holds_inv (show holds es d k = some n from h)
      rw [hH.1]
      exact ⟨.inl (.inr rfl), hH.2⟩
    | .copy ⟨_, _ :: _⟩, h => nomatch h
    | .move _, h => nomatch h
    | .constant _, h => nomatch h
  | ref mu pl =>
    exact match pl, h with
    | ⟨k, [.deref]⟩, h => by
      have hH := holds_inv (show holds es d k = some n from h)
      rw [hH.1]
      exact ⟨.inr ⟨mu, rfl⟩, hH.2⟩
    | ⟨_, []⟩, h => nomatch h
    | ⟨_, .deref :: _ :: _⟩, h => nomatch h
    | ⟨_, .field _ _ :: _⟩, h => nomatch h
    | ⟨_, .index _ :: _⟩, h => nomatch h
    | ⟨_, .constantIndex _ _ _ :: _⟩, h => nomatch h
    | ⟨_, .subslice _ _ _ :: _⟩, h => nomatch h
    | ⟨_, .downcast _ :: _⟩, h => nomatch h
    | ⟨_, .unsupported :: _⟩, h => nomatch h
  | _ => injection h

/-- Borrowing again what a reference points to returns the reference. -/
theorem reborrow_value {τ : List MirTy} {n : Nat} {d : MirTy} {w v : Val}
    {mu : Mutability}
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some w)))
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalRvalueV2 τ ρ m d (.ref mu ⟨n, [.deref]⟩) vt =
      .ok (v, ls1, m1)) : v = w := by
  induction ref_inv he with
  | inr hL =>
    exact match hL with
    | ⟨_, _, _, s, u, hs', hr, hE⟩ => by
      injection hE with hE _
      subst hE
      rw [hs] at hs'
      injection hs' with hs'
      subst hs'
      unfold reborrowPanicLocation at hr
      have hr := (ok_check hr).2
      dsimp only at hr
      revert hr
      induction checkValV2 w .opaquePanicLocation with
      | true => intro hr; injection hr with hr; exact hr.symm
      | false => intro hr; injection hr
  | inl he =>
  unfold evalRefRvalueV2 at he
  dsimp only at he
  rw [hs] at he
  induction ht : Trusted.MirSemantics.getElem? τ n with
  | none => rw [ht] at he; injection he
  | some t =>
    rw [ht] at he
    cases t with
    | ref sm pt =>
      dsimp only at he
      induction h1 : Mutability.beq sm .shared && Mutability.beq mu .mut with
      | true => rw [h1] at he; injection he
      | false =>
        rw [h1] at he
        induction h2 : !MirTy.beq d (.ref mu pt) with
        | true => rw [h2] at he; injection he
        | false =>
          rw [h2] at he
          have he : (match refValidInMemWithVTables vt m mu pt w with
            | .error k => Except.error k
            | .ok () => .ok (w, ρ, m)) = .ok (v, ls1, m1) := he
          induction h3 : refValidInMemWithVTables vt m mu pt w with
          | error k => rw [h3] at he; injection he
          | ok u =>
            rw [h3] at he
            injection he with he
            injection he with he _
            exact he.symm
    | _ => injection he

/-- A copy of an entry has the value of the entry. -/
theorem copy_value {τ : List MirTy} {n : Nat} {d : MirTy} {w v : Val}
    {rv : Rvalue}
    (hrv : rv = .use (.copy ⟨n, []⟩) ∨ rv = .useRetag (.copy ⟨n, []⟩))
    (hs : Trusted.MirSemantics.getElem? ρ n = some (.immediate (some w)))
    {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalRvalueV2 τ ρ m d rv vt = .ok (v, ls1, m1)) : v = w := by
  have hRead : evalOperandToSlotV2 τ ρ m (.copy ⟨n, []⟩) =
      match Trusted.MirSemantics.getElem? τ n with
      | none => .error .unsupported
      | some t =>
        if unsupportedLocalReadV2 false t then .error .unsupported
        else .ok (t, some w, ρ, m) :=
    readPlace_imm m false hs
  induction ht : Trusted.MirSemantics.getElem? τ n with
  | none =>
    rw [ht] at hRead
    induction hrv with
    | inl h => subst h; unfold evalRvalueV2 at he; dsimp only at he; rw [hRead] at he; cases he
    | inr h => subst h; unfold evalRvalueV2 at he; dsimp only at he; rw [hRead] at he; cases he
  | some t =>
    rw [ht] at hRead
    dsimp only at hRead
    induction hS : unsupportedLocalReadV2 false t with
    | true =>
      rw [hS] at hRead
      induction hrv with
      | inl h => subst h; unfold evalRvalueV2 at he; dsimp only at he; rw [hRead] at he; cases he
      | inr h => subst h; unfold evalRvalueV2 at he; dsimp only at he; rw [hRead] at he; cases he
    | false =>
      rw [hS] at hRead
      induction hrv with
      | inl h =>
        subst h
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hRead] at he
        change (if !MirTy.beq t d then _ else _) = _ at he
        induction hB : !MirTy.beq t d with
        | true => rw [hB] at he; injection he
        | false =>
          rw [hB] at he
          injection he with he
          injection he with he _
          exact he.symm
      | inr h =>
        subst h
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hRead] at he
        change (if !MirTy.beq t d then _ else _) = _ at he
        induction hB : !MirTy.beq t d with
        | true => rw [hB] at he; injection he
        | false =>
          rw [hB] at he
          dsimp only at he
          induction hR : !(if !tyHasDynV2 t then refsValidInMem m t w
              else refsValidInMemWithVTables vt m t w) with
          | true => rw [hR] at he; injection he
          | false =>
            rw [hR] at he
            injection he with he
            injection he with he _
            exact he.symm

/-- `readOf` finds or adds the entry for the value of an operand. -/
theorem readOf_ok (h : TableOk vt m es ρ) {d t : MirTy} {a : Operand}
    (ha : isRead es a = true) {r : List Entry × Nat}
    (hr : readOf es d (some a) = some r) {v : Val}
    (hE : evalOperandToSlotV2 (tysOf es) ρ m a = .ok (t, some v, ρ, m))
    (hv : checkValV2 v d = true) : ∃ ρ', Added vt m es ρ r.1 ρ' r.2 d v := by
  induction a with
  | move pl => injection ha
  | copy pl =>
    exact match pl, ha, hr, hE with
    | ⟨_, _ :: _⟩, ha, _, _ => by injection ha
    | ⟨k, []⟩, ha, hr, hE => by
      unfold readOf at hr
      dsimp only at hr
      induction hH : holds es d k with
      | none => rw [hH] at hr; injection hr
      | some n =>
        rw [hH] at hr
        injection hr with hr
        subst hr
        exact match holds_inv hH with
        | ⟨h1, e, h2, h3, h4⟩ => by
          subst h1
          exact match h.value h2 h3 with
          | ⟨w, h5, _⟩ => by
            have hE : readPlaceV2 (tysOf es) ρ m false ⟨k, []⟩ =
              .ok (t, some v, ρ, m) := hE
            rw [readPlace_imm m false h5, tysOf_get h2] at hE
            dsimp only at hE
            induction hS : unsupportedLocalReadV2 false e.ty with
            | true => rw [hS] at hE; injection hE
            | false =>
              rw [hS] at hE
              injection hE with hE
              injection hE with _ hE
              injection hE with hE _
              injection hE with hE
              subst hE
              exact ⟨ρ, h, Grows.refl _, Grows.refl _,
                (tysOf_get h2).trans (congrArg some h4), h5⟩
  | constant c =>
    unfold readOf at hr
    dsimp only at hr
    induction hB : MirTy.beq c.ty d with
    | false => rw [hB] at hr; injection hr
    | true =>
      rw [hB] at hr
      injection hr with hr
      subst hr
      have hT := (const_ty _ _ _ ha hE).trans
        (AutoV2.mirTy_beq_sound _ _ hB)
      subst hT
      refine intern_ok h (fun τ' ρ' m' _ _ _ => ?_) hv
      have hR := const_relist (tysOf es) τ' ρ ρ' m m' ha
      rw [hE] at hR
      unfold evalRvalueV2
      dsimp only
      rw [hR]
      change (if !MirTy.beq t t then Except.error FaultKind.unsupported
        else .ok (v, ρ', m')) = _
      rw [AutoV2.mirTy_beq_refl]
      rfl

/-- `plainEntry` finds or adds the entry for a computed value. -/
theorem plainEntry_ok (h : TableOk vt m es ρ) {d : MirTy} {rv : Rvalue}
    {st : Bool} {v : Val} (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hv : checkValV2 v d = true) :
    ∃ ρ', Added vt m es ρ (plainEntry es d rv st).1 ρ'
      (plainEntry es d rv st).2 d v := by
  unfold plainEntry
  induction hc : copied es d rv with
  | none =>
    dsimp only
    induction hr : readOf es d (builtOp es rv) with
    | none =>
      dsimp only
      induction hr : readOf es d (neutralOp es rv) with
      | none => exact intern_ok h (normal_ok h hC) hv
      | some r =>
        induction hb : neutralOp es rv with
        | none => rw [hb] at hr; injection hr
        | some a =>
          rw [hb] at hr
          have hE := hC _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)
          exact match neutralOp_ok h hb hE with
          | ⟨t, h1⟩ => readOf_ok h (neutralOp_read h hb) hr h1 hv
    | some r =>
      induction hb : builtOp es rv with
      | none => rw [hb] at hr; injection hr
      | some a =>
        rw [hb] at hr
        have hE := hC _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)
        exact match builtOp_ok h hb hE with
        | ⟨t, h1⟩ => readOf_ok h (builtOp_read hb) hr h1 hv
  | some n =>
    exact match copied_inv hc with
    | ⟨h1, e, h2, h3, h4⟩ => by
      subst h4
      exact match h.slot h2 with
      | ⟨s, h5, h6⟩ => by
        unfold Entry.Ok at h6
        rw [h3] at h6
        exact match h6 with
        | ⟨w, h7, _⟩ => by
          subst h7
          have hE := hC _ _ m (Grows.refl _) (Grows.refl _) (.inl rfl)
          have hw : v = w := match h1 with
            | .inl h1 => copy_value h1 h5 hE
            | .inr ⟨_, h1⟩ => reborrow_value h5 (by rw [h1] at hE; exact hE)
          subst hw
          exact ⟨ρ, h, Grows.refl _, Grows.refl _, tysOf_get h2, h5⟩

end

end Anneal.EquivV2
