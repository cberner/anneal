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
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Direct.Stmt

public section

/-!
# Arguments of calls without references to locals
(`Anneal.EquivV2.Direct.Args`)

If the original passes a reference to a local, then the other body passes the
value of the local. The called body must then be one that takes the value
(`Cls.val`).
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The local whose value the other body passes instead of the reference
`op`. -/
@[expose] noncomputable def lentOf (cs : List Cls) (op : Operand) :
    Option LocalId :=
  match op with
  | .constant _ => none
  | .copy pl | .move pl =>
    match pl.projection with
    | [] =>
      match nth cs pl.localId with
      | some (.ref k) => some k
      | some .val => some pl.localId
      | some .same | some .own | some (.con _) | none => none
    | _ :: _ => none

/-- An argument of the other body. -/
@[expose] noncomputable def genArg (cs : List Cls) (op : Operand) : Operand :=
  match lentOf cs op with
  | some k => .copy ⟨k, []⟩
  | none => genOp cs op

/-- Whether an argument fits a parameter of class `c`. -/
@[expose] noncomputable def okArg (cs : List Cls) (tys : List MirTy)
    (op : Operand) (c : Cls) : Bool :=
  match c with
  | .val => (lentOf cs op).isSome
  | .same | .own =>
    match lentOf cs op with
    | some _ => false
    | none => okOp cs tys op
  | .ref _ | .con _ => false

/-- What both sides pass for a parameter of class `c`. -/
@[expose] def ArgRel (m m' : MemoryState) (c : Cls) (x x' : MirTy × Val) :
    Prop :=
  match c with
  | .val => ∃ mu a, x = (.ref mu x'.1, refTo a) ∧ m'.nextAllocId ≤ a ∧
      isCellTy x'.1 = true ∧
      (Freed m a ∨ checkValV2 x'.2 x'.1 = true ∧ Holds m a x'.1 (some x'.2))
  | .same | .own | .ref _ | .con _ => x' = x

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' ls₁ ls₁' : List LocalSlot} {k x : LocalId}
  {t t' : MirTy} {v v' : Val}

/-- The original moves a reference to a local out of `x`. -/
theorem Rel.take (hR : Rel Rest cs tys tys' ls ls' m m')
    (hc : (∃ j, Trusted.MirSemantics.getElem? cs x = some (.ref j)) ∨
      Trusted.MirSemantics.getElem? cs x = some .val)
    (hl : SetAt ls x (.immediate none) ls₁) :
    Rel Rest cs tys tys' ls₁ ls' m m' := by
  have hNo : ∀ p, Trusted.MirSemantics.getElem? ls x ≠ some (.indirect p) := by
    intro p hp
    have hO := hR.slots.own_of hp
    induction hc with
    | inl hc => exact match hc with
      | ⟨j, hc⟩ => by have hE := getElem_inj hc hO; injection hE
    | inr hc => have hE := getElem_inj hc hO; injection hE
  have hGo : ∀ {c : Cls}, Trusted.MirSemantics.getElem? cs x = some c →
      (∀ {t t' s'}, Trusted.MirSemantics.getElem? tys x = some t →
        Trusted.MirSemantics.getElem? tys' x = some t' →
          SlotRel Rest m m' ls₁ c t t' (.immediate none) s') →
      Rel Rest cs tys tys' ls₁ ls' m m' := by
    intro c hc hNew
    exact match hR.slots.slot hc with
    | ⟨_, _, _, s', _, _, _, h4, _⟩ =>
      (hR.update hc hl (SetAt.same h4)
        (hR.mems.mono fun _ _ _ ha => match ha with
          | .inl ha => .inl (ha.other hl hNo)
          | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
        (fun hp => absurd hp (hNo _)) (fun g g' => hNew g g')
        (fun hE => by injection hE)
        (fun p hE => hR.slots.noMem x p (hE ▸ h4))).1
  induction hc with
  | inl hc => exact match hc with
    | ⟨j, hc⟩ => hGo hc fun _ _ =>
      ⟨fun _ hE => (by cases hE), fun _ hE => by cases hE⟩
  | inr hc =>
    refine hGo hc fun g g' => ⟨?_, fun _ hE => (by injection hE),
      fun _ hE => by injection hE with hE; injection hE⟩
    exact match hR.slots.slot hc with
    | ⟨_, _, _, _, h1, h2, _, _, h5⟩ => by
      have e := getElem_inj h1 g
      subst e
      have e := getElem_inj h2 g'
      subst e
      exact h5.1

/-- Reading a whole local that holds a reference. -/
theorem ref_use {mu : Mutability} {op : Operand} {s : LocalSlot}
    (hOp : op = .copy ⟨x, []⟩ ∨ op = .move ⟨x, []⟩)
    (ht : Trusted.MirSemantics.getElem? tys x = some (.ref mu t))
    (hs : Trusted.MirSemantics.getElem? ls x = some s)
    (hI : ∀ p, s ≠ .indirect p) {o : Option Val}
    (h : evalOperandToSlotV2 tys ls m op = .ok (t', o, ls₁, m₁)) :
    t' = .ref mu t ∧ s = .immediate o ∧ m₁ = m ∧
      (ls₁ = ls ∨ SetAt ls x (.immediate none) ls₁) := by
  have hNo : ∀ p, Trusted.MirSemantics.getElem? ls x ≠ some (.indirect p) :=
    fun p hp => hI p (getElem_inj hs hp)
  induction hOp with
  | inl hOp =>
    subst hOp
    have h : readPlaceV2 tys ls m false ⟨x, []⟩ = _ := h
    exact match read_open hNo h with
    | ⟨u, hu⟩ => by
      have hE := getElem_inj hs hu
      subst hE
      rw [readPlace_imm m false hs, ht] at h
      have h := (ok_check h).2
      injection h with h
      injection h with e1 h
      injection h with e2 h
      injection h with e3 e4
      subst e2
      exact ⟨e1.symm, rfl, e4.symm, .inl e3.symm⟩
  | inr hOp =>
    subst hOp
    have h : readPlaceV2 tys ls m true ⟨x, []⟩ = _ := h
    exact match read_open hNo h with
    | ⟨u, hu⟩ => by
      have hE := getElem_inj hs hu
      subst hE
      rw [readPlace_imm m true hs, ht] at h
      have h := (ok_check h).2
      have hL : liveUninitSlot (.ref mu t) = .immediate none := rfl
      rw [hL] at h
      cases hS : Trusted.MirSemantics.setElem? ls x (.immediate none) with
      | none => rw [hS] at h; injection h
      | some l =>
        rw [hS] at h
        injection h with h
        injection h with e1 h
        injection h with e2 h
        injection h with e3 e4
        subst e2
        subst e3
        exact ⟨e1.symm, rfl, e4.symm, .inr (setAt_of hS)⟩

theorem lentOf_inv {op : Operand} (h : lentOf cs op = some k) : ∃ x,
    (op = .copy ⟨x, []⟩ ∨ op = .move ⟨x, []⟩) ∧
      (Trusted.MirSemantics.getElem? cs x = some (.ref k) ∨
        x = k ∧ Trusted.MirSemantics.getElem? cs x = some .val) := by
  have hC : ∀ {x : LocalId}, (match nth cs x with
      | some (.ref k) => some k
      | some .val => some x
      | some .same | some .own | some (.con _) | none => none) = some k →
      Trusted.MirSemantics.getElem? cs x = some (.ref k) ∨
        x = k ∧ Trusted.MirSemantics.getElem? cs x = some .val := by
    intro x h
    rw [nth_eq] at h
    cases hc : Trusted.MirSemantics.getElem? cs x with
    | none => rw [hc] at h; injection h
    | some c =>
      rw [hc] at h
      cases c with
      | ref j => injection h with h; subst h; exact .inl rfl
      | val => injection h with h; exact .inr ⟨h, rfl⟩
      | _ => injection h
  exact match op, h with
  | .constant _, h => by injection h
  | .copy ⟨_, _ :: _⟩, h => by injection h
  | .move ⟨_, _ :: _⟩, h => by injection h
  | .copy ⟨x, []⟩, h => ⟨x, .inl rfl, hC h⟩
  | .move ⟨x, []⟩, h => ⟨x, .inr rfl, hC h⟩

/-- A reference to a local is passed as the value of the local. -/
theorem lent_use (hC : ClsOk cs tys) (hR : Rel Rest cs tys tys' ls ls' m m')
    {op : Operand} (hO : lentOf cs op = some k)
    (h : evalOperandToSlotV2 tys ls m op = .ok (t, some v, ls₁, m₁))
    (h' : evalOperandToSlotV2 tys' ls' m' (.copy ⟨k, []⟩) =
      .ok (t', some v', ls₁', m₁')) :
    ArgRel m m' .val (t, v) (t', v') ∧ m₁ = m ∧ m₁' = m' ∧
      Rel Rest cs tys tys' ls₁ ls₁' m m' := by
  have h' : readPlaceV2 tys' ls' m' false ⟨k, []⟩ = _ := h'
  -- What the other side reads.
  have hOther : ∀ {u : MirTy} {s' : LocalSlot},
      Trusted.MirSemantics.getElem? tys' k = some u →
      Trusted.MirSemantics.getElem? ls' k = some s' →
      t' = u ∧ s' = .immediate (some v') ∧ ls₁' = ls' ∧ m₁' = m' := by
    intro u s' g g'
    exact match read_open (fun p => hR.slots.noMem k p) h' with
    | ⟨o, ho⟩ => by
      have hE := getElem_inj g' ho
      subst hE
      rw [readPlace_imm m' false ho, g] at h'
      have h' := (ok_check h').2
      injection h' with h'
      injection h' with e1 h'
      injection h' with e2 h'
      injection h' with e3 e4
      subst e2
      exact ⟨e1.symm, rfl, e3.symm, e4.symm⟩
  have hMoved : ∀ {x : LocalId},
      ((∃ j, Trusted.MirSemantics.getElem? cs x = some (.ref j)) ∨
        Trusted.MirSemantics.getElem? cs x = some .val) →
      (ls₁ = ls ∨ SetAt ls x (.immediate none) ls₁) →
        Rel Rest cs tys tys' ls₁ ls' m m' := by
    intro x hc hl
    induction hl with
    | inl hl => rw [hl]; exact hR
    | inr hl => exact hR.take hc hl
  exact match lentOf_inv hO with
  | ⟨x, hOp, .inl hc⟩ => by
    exact match hC.ref hc, hR.slots.slot hc with
    | ⟨mu, u, g1, g2, g3⟩, ⟨_, _, s, _, h1, _, h3, _, h5⟩ => by
      have hE := getElem_inj h1 g1
      subst hE
      exact match ref_use hOp h1 h3 h5.1 h, h5.2 v, hR.slots.slot g3 with
      | ⟨e1, e2, e3, e4⟩, hV, ⟨_, _, r, r', j1, j2, j3, j4, j5, j6⟩ => by
        have hE := getElem_inj j1 g2
        subst hE
        subst j5
        exact match hV e2, hOther j2 j4 with
        | ⟨a, k1, k2, k3⟩, ⟨f1, f2, f3, f4⟩ => by
          subst e1
          subst f1
          subst k1
          refine ⟨⟨mu, a, rfl, k2, (hC.own g3 g2).1, ?_⟩, e3, f4,
            f3 ▸ hMoved (.inl ⟨_, hc⟩) e4⟩
          exact match k3 with
          | .inr k3 => .inl k3
          | .inl k3 => by
            have hE := getElem_inj j3 k3
            subst hE
            exact match j6 with
            | .inl ⟨_, i1, _⟩ => absurd rfl (i1 _)
            | .inr ⟨b, o, i1, _, i3, i4, i5⟩ => by
              injection i1 with i1
              injection i1 with i1 _
              subst i1
              rw [i3] at f2
              injection f2 with f2
              subst f2
              exact .inr ⟨i4 _ rfl, i5⟩
  | ⟨x, hOp, .inr ⟨hE, hc⟩⟩ => by
    subst hE
    exact match hR.slots.slot hc with
    | ⟨_, _, s, s', h1, h2, h3, h4, ⟨mu, h5⟩, h6, h7⟩ => by
      subst h5
      exact match ref_use hOp h1 h3 h6 h, hOther h2 h4 with
      | ⟨e1, e2, e3, e4⟩, ⟨f1, f2, f3, f4⟩ => by
        exact match h7 v e2 with
        | ⟨a, w, k1, k2, _, k4, k5, k6⟩ => by
          subst e1
          subst f1
          subst k1
          rw [k2] at f2
          injection f2 with f2
          injection f2 with f2
          subst f2
          exact ⟨⟨mu, a, rfl, k4, hC.val hc h1, .inr ⟨k5, k6⟩⟩, e3, f4,
            f3 ▸ hMoved (.inr hc) e4⟩

/-- Pairs of values that both sides pass for parameters of the classes `pcs`. -/
@[expose] def ArgsRel (m m' : MemoryState) :
    List Cls → List (MirTy × Val) → List (MirTy × Val) → Prop
  | [], [], [] => True
  | c :: pcs, x :: xs, y :: ys => ArgRel m m' c x y ∧ ArgsRel m m' pcs xs ys
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => False

/-- Whether arguments fit parameters of the classes `pcs`. -/
@[expose] noncomputable def okArgs (cs : List Cls) (tys : List MirTy) :
    List Operand → List Cls → Bool
  | [], [] => true
  | op :: ops, c :: pcs => okArg cs tys op c && okArgs cs tys ops pcs
  | [], _ :: _ | _ :: _, [] => false

theorem args_cons {op : Operand} {ops : List Operand}
    {args : List (MirTy × Val)}
    (h : evalArgOperandsV2 tys ls m (op :: ops) = .ok (args, ls₁, m₁)) :
    ∃ t v l mm rest, evalOperandToSlotV2 tys ls m op =
        .ok (t, some v, l, mm) ∧
      evalArgOperandsV2 tys l mm ops = .ok (rest, ls₁, m₁) ∧
      args = (t, v) :: rest := by
  unfold evalArgOperandsV2 at h
  cases hE : evalOperandToSlotV2 tys ls m op with
  | error e => rw [hE] at h; injection h
  | ok q =>
    exact match q, hE with
    | (t, none, l, mm), hE => by rw [hE] at h; injection h
    | (t, some v, l, mm), hE => by
      rw [hE] at h
      dsimp only at h
      cases hR : evalArgOperandsV2 tys l mm ops with
      | error e => rw [hR] at h; injection h
      | ok q =>
        exact match q, hR with
        | (rest, l2, m2), hR => by
          rw [hR] at h
          injection h with h
          injection h with h1 h
          injection h with h2 h3
          subst h2
          subst h3
          exact ⟨t, v, l, mm, rest, rfl, hR, h1.symm⟩

/-- Both sides pass the same values, except for references to locals. -/
theorem args_sim (hC : ClsOk cs tys) : ∀ {ops : List Operand} {pcs : List Cls}
    {ls ls' : List LocalSlot} {m m' : MemoryState}
    {args args' : List (MirTy × Val)},
    okArgs cs tys ops pcs = true → Rel Rest cs tys tys' ls ls' m m' →
    evalArgOperandsV2 tys ls m ops = .ok (args, ls₁, m₁) →
    evalArgOperandsV2 tys' ls' m' (ops.map (genArg cs)) =
      .ok (args', ls₁', m₁') →
    m₁ = m ∧ m₁' = m' ∧ Rel Rest cs tys tys' ls₁ ls₁' m m' ∧
      ArgsRel m m' pcs args args'
  | [], [], ls, ls', m, m', args, args', _, hR, h, h' => by
    injection h with h
    injection h with h1 h
    injection h with h2 h3
    injection h' with h'
    injection h' with h1' h'
    injection h' with h2' h3'
    subst h1
    subst h2
    subst h1'
    subst h2'
    exact ⟨h3.symm, h3'.symm, hR, trivial⟩
  | [], _ :: _, _, _, _, _, _, _, hO, _, _, _ => by injection hO
  | _ :: _, [], _, _, _, _, _, _, hO, _, _, _ => by injection hO
  | op :: ops, c :: pcs, ls, ls', m, m', args, args', hO, hR, h, h' => by
    have hO : (okArg cs tys op c && okArgs cs tys ops pcs) = true := hO
    have hOne := bool_and_left hO
    have hO := bool_and_right hO
    exact match args_cons h, args_cons (ops := ops.map (genArg cs)) h' with
    | ⟨t, v, l, mm, rest, g1, g2, g3⟩, ⟨t', v', l', mm', rest', g1', g2',
        g3'⟩ => by
      subst g3
      subst g3'
      have hHead : ArgRel m m' c (t, v) (t', v') ∧ mm = m ∧ mm' = m' ∧
          Rel Rest cs tys tys' l l' m m' := by
        unfold okArg at hOne
        unfold genArg at g1'
        cases hL : lentOf cs op with
        | none =>
          rw [hL] at hOne g1'
          have hS : okOp cs tys op = true →
              (t', v') = (t, v) ∧ mm = m ∧ mm' = m' ∧
                Rel Rest cs tys tys' l l' m m' := by
            intro hOp
            have hS := op_sim hC hR hOp g1 g1'
            have hV := hS.2.1 _ rfl
            injection hV with hV
            exact ⟨by rw [hS.1, hV], hS.2.2⟩
          cases c with
          | same => exact hS hOne
          | own => exact hS hOne
          | _ => injection hOne
        | some k =>
          rw [hL] at hOne g1'
          cases c with
          | val => exact lent_use hC hR hL g1 g1'
          | _ => injection hOne
      exact match hHead with
      | ⟨k1, k2, k3, k4⟩ => by
        subst k2
        subst k3
        exact match args_sim hC hO k4 g2 g2' with
        | ⟨j1, j2, j3, j4⟩ => ⟨j1, j2, j3, k1, j4⟩

end

end Anneal.EquivV2.Direct
