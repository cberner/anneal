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
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Rename
public import Anneal.EquivV2.Table
public import Anneal.EquivV2.Direct.Cells

public section

/-!
# Two frames, one without references to its locals
(`Anneal.EquivV2.Direct.Rel`)

The original takes references to some of its locals, which moves them into
memory. The other body has the same locals, but uses them directly. `Cls` says
how each local of the original appears there, and `Slots` says what this means
for the slots of two frames.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- How a local of the original appears in the other body. -/
inductive Cls where
  /-- With the same value. The original takes no reference to it. -/
  | same
  /-- With the same value. The original may have it in memory. -/
  | own
  /-- Not at all: it is a reference to local `k`. -/
  | ref (k : LocalId)
  /-- A parameter that is a reference to a local of a caller. The other body
  gets the value instead. -/
  | val
  /-- A reference to a constant, or to an entry of a constant array. The other
  body has the value, of type `u`, instead. -/
  | con (u : MirTy)

/-- Local `s` of the original may be in memory. In the other body, it is `s'`,
which may have no value. -/
@[expose] def OwnOk (m m' : MemoryState) (t : MirTy) (s s' : LocalSlot) :
    Prop :=
  (s' = s ∧ (∀ p, s ≠ .indirect p) ∧
    ∀ v, s = .immediate (some v) → checkValV2 v t = true) ∨
  ∃ a o, s = .indirect ⟨a, 0⟩ ∧ m'.nextAllocId ≤ a ∧ s' = .immediate o ∧
    (∀ v, o = some v → checkValV2 v t = true) ∧ Holds m a t o

/-- Nothing can be read from or written to allocation `a` any more. -/
@[expose] def Freed (m : MemoryState) (a : AllocId) : Prop :=
  ∃ al, look m a = some al ∧ al.live = false

/-- A reference `s` to local `k`. It points to the memory of `k`, or to memory
that was freed. -/
@[expose] def RefOk (m m' : MemoryState) (ls : List LocalSlot) (k : LocalId)
    (s : LocalSlot) : Prop :=
  (∀ p, s ≠ .indirect p) ∧ ∀ v, s = .immediate (some v) →
    ∃ a, v = refTo a ∧ m'.nextAllocId ≤ a ∧
      (Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨a, 0⟩) ∨
        Freed m a)

/-- A reference `s` to a local of a caller, whose memory is in `Rest`. The other
body has its value `s'`. -/
@[expose] def LentOk (Rest : AllocId → Prop) (m m' : MemoryState) (t : MirTy)
    (s s' : LocalSlot) : Prop :=
  (∀ p, s ≠ .indirect p) ∧ ∀ w, s = .immediate (some w) → ∃ a v,
    w = refTo a ∧ s' = .immediate (some v) ∧ Rest a ∧ m'.nextAllocId ≤ a ∧
      checkValV2 v t = true ∧ Holds m a t (some v)

/-- A reference `s` to a constant. The other body has its value `s'`. -/
@[expose] def ConOk (m m' : MemoryState) (u : MirTy) (s s' : LocalSlot) :
    Prop :=
  (∀ p, s ≠ .indirect p) ∧ ∀ w, s = .immediate (some w) → ∃ v,
    s' = .immediate (some v) ∧ ConstRef m m' u w v

/-- What the class of a local says about its types and slots. -/
@[expose] def SlotRel (Rest : AllocId → Prop) (m m' : MemoryState)
    (ls : List LocalSlot) (c : Cls) (t t' : MirTy) (s s' : LocalSlot) : Prop :=
  match c with
  | .same => t' = t ∧ s' = s
  | .own => t' = t ∧ OwnOk m m' t s s'
  | .ref k => RefOk m m' ls k s
  | .val => (∃ mu, t = .ref mu t') ∧ LentOk Rest m m' t' s s'
  | .con u => t' = u ∧ ConOk m m' u s s'

/-- The slots of two frames whose locals have the classes `cs`. The memory of
the callers is in `Rest`. -/
structure Slots (Rest : AllocId → Prop) (m m' : MemoryState) (cs : List Cls)
    (tys tys' : List MirTy) (ls ls' : List LocalSlot) : Prop where
  slot : ∀ {k : LocalId} {c : Cls},
    Trusted.MirSemantics.getElem? cs k = some c → ∃ t t' s s',
      Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? tys' k = some t' ∧
      Trusted.MirSemantics.getElem? ls k = some s ∧
      Trusted.MirSemantics.getElem? ls' k = some s' ∧
      SlotRel Rest m m' ls c t t' s s'
  cls : ∀ {k : LocalId} {s : LocalSlot},
    Trusted.MirSemantics.getElem? ls k = some s →
      ∃ c, Trusted.MirSemantics.getElem? cs k = some c
  noMem : ∀ (k : LocalId) (p : MemPlace),
    Trusted.MirSemantics.getElem? ls' k ≠ some (.indirect p)
  inj : ∀ {j k : LocalId} {p q : MemPlace},
    Trusted.MirSemantics.getElem? ls j = some (.indirect p) →
    Trusted.MirSemantics.getElem? ls k = some (.indirect q) →
    p.allocId = q.allocId → j = k
  apart : ∀ {k : LocalId} {p : MemPlace},
    Trusted.MirSemantics.getElem? ls k = some (.indirect p) → ¬ Rest p.allocId

/-- `ls₁` is `ls` with slot `s` for local `k`. -/
structure SetAt (ls : List LocalSlot) (k : LocalId) (s : LocalSlot)
    (ls₁ : List LocalSlot) : Prop where
  here : Trusted.MirSemantics.getElem? ls₁ k = some s
  other : ∀ {j : LocalId}, j ≠ k →
    Trusted.MirSemantics.getElem? ls₁ j = Trusted.MirSemantics.getElem? ls j

theorem SetAt.same {ls : List LocalSlot} {k : LocalId} {s : LocalSlot}
    (h : Trusted.MirSemantics.getElem? ls k = some s) : SetAt ls k s ls :=
  ⟨h, fun _ => rfl⟩

theorem setAt_of {ls ls₁ : List LocalSlot} {k : LocalId} {s : LocalSlot}
    (h : Trusted.MirSemantics.setElem? ls k s = some ls₁) :
    SetAt ls k s ls₁ := by
  cases ho : Trusted.MirSemantics.getElem? ls k with
  | none =>
    have hN : ∀ {ls : List LocalSlot} {k : LocalId},
        Trusted.MirSemantics.getElem? ls k = none →
          Trusted.MirSemantics.setElem? ls k s = none := by
      intro ls
      induction ls with
      | nil => intro k _; cases k <;> rfl
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => injection hk
        | succ k =>
          unfold Trusted.MirSemantics.setElem?
          rw [ih (k := k) hk]
    rw [hN ho] at h
    injection h
  | some old =>
    exact match setElem?_spec s ho with
    | ⟨ys, h1, h2, h3, _⟩ => by
      rw [h] at h1
      injection h1 with h1
      subst h1
      exact ⟨h2, fun hj => h3 _ hj⟩

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' ls₁ ls₁' : List LocalSlot} {k : LocalId}
  {c : Cls} {s s' s₁ s₁' : LocalSlot} {t t' : MirTy}

theorem getElem_inj {α : Type} {xs : List α} {k : Nat} {x y : α}
    (h : Trusted.MirSemantics.getElem? xs k = some x)
    (h' : Trusted.MirSemantics.getElem? xs k = some y) : x = y := by
  rw [h] at h'
  injection h'

/-- Only a local that the original borrows is in memory. -/
theorem Slots.own_of (h : Slots Rest m m' cs tys tys' ls ls') {p : MemPlace}
    (hs : Trusted.MirSemantics.getElem? ls k = some (.indirect p)) :
    Trusted.MirSemantics.getElem? cs k = some .own := by
  exact match h.cls hs with
  | ⟨c, hc⟩ => match h.slot hc with
    | ⟨t, t', s, s', _, _, h3, h4, h5⟩ => by
      have hE := getElem_inj h3 hs
      subst hE
      cases c with
      | same =>
        have h6 : s' = .indirect p := h5.2
        subst h6
        exact absurd h4 (h.noMem k p)
      | own => exact hc
      | ref j => exact absurd rfl (h5.1 p)
      | val => exact absurd rfl (h5.2.1 p)
      | con u => exact absurd rfl (h5.2.1 p)

/-- The memory of a local is no constant. -/
theorem Slots.not_const (h : Slots Rest m m' cs tys tys' ls ls') {p : MemPlace}
    {a : AllocId} {al : Allocation}
    (hs : Trusted.MirSemantics.getElem? ls k = some (.indirect p))
    (ha : look m a = some al) (hM : al.mutability = .shared) :
    a ≠ p.allocId := by
  intro hE
  exact match h.slot (h.own_of hs) with
  | ⟨_, _, _, _, _, _, h3, _, h5⟩ => by
    have hE' := getElem_inj h3 hs
    subst hE'
    exact match h5.2 with
    | .inl ⟨_, h6, _⟩ => absurd rfl (h6 p)
    | .inr ⟨b, _, h6, _, _, _, al', _, h7, h8, _⟩ => by
      injection h6 with h6
      subst h6
      subst hE
      rw [ha] at h7
      injection h7 with h7
      subst h7
      have h9 := h8.2
      rw [hM] at h9
      injection h9

/-- One local and the memory change. `hLook` says that all other memory stays,
and `hOld` that the memory that the local had is still its own or is freed. -/
theorem Slots.update (h : Slots Rest m m' cs tys tys' ls ls')
    (hc : Trusted.MirSemantics.getElem? cs k = some c)
    (hl : SetAt ls k s₁ ls₁) (hl' : SetAt ls' k s₁' ls₁')
    (hN : m₁'.nextAllocId = m'.nextAllocId)
    (hLook : ∀ {a : AllocId} {al : Allocation}, look m a = some al →
      m'.nextAllocId ≤ a →
      (∀ p, Trusted.MirSemantics.getElem? ls k = some (.indirect p) →
        a ≠ p.allocId) → look m₁ a = some al)
    (hOld : ∀ {p : MemPlace},
      Trusted.MirSemantics.getElem? ls k = some (.indirect p) →
        s₁ = .indirect p ∨ Freed m₁ p.allocId)
    (hNew : ∀ {t t' : MirTy}, Trusted.MirSemantics.getElem? tys k = some t →
      Trusted.MirSemantics.getElem? tys' k = some t' →
        SlotRel Rest m₁ m₁' ls₁ c t t' s₁ s₁')
    (hInj : ∀ {p : MemPlace}, s₁ = .indirect p →
      Trusted.MirSemantics.getElem? ls k = some (.indirect p) ∨
        (∀ {j : LocalId} {q : MemPlace},
          Trusted.MirSemantics.getElem? ls j = some (.indirect q) →
            q.allocId ≠ p.allocId) ∧ ¬ Rest p.allocId)
    (hImm : ∀ p, s₁' ≠ .indirect p) :
    Slots Rest m₁ m₁' cs tys tys' ls₁ ls₁' where
  slot := fun {j d} hj => by
    exact match h.slot hj with
    | ⟨t, t', s, s', h1, h2, h3, h4, h5⟩ => by
      cases hjk : Nat.beq j k with
      | true =>
        have hE := nat_eq_of_beq hjk
        subst hE
        have hE := getElem_inj hc hj
        subst hE
        exact ⟨t, t', s₁, s₁', h1, h2, hl.here, hl'.here, hNew h1 h2⟩
      | false =>
        have hne : j ≠ k := fun hE => by
          rw [hE, nat_beq_refl] at hjk
          injection hjk
        refine ⟨t, t', s, s', h1, h2, (hl.other hne).trans h3,
          (hl'.other hne).trans h4, ?_⟩
        cases d with
        | same => exact h5
        | own =>
          refine ⟨h5.1, ?_⟩
          exact match h5.2 with
          | .inl h6 => .inl h6
          | .inr ⟨a, v, h6, h7, h8, h9, h10⟩ => by
            refine .inr ⟨a, v, h6, hN ▸ h7, h8, h9, ?_⟩
            subst h6
            exact match h10 with
            | ⟨al, lay, k1, k2⟩ =>
              ⟨al, lay, hLook k1 h7 (fun p hp hE => hne (h.inj h3 hp hE)),
                k2⟩
        | ref i =>
          refine ⟨h5.1, fun v hv => ?_⟩
          exact match h5.2 v hv with
          | ⟨a, h6, h7, h8⟩ => by
            refine ⟨a, h6, hN ▸ h7, ?_⟩
            exact match h8 with
            | .inl h8 => by
              cases hik : Nat.beq i k with
              | false =>
                have hne' : i ≠ k := fun hE => by
                  rw [hE, nat_beq_refl] at hik
                  injection hik
                exact .inl ((hl.other hne').trans h8)
              | true =>
                have hE := nat_eq_of_beq hik
                subst hE
                exact match hOld h8 with
                | .inl h9 => .inl (h9 ▸ hl.here)
                | .inr h9 => .inr h9
            | .inr ⟨al, k1, k2⟩ => by
              cases hs : Trusted.MirSemantics.getElem? ls k with
              | none =>
                exact .inr ⟨al, hLook k1 h7 (fun p hp => by
                  rw [hs] at hp; injection hp), k2⟩
              | some old =>
                refine .inr ⟨al, hLook k1 h7 (fun p hp hE => ?_), k2⟩
                -- The memory of a local is not freed.
                exact match h.slot (h.own_of hp) with
                | ⟨_, _, _, _, _, _, j3, _, j5⟩ => by
                  have hE' := getElem_inj j3 hp
                  subst hE'
                  exact match j5.2 with
                  | .inl ⟨_, j6, _⟩ => absurd rfl (j6 p)
                  | .inr ⟨b, w, j6, _, _, _, al', _, j7, j8, _⟩ => by
                    injection j6 with j6
                    subst j6
                    subst hE
                    rw [k1] at j7
                    injection j7 with j7
                    subst j7
                    have j8 := j8.1
                    rw [k2] at j8
                    injection j8
        | val =>
          refine ⟨h5.1, h5.2.1, fun w hw => ?_⟩
          exact match h5.2.2 w hw with
          | ⟨a, v, h6, h7, h8, h9, h10, al, lay, k1, k2⟩ =>
            ⟨a, v, h6, h7, h8, hN ▸ h9, h10, al, lay,
              hLook k1 h9 (fun p hp hE => h.apart hp (hE ▸ h8)), k2⟩
        | con u =>
          refine ⟨h5.1, h5.2.1, fun w hw => ?_⟩
          exact match h5.2.2 w hw with
          | ⟨v, h6, h7⟩ => ⟨v, h6, h7.keep hN fun hA hL hM =>
            hLook hA hL fun p hp => h.not_const hp hA hM⟩
  cls := fun {j s} hj => by
    cases hjk : Nat.beq j k with
    | true => exact ⟨c, nat_eq_of_beq hjk ▸ hc⟩
    | false =>
      have hne : j ≠ k := fun hE => by
        rw [hE, nat_beq_refl] at hjk
        injection hjk
      exact h.cls ((hl.other hne).symm.trans hj)
  noMem := fun j p hj => by
    cases hjk : Nat.beq j k with
    | true =>
      rw [nat_eq_of_beq hjk, hl'.here] at hj
      injection hj with hj
      exact hImm p hj
    | false =>
      have hne : j ≠ k := fun hE => by
        rw [hE, nat_beq_refl] at hjk
        injection hjk
      exact h.noMem j p ((hl'.other hne).symm.trans hj)
  inj := fun {i j p q} hi hj hE => by
    -- Compare each side with the changed local.
    have hK : ∀ {i : LocalId} {p : MemPlace},
        Trusted.MirSemantics.getElem? ls₁ i = some (.indirect p) →
        (i = k ∧ s₁ = .indirect p) ∨
          (i ≠ k ∧ Trusted.MirSemantics.getElem? ls i =
            some (.indirect p)) := by
      intro i p hi
      cases hik : Nat.beq i k with
      | true =>
        have hE := nat_eq_of_beq hik
        subst hE
        exact .inl ⟨rfl, getElem_inj hl.here hi⟩
      | false =>
        have hne : i ≠ k := fun hE => by
          rw [hE, nat_beq_refl] at hik
          injection hik
        exact .inr ⟨hne, (hl.other hne).symm.trans hi⟩
    exact match hK hi, hK hj with
    | .inl ⟨h1, _⟩, .inl ⟨h2, _⟩ => h1.trans h2.symm
    | .inr ⟨_, h1⟩, .inr ⟨_, h2⟩ => h.inj h1 h2 hE
    | .inl ⟨h1, h2⟩, .inr ⟨h3, h4⟩ => by
      exact match hInj h2 with
      | .inl h5 => h1.trans (h.inj h5 h4 hE)
      | .inr ⟨h5, _⟩ => absurd hE.symm (h5 h4)
    | .inr ⟨h3, h4⟩, .inl ⟨h1, h2⟩ => by
      exact match hInj h2 with
      | .inl h5 => (h.inj h4 h5 hE).trans h1.symm
      | .inr ⟨h5, _⟩ => absurd hE (h5 h4)
  apart := fun {j p} hj => by
    cases hjk : Nat.beq j k with
    | true =>
      rw [nat_eq_of_beq hjk, hl.here] at hj
      injection hj with hj
      exact match hInj hj with
      | .inl h5 => h.apart h5
      | .inr ⟨_, h5⟩ => h5
    | false =>
      have hne : j ≠ k := fun hE => by
        rw [hE, nat_beq_refl] at hjk
        injection hjk
      exact h.apart ((hl.other hne).symm.trans hj)

/-- Memory changes, but not that of these locals, of the callers, and of
constants. -/
theorem Slots.keep (h : Slots Rest m m' cs tys tys' ls ls')
    (hN : m₁'.nextAllocId = m'.nextAllocId)
    (hK : ∀ {a : AllocId} {al : Allocation}, look m a = some al →
      m'.nextAllocId ≤ a →
      ((∃ k p, Trusted.MirSemantics.getElem? ls k = some (.indirect p) ∧
        p.allocId = a) ∨ Rest a ∨ al.live = false ∨
          al.mutability = .shared) → look m₁ a = some al) :
    Slots Rest m₁ m₁' cs tys tys' ls ls' where
  slot := fun {j d} hj => by
    exact match h.slot hj with
    | ⟨t, t', s, s', h1, h2, h3, h4, h5⟩ => by
      refine ⟨t, t', s, s', h1, h2, h3, h4, ?_⟩
      cases d with
      | same => exact h5
      | own =>
        refine ⟨h5.1, ?_⟩
        exact match h5.2 with
        | .inl h6 => .inl h6
        | .inr ⟨a, o, h6, h7, h8, h9, al, lay, k1, k2⟩ => by
          subst h6
          exact .inr ⟨a, o, rfl, hN ▸ h7, h8, h9, al, lay,
            hK k1 h7 (.inl ⟨j, _, h3, rfl⟩), k2⟩
      | ref i =>
        refine ⟨h5.1, fun v hv => ?_⟩
        exact match h5.2 v hv with
        | ⟨a, h6, h7, .inl h8⟩ => ⟨a, h6, hN ▸ h7, .inl h8⟩
        | ⟨a, h6, h7, .inr ⟨al, k1, k2⟩⟩ =>
          ⟨a, h6, hN ▸ h7, .inr ⟨al, hK k1 h7 (.inr (.inr (.inl k2))), k2⟩⟩
      | val =>
        refine ⟨h5.1, h5.2.1, fun w hw => ?_⟩
        exact match h5.2.2 w hw with
        | ⟨a, v, h6, h7, h8, h9, h10, al, lay, k1, k2⟩ =>
          ⟨a, v, h6, h7, h8, hN ▸ h9, h10, al, lay,
            hK k1 h9 (.inr (.inl h8)), k2⟩
      | con u =>
        refine ⟨h5.1, h5.2.1, fun w hw => ?_⟩
        exact match h5.2.2 w hw with
        | ⟨v, h6, h7⟩ => ⟨v, h6, h7.keep hN fun hA hL hM =>
          hK hA hL (.inr (.inr (.inr hM)))⟩
  cls := h.cls
  noMem := h.noMem
  inj := h.inj
  apart := h.apart

end

end Anneal.EquivV2.Direct
