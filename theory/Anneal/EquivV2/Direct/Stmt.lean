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
public import Anneal.EquivV2.Silent
public import Anneal.EquivV2.Store
public import Anneal.EquivV2.Direct.Const

public section

/-!
# Statements without references to locals (`Anneal.EquivV2.Direct.Stmt`)

If `okStmt` holds, then a statement and `genStmt` of it keep two frames related,
unless one of them faults (`stmt_sim`). `genStmt` drops a statement that takes a
reference to a local. If a statement assigns a reference to a constant, then
`genStmt` of it assigns the constant.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The local that a local of this class refers to, if the other body does not
have it. -/
@[expose] def Cls.held : Cls → Option LocalId
  | .ref k => some k
  | .same | .own | .val | .con _ => none

/-- The local that `x` refers to, if the other body has no `x`. -/
@[expose] noncomputable def heldRef (cs : List Cls) (x : LocalId) :
    Option LocalId :=
  match nth cs x with
  | some c => c.held
  | none => none

/-- The local whose reference a right-hand side computes, if the other body does
not need it. -/
@[expose] noncomputable def refOf (cs : List Cls) : Rvalue → Option LocalId
  | .ref _ pl =>
    match pl.projection with
    | [] =>
      match nth cs pl.localId with
      | some .own => some pl.localId
      | some .same | some (.ref _) | some .val | some (.con _) | none => none
    | p :: ps =>
      match p with
      | .deref =>
        match ps with
        | [] => heldRef cs pl.localId
        | _ :: _ => none
      | _ => none
  | .use op | .useRetag op =>
    match op with
    | .copy pl | .move pl =>
      match pl.projection with
      | [] => heldRef cs pl.localId
      | _ :: _ => none
    | .constant _ => none
  | _ => none

/-- Whether a statement assigns such a reference to `x`. -/
@[expose] noncomputable def okRef (cs : List Cls) (x : LocalId)
    (rv : Rvalue) : Bool :=
  match heldRef cs x, refOf cs rv with
  | some k, some j => Nat.beq j k
  | some _, none | none, _ => false

/-- A statement of the other body. -/
@[expose] noncomputable def genStmt (cs : List Cls) :
    StatementKind → StatementKind
  | .assign dst rv =>
    match dst.projection with
    | [] =>
      match nth cs dst.localId with
      | some (.ref _) => .nop
      | some (.con u) => .assign dst (genCon u rv)
      | some .same | some .own | some .val | none => .assign dst (genRv cs rv)
    | _ :: _ => .assign dst (genRv cs rv)
  | .placeMention _ => .nop
  | s => s

/-- Whether the storage of a local may start and end. A local that the original
has in memory must be able to be without a value. -/
@[expose] noncomputable def okStorage (cs : List Cls) (tys : List MirTy)
    (k : LocalId) : Bool :=
  match nth cs k, nth tys k with
  | some .same, some _ => true
  | some .own, some t | some (.ref _), some t | some (.con _), some t =>
    startsEmpty t
  | some .val, _ | some .same, none | some .own, none | some (.ref _), none
  | some (.con _), none | none, _ => false

/-- Whether a statement and `genStmt` of it keep two frames related. -/
@[expose] noncomputable def okStmt (cs : List Cls) (tys tys' : List MirTy) :
    StatementKind → Bool
  | .nop | .placeMention _ => true
  | .storageLive k | .storageDead k => okStorage cs tys k
  | .assign dst rv =>
    match dst.projection with
    | [] =>
      match nth cs dst.localId with
      | some .same | some .own =>
        match nth tys dst.localId with
        | some d => okRv cs tys d rv
        | none => false
      | some (.ref _) => okRef cs dst.localId rv
      | some (.con u) => okCon cs tys u rv
      | some .val | none => false
    | .deref :: ps =>
      (isSame cs dst.localId && noIndex ps) &&
        match nth tys dst.localId, placeStaticTyV2 tys dst,
            placeStaticTyV2 tys' dst with
        | some t, some d, some d' =>
          match pointee t with
          | some pt => !isUnsizedTy pt && (MirTy.beq d d' && okRv cs tys d rv)
          | none => false
        | some _, some _, none | some _, none, _ | none, _, _ => false
    | _ => false
  | _ => false

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' ls₁ ls₁' : List LocalSlot} {k n r : LocalId}
  {d t : MirTy} {o : Option Val} {v : Val} {vt : List VTableDesc}
  {s s' : LocalSlot}


/-- A write to a local that is not in memory. -/
theorem write_slot (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (hI : ∀ p, s ≠ .indirect p)
    (h : writePlaceDestV2 ls m (.local k) d v = .ok (ls₁, m₁)) :
    m₁ = m ∧ checkValV2 v d = true ∧ SetAt ls k (.immediate (some v)) ls₁ := by
  unfold writePlaceDestV2 at h
  have h1 := ok_check h
  have h := h1.2
  dsimp only at h
  rw [hs] at h
  have hEnd : (match Trusted.MirSemantics.setElem? ls k
        (.immediate (some v)) with
      | some locals1 => Except.ok (locals1, m)
      | none => .error FaultKind.unsupported) = .ok (ls₁, m₁) →
      m₁ = m ∧ checkValV2 v d = true ∧
        SetAt ls k (.immediate (some v)) ls₁ := by
    intro h
    induction hS : Trusted.MirSemantics.setElem? ls k (.immediate (some v)) with
    | none => rw [hS] at h; injection h
    | some l =>
      rw [hS] at h
      injection h with h
      injection h with h2 h3
      subst h2
      exact ⟨h3.symm, bool_not_false_eq_true h1.1, setAt_of hS⟩
  induction s with
  | dead => injection h
  | indirect p => exact absurd rfl (hI p)
  | _ => exact hEnd h

/-- A write to a local in memory. -/
theorem write_mem {p : MemPlace}
    (hs : Trusted.MirSemantics.getElem? ls k = some (.indirect p))
    (h : writePlaceDestV2 ls m (.local k) d v = .ok (ls₁, m₁)) :
    ls₁ = ls ∧ checkValV2 v d = true ∧ storeIndirectV2 m d p v = .ok m₁ := by
  unfold writePlaceDestV2 at h
  have h1 := ok_check h
  have h := h1.2
  dsimp only at h
  rw [hs] at h
  dsimp only at h
  induction hS : storeIndirectV2 m d p v with
  | error e => rw [hS] at h; injection h
  | ok m2 =>
    rw [hS] at h
    injection h with h
    injection h with h2 h3
    exact ⟨h2.symm, bool_not_false_eq_true h1.1, h3 ▸ rfl⟩

/-- A reference to a local, which the other body does not have. -/
theorem Rel.held (hR : Rel Rest cs tys tys' ls ls' m m')
    (hc : heldRef cs k = some r) :
    Trusted.MirSemantics.getElem? cs k = some (.ref r) ∧ ∃ t s s',
      Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? ls k = some s ∧
      Trusted.MirSemantics.getElem? ls' k = some s' ∧ RefOk m m' ls r s := by
  unfold heldRef at hc
  rw [nth_eq] at hc
  induction h : Trusted.MirSemantics.getElem? cs k with
  | none => rw [h] at hc; injection hc
  | some c =>
    rw [h] at hc
    induction c with
    | ref j =>
      injection hc with hc
      subst hc
      exact match hR.slots.slot h with
      | ⟨t, _, s, s', h1, _, h3, h4, h5⟩ => ⟨rfl, t, s, s', h1, h3, h4, h5⟩
    | _ => injection hc

/-- A reference to a local, which only the original computes. -/
theorem ref_sim (hC : ClsOk cs tys) (hR : Rel Rest cs tys tys' ls ls' m m')
    {rv : Rvalue} (hO : refOf cs rv = some r)
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁)) :
    (∃ a, v = refTo a ∧ m'.nextAllocId ≤ a ∧
      (Trusted.MirSemantics.getElem? ls₁ r = some (.indirect ⟨a, 0⟩) ∨
        Freed m₁ a)) ∧
      Rel Rest cs tys tys' ls₁ ls' m₁ m' ∧ Stays ls m m' m₁ := by
  -- A local that holds the reference.
  have hUse : ∀ {op : Operand}, (match op with
      | .copy pl | .move pl =>
        match pl.projection with
        | [] => heldRef cs pl.localId
        | _ :: _ => none
      | .constant _ => none) = some r →
      (∃ t, evalOperandToSlotV2 tys ls m op = .ok (t, some v, ls₁, m₁)) →
      (∃ a, v = refTo a ∧ m'.nextAllocId ≤ a ∧
        (Trusted.MirSemantics.getElem? ls₁ r = some (.indirect ⟨a, 0⟩) ∨
          Freed m₁ a)) ∧
        Rel Rest cs tys tys' ls₁ ls' m₁ m' ∧ Stays ls m m' m₁ := by
    intro op hO h
    exact match op, hO, h with
    | .constant c, hO, _ => by injection hO
    | .copy ⟨x, _ :: _⟩, hO, _ => by injection hO
    | .move ⟨x, _ :: _⟩, hO, _ => by injection hO
    | .copy ⟨x, []⟩, hO, ⟨t, h⟩ => by
      exact match hR.held (k := x) hO with
      | ⟨hc, t₀, s, s', h1, h2, h3, h4⟩ => by
        have h : readPlaceV2 tys ls m false ⟨x, []⟩ = _ := h
        exact match read_open (fun p hp => h4.1 p (getElem_inj h2 hp)) h with
        | ⟨u, hu⟩ => by
          have hE := getElem_inj h2 hu
          subst hE
          rw [readPlace_imm m false h2, h1] at h
          have h := (ok_check h).2
          injection h with h
          injection h with _ h
          injection h with e1 h
          injection h with e2 e3
          subst e1
          subst e2
          subst e3
          exact ⟨h4.2 v rfl, hR, fun hA _ _ => hA⟩
    | .move ⟨x, []⟩, hO, ⟨t, h⟩ => by
      exact match hR.held (k := x) hO with
      | ⟨hc, t₀, s, s', h1, h2, h3, h4⟩ => by
        have h : readPlaceV2 tys ls m true ⟨x, []⟩ = _ := h
        have hN : ∀ p, Trusted.MirSemantics.getElem? ls x ≠
            some (.indirect p) := fun p hp => h4.1 p (getElem_inj h2 hp)
        exact match read_open hN h with
        | ⟨u, hu⟩ => by
          have hE := getElem_inj h2 hu
          subst hE
          exact match hC.ref hc with
          | ⟨mu, t₁, g1, _, g3⟩ => by
            have hE := getElem_inj h1 g1
            subst hE
            rw [readPlace_imm m true h2, h1] at h
            have h := (ok_check h).2
            have hL : liveUninitSlot (.ref mu t₁) = .immediate none := rfl
            rw [hL] at h
            induction hS : Trusted.MirSemantics.setElem? ls x
                (.immediate none) with
            | none => rw [hS] at h; injection h
            | some l =>
              rw [hS] at h
              injection h with h
              injection h with _ h
              injection h with e1 h
              injection h with e2 e3
              subst e1
              subst e2
              subst e3
              have hl := setAt_of hS
              have hU := hR.update hc hl (SetAt.same h3)
                (hR.mems.mono fun _ _ _ ha => match ha with
                  | .inl ha => .inl (ha.other hl hN)
                  | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
                (fun hp => absurd hp (hN _))
                (fun _ _ => ⟨fun _ hE => (by injection hE),
                  fun _ hE => by injection hE with hE; injection hE⟩)
                (fun hE => by injection hE)
                (fun p hE => hR.slots.noMem x p (hE ▸ h3))
              refine ⟨?_, hU⟩
              exact match h4.2 v rfl with
              | ⟨a, k1, k2, k3⟩ => ⟨a, k1, k2, match k3 with
                | .inl k3 => .inl ((hl.other fun hE => by
                  subst hE
                  have hE := getElem_inj hc g3
                  injection hE).trans k3)
                | .inr k3 => .inr k3⟩
  induction rv with
  | use op => exact hUse hO (use_inv (.inl h))
  | useRetag op => exact hUse hO (use_inv (.inr h))
  | ref mu pl =>
    exact match pl, hO, h with
    | ⟨x, .deref :: _ :: _⟩, hO, _ => by injection hO
    | ⟨x, .field _ _ :: _⟩, hO, _ => by injection hO
    | ⟨x, .index _ :: _⟩, hO, _ => by injection hO
    | ⟨x, .constantIndex _ _ _ :: _⟩, hO, _ => by injection hO
    | ⟨x, .subslice _ _ _ :: _⟩, hO, _ => by injection hO
    | ⟨x, .downcast _ :: _⟩, hO, _ => by injection hO
    | ⟨x, .unsupported :: _⟩, hO, _ => by injection hO
    | ⟨x, [.deref]⟩, hO, h => by
      exact match hR.held (k := x) hO with
      | ⟨hc, t₀, s, s', h1, h2, _, h4⟩ => by
        exact match hC.ref hc with
        | ⟨sm, t₁, g1, _, _⟩ => by
          have hE := getElem_inj h1 g1
          subst hE
          exact match ref_value h1 h2 h4.1 rfl h with
          | ⟨e1, e2, w, e3, e4⟩ => by
            injection e4 with e4
            subst e4
            subst e1
            subst e2
            exact ⟨h4.2 w e3, hR, fun hA _ _ => hA⟩
    | ⟨x, []⟩, hO, h => by
      have hc : Trusted.MirSemantics.getElem? cs x = some .own ∧ x = r := by
        have hO : (match nth cs x with
          | some .own => some x
          | some .same | some (.ref _) | some .val | some (.con _)
          | none => none) = some r := hO
        rw [nth_eq] at hO
        induction hc : Trusted.MirSemantics.getElem? cs x with
        | none => rw [hc] at hO; injection hO
        | some c =>
          rw [hc] at hO
          induction c with
          | own => injection hO with hO; exact ⟨rfl, hO⟩
          | _ => injection hO
      have hx := hc.2
      subst hx
      have hc := hc.1
      exact match hR.slots.slot hc with
      | ⟨t₀, t₀', s, s', h1, h2, h3, h4, h5, h6⟩ => by
        subst h5
        have hCell := hC.own hc h1
        have h : evalRefRvalueV2 tys ls m d mu ⟨x, []⟩ vt = .ok (v, ls₁, m₁) :=
          h
        unfold evalRefRvalueV2 at h
        dsimp only at h
        induction hP : promoteLocalToMemory tys ls m x with
        | error e => rw [hP] at h; injection h
        | ok q =>
          rw [hP] at h
          exact match q, hP, h with
          | (t₁, mp, l, mm), hP, h => by
            have h := (ok_check h).2
            have hEnd : v = .ptr ⟨some mp.allocId, UInt64.ofNat mp.offset,
                .isize⟩ ∧ ls₁ = l ∧ m₁ = mm := by
              induction hV : refValidInMem mm mu t₁ (.ptr ⟨some mp.allocId,
                  UInt64.ofNat mp.offset, .isize⟩) with
              | error e => rw [hV] at h; injection h
              | ok u =>
                rw [hV] at h
                injection h with h
                injection h with e1 h
                injection h with e2 e3
                exact ⟨e1.symm, e2.symm, e3.symm⟩
            rw [hEnd.1, hEnd.2.1, hEnd.2.2]
            exact match h6 with
            | .inr ⟨a, o, k1, k2, _⟩ => by
              rw [promote_mem h1 h3 k1] at hP
              induction hU : isUnsizedTy t₀' with
              | true => rw [hU] at hP; injection hP
              | false =>
                rw [hU] at hP
                injection hP with hP
                injection hP with _ hP
                injection hP with e1 hP
                injection hP with e2 e3
                subst e1
                subst e2
                subst e3
                exact ⟨⟨a, rfl, k2, .inl (k1 ▸ h3)⟩, hR, fun hA _ _ => hA⟩
            | .inl ⟨k1, k2, k3⟩ => by
              subst k1
              have hI : ∃ o, s' = .immediate o := by
                unfold promoteLocalToMemory at hP
                rw [h1, h3] at hP
                induction s' with
                | immediate o => exact ⟨o, rfl⟩
                | indirect p => exact absurd rfl (k2 p)
                | _ => injection hP
              exact match hI with
              | ⟨o, hI⟩ => by
                subst hI
                have hNo : ∀ p, Trusted.MirSemantics.getElem? ls x ≠
                    some (.indirect p) := fun p hp =>
                  k2 p (getElem_inj h3 hp)
                exact match promote_inv hR.mems hCell.1 hCell.2 h1 h3
                    (fun v hv => k3 v (hv ▸ rfl)) hP with
                | ⟨g1, g2, g3, g4, g5, g6, g7⟩ => by
                  subst g2
                  have hl := setAt_of g3
                  have hU := hR.update hc hl (SetAt.same h4)
                    (g4.mono fun _ _ _ ha => match ha with
                      | .inl ha => .inl ⟨x, _, hl.here, ha.symm⟩
                      | .inr (.inl ha) => .inl (ha.other hl hNo)
                      | .inr (.inr ha) => .inr ha) rfl
                    (fun hA _ _ => (g6 fun hE =>
                      absurd (hE ▸ hR.mems.lt_next hA) (Nat.lt_irrefl _)).trans
                        hA)
                    (fun hp => absurd hp (hNo _))
                    (fun u1 u2 => by
                      have hE := getElem_inj h1 u1
                      subst hE
                      have hE := getElem_inj h2 u2
                      subst hE
                      exact ⟨rfl, .inr ⟨_, o, rfl, hR.mems.next, rfl,
                        fun v hv => k3 v (hv ▸ rfl), g7⟩⟩)
                    (fun hE => by
                      injection hE with hE
                      subst hE
                      refine .inr ⟨fun {j q} hq hE => ?_, fun hE => ?_⟩
                      · exact match hR.slots.slot (hR.slots.own_of hq) with
                        | ⟨_, _, _, _, _, _, j3, _, j5⟩ => by
                          have hE' := getElem_inj j3 hq
                          subst hE'
                          exact match j5.2 with
                          | .inl ⟨_, j6, _⟩ => absurd rfl (j6 q)
                          | .inr ⟨b, w, j6, _, _, _, al, _, j7, _⟩ => by
                            injection j6 with j6
                            subst j6
                            have hLt := hR.mems.lt_next j7
                            rw [show b = m.nextAllocId from hE] at hLt
                            exact absurd hLt (Nat.lt_irrefl _)
                      · have hK := (hR.known hE).2
                        induction hA : look m m.nextAllocId with
                        | none => exact hK hA
                        | some al =>
                          exact absurd (hR.mems.lt_next hA) (Nat.lt_irrefl _))
                    k2
                  exact ⟨⟨_, rfl, hR.mems.next, .inl hl.here⟩, hU⟩
  | _ => injection hO

/-- Local `k` gets the slot `s₁`, which has no value, and its memory is
freed. -/
theorem Rel.clear (hR : Rel Rest cs tys tys' ls ls' m m') {c : Cls}
    (hc : Trusted.MirSemantics.getElem? cs k = some c) (hV : c ≠ .val)
    {old old' s₁ s₁' : LocalSlot}
    (ho : Trusted.MirSemantics.getElem? ls k = some old)
    (ho' : Trusted.MirSemantics.getElem? ls' k = some old')
    (hl : SetAt ls k s₁ ls₁) (hl' : SetAt ls' k s₁' ls₁')
    (h : deallocateLocal m old = .ok m₁)
    (h' : deallocateLocal m' old' = .ok m₁')
    (hI : ∀ p, s₁ ≠ .indirect p) (hI' : ∀ p, s₁' ≠ .indirect p)
    (hE : c = .same ∨ c = .own → s₁' = s₁)
    (hN : c ≠ .same → ∀ v, s₁ ≠ .immediate (some v)) :
    Rel Rest cs tys tys' ls₁ ls₁' m₁ m₁' ∧ m₁' = m' ∧ Stays ls m m' m₁ := by
  have hM' : m₁' = m' := by
    rw [dealloc_local fun p hp => hR.slots.noMem k p (hp ▸ ho')] at h'
    injection h' with h'
    exact h'.symm
  subst hM'
  have hOpen : (∀ p, old ≠ .indirect p) →
      (∀ {t t' : MirTy}, Trusted.MirSemantics.getElem? tys k = some t →
        Trusted.MirSemantics.getElem? tys' k = some t' →
          SlotRel Rest m m₁' ls₁ c t t' s₁ s₁') →
      Rel Rest cs tys tys' ls₁ ls₁' m₁ m₁' ∧ m₁' = m₁' ∧
        Stays ls m m₁' m₁ := by
    intro hO hNew
    rw [dealloc_local hO] at h
    injection h with h
    subst h
    have hNo : ∀ p, Trusted.MirSemantics.getElem? ls k ≠
        some (.indirect p) := fun p hp => hO p (getElem_inj ho hp)
    have hU := hR.update hc hl hl'
      (hR.mems.mono fun _ _ _ ha => match ha with
        | .inl ha => .inl (ha.other hl hNo)
        | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
      (fun hp => absurd hp (hNo _)) hNew (fun hE => absurd hE (hI _)) hI'
    exact ⟨hU.1, rfl, hU.2⟩
  exact match hR.slots.slot hc with
  | ⟨t, t', s, s', h1, h2, h3, h4, h5⟩ => by
    have hS := getElem_inj h3 ho
    subst hS
    have hS := getElem_inj h4 ho'
    subst hS
    have hTy : ∀ {u u' : MirTy}, Trusted.MirSemantics.getElem? tys k = some u →
        Trusted.MirSemantics.getElem? tys' k = some u' → t = u ∧ t' = u' :=
      fun g1 g2 => ⟨getElem_inj h1 g1, getElem_inj h2 g2⟩
    induction c with
    | val => exact absurd rfl hV
    | same =>
      refine hOpen (fun p hp => ?_) (fun g1 g2 => ?_)
      · have h6 := h5.2
        rw [hp] at h6
        subst h6
        exact hR.slots.noMem k p h4
      · have hT := hTy g1 g2
        exact ⟨hT.2 ▸ hT.1 ▸ h5.1, hE (.inl rfl)⟩
    | ref j =>
      exact hOpen h5.1 (fun _ _ => ⟨hI, fun v hv => absurd hv
        (hN (fun hE => by injection hE) v)⟩)
    | con u =>
      exact hOpen h5.2.1 (fun g1 g2 => ⟨(hTy g1 g2).2 ▸ h5.1, hI,
        fun v hv => absurd hv (hN (fun hE => by injection hE) v)⟩)
    | own =>
      have hSlot : ∀ {mm : MemoryState} {u : MirTy},
          OwnOk mm m₁' u s₁ s₁' := fun {_ _} =>
        .inl ⟨hE (.inr rfl), hI, fun v hv => absurd hv
          (hN (fun hE => by injection hE) v)⟩
      exact match h5.2 with
      | .inl ⟨_, h7, _⟩ => hOpen h7 (fun g1 g2 => by
          have hT := hTy g1 g2
          exact ⟨hT.2 ▸ hT.1 ▸ h5.1, hSlot⟩)
      | .inr ⟨a, o, h6, h7, _⟩ => by
        subst h6
        have h : deallocateStack m ⟨a, 0⟩ = .ok m₁ := h
        exact match hR.mems.free_one h7 h
            (Own' := fun i => InMem ls₁ i ∨ Rest i) (fun j hj ha => by
              exact match ha with
              | .inr ha => .inr ha
              | .inl ⟨i, p, g1, g2⟩ => .inl ⟨i, p, (hl.other fun hE => by
                  subst hE
                  have hE := getElem_inj ho g1
                  injection hE with hE
                  subst hE
                  exact hj g2.symm).trans g1, g2⟩) with
        | ⟨k1, _, k3, al, k4, k5⟩ => by
          have hU := hR.update hc hl hl' k1 rfl
            (fun hA _ hj => (k3 (hj _ ho)).trans hA)
            (fun hp => by
              have hE := getElem_inj ho hp
              injection hE with hE
              subst hE
              exact .inr ⟨al, k4, k5⟩)
            (fun g1 g2 => by
              have hT := hTy g1 g2
              exact ⟨hT.2 ▸ hT.1 ▸ h5.1, hSlot⟩)
            (fun hE => absurd hE (hI _)) hI'
          exact ⟨hU.1, rfl, hU.2⟩

/-- The destination of a store through a reference depends only on the
reference. -/
theorem dest_same {mu : Mutability} {pt : MirTy} {ps : List ProjectionElem}
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (ht' : Trusted.MirSemantics.getElem? tys' k = some (.ref mu pt))
    (hs' : Trusted.MirSemantics.getElem? ls' k = some s)
    (hI : ∀ p, s ≠ .indirect p) (hU : isUnsizedTy pt = false)
    (hN : noIndex ps = true) :
    resolvePlaceDestV2 tys' ls' m' ⟨k, .deref :: ps⟩ d =
      resolvePlaceDestV2 tys ls m ⟨k, .deref :: ps⟩ d := by
  have hN : noIndex (.deref :: ps) = true := hN
  unfold resolvePlaceDestV2
  dsimp only
  rw [resolve_noIndex tys ls m hN, resolve_noIndex tys' ls' m' hN]
  cases ps with
  | nil =>
    dsimp only
    rw [ht, hs, ht', hs']
    induction s with
    | indirect p => exact absurd rfl (hI p)
    | _ => rfl
  | cons p ps =>
    dsimp only
    rw [ht, hs, ht', hs']
    induction s with
    | indirect p => exact absurd rfl (hI p)
    | immediate o => dsimp only; rw [hU]; rfl
    | _ => rfl

/-- The result of a store. -/
theorem wrote_inv {r : Except FaultKind MemoryState}
    (h : (match r with
      | .ok m2 => Except.ok (ls, m2)
      | .error e => .error e) = .ok (ls₁, m₁)) : ls₁ = ls ∧ r = .ok m₁ := by
  induction r with
  | error e => injection h
  | ok m2 =>
    injection h with h
    injection h with h1 h2
    exact ⟨h1.symm, h2 ▸ rfl⟩

/-- A store of no bytes. -/
theorem idle_inv {b : Bool} {r : Except FaultKind (List AllocByte)}
    (h : (if b = true then Except.error FaultKind.undefined
      else match r with
        | .error k => .error k
        | .ok [] => .ok (ls, m)
        | .ok (_ :: _) => .error .unsupported) = .ok (ls₁, m₁)) :
    ls₁ = ls ∧ m₁ = m := by
  have h := (ok_check h).2
  induction r with
  | error k => injection h
  | ok bs =>
    cases bs with
    | nil =>
      injection h with h
      injection h with h1 h2
      exact ⟨h1.symm, h2.symm⟩
    | cons b bs => injection h

/-- What two stores of the same value to the same place do. -/
@[expose] def Both (Own : AllocId → Prop) (m m' m₁ m₁' : MemoryState) : Prop :=
  Mems Own m₁ m₁' ∧ m₁'.nextAllocId = m'.nextAllocId ∧
    ∀ {j : AllocId}, m'.nextAllocId ≤ j → look m₁ j = look m j

variable {Own : AllocId → Prop}

theorem storeAt_both (hM : Mems Own m m') {pl : MemPlace} {al : Nat}
    (h : storeIndirectAtV2 m t pl al v = .ok m₁)
    (h' : storeIndirectAtV2 m' t pl al v = .ok m₁') : Both Own m m' m₁ m₁' := by
  unfold storeIndirectAtV2 at h h'
  induction hL : layoutOfTyV2 t with
  | none => rw [hL] at h; injection h
  | some lay =>
    rw [hL] at h h'
    dsimp only at h h'
    induction hE : encodeValV2 profileV2TargetEndian t v with
    | error e => rw [hE] at h; injection h
    | ok bs =>
      rw [hE] at h h'
      exact hM.write_both h h'

theorem store_both (hM : Mems Own m m') {pl : MemPlace}
    (h : storeIndirectV2 m t pl v = .ok m₁)
    (h' : storeIndirectV2 m' t pl v = .ok m₁') : Both Own m m' m₁ m₁' := by
  unfold storeIndirectV2 at h h'
  induction hL : layoutOfTyV2 t with
  | none => rw [hL] at h; injection h
  | some lay =>
    rw [hL] at h h'
    dsimp only at h h'
    induction hE : encodeValV2 profileV2TargetEndian t v with
    | error e => rw [hE] at h; injection h
    | ok bs =>
      rw [hE] at h h'
      exact hM.write_both h h'

/-- Both sides write the same value to the same place in memory. -/
theorem write_both {dest : PlaceDestV2} (hM : Mems Own m m')
    (hD : inMemory dest = true)
    (h : writePlaceDestV2 ls m dest d v = .ok (ls₁, m₁))
    (h' : writePlaceDestV2 ls' m' dest d v = .ok (ls₁', m₁')) :
    ls₁ = ls ∧ ls₁' = ls' ∧ Both Own m m' m₁ m₁' := by
  unfold writePlaceDestV2 at h h'
  have h := (ok_check h).2
  have h' := (ok_check h').2
  have hSame : ls₁ = ls ∧ m₁ = m → ls₁' = ls' ∧ m₁' = m' →
      ls₁ = ls ∧ ls₁' = ls' ∧ Both Own m m' m₁ m₁' := by
    intro g g'
    rw [g.2, g'.2]
    exact ⟨g.1, g'.1, hM, rfl, fun _ => rfl⟩
  -- A store after a check of the allocation.
  have hSome : ∀ {a : AllocId} {c c' : Allocation → Bool}
      {e e' : FaultKind} {f f' : Allocation → FaultKind}
      {r r' : Except FaultKind MemoryState},
      (∀ {m₂ m₂'}, r = .ok m₂ → r' = .ok m₂' → Both Own m m' m₂ m₂') →
      (match findAllocation a m.allocations with
        | none => Except.error e
        | some al =>
          if c al = true then .error (f al)
          else match r with
            | .ok m2 => .ok (ls, m2)
            | .error e => .error e) = .ok (ls₁, m₁) →
      (match findAllocation a m'.allocations with
        | none => Except.error e'
        | some al =>
          if c' al = true then .error (f' al)
          else match r' with
            | .ok m2 => .ok (ls', m2)
            | .error e => .error e) = .ok (ls₁', m₁') →
      ls₁ = ls ∧ ls₁' = ls' ∧ Both Own m m' m₁ m₁' := by
    intro a c c' e e' f f' r r' hB g g'
    induction hA : findAllocation a m.allocations with
    | none => rw [hA] at g; injection g
    | some al =>
      induction hA' : findAllocation a m'.allocations with
      | none => rw [hA'] at g'; injection g'
      | some al' =>
        rw [hA] at g
        rw [hA'] at g'
        have g := wrote_inv (ok_check g).2
        have g' := wrote_inv (ok_check g').2
        exact ⟨g.1, g'.1, hB g.2 g'.2⟩
  induction dest with
  | «local» k => injection hD
  | localProj k b ps => injection hD
  | indirectProj t pl o =>
    have g := wrote_inv h
    have g' := wrote_inv h'
    exact ⟨g.1, g'.1, store_both hM g.2 g'.2⟩
  | indirectProjAt t pl o al =>
    have g := wrote_inv h
    have g' := wrote_inv h'
    exact ⟨g.1, g'.1, storeAt_both hM g.2 g'.2⟩
  | deref pt lay p =>
    dsimp only at h h'
    induction hp : p.allocId with
    | none => rw [hp] at h h'; exact hSame (idle_inv h) (idle_inv h')
    | some a =>
      rw [hp] at h h'
      exact hSome (fun g g' => store_both hM g g') h h'
  | derefProjected pt lay t o p =>
    dsimp only at h h'
    induction hp : p.allocId with
    | none => rw [hp] at h h'; exact hSame (idle_inv h) (idle_inv h')
    | some a =>
      rw [hp] at h h'
      exact hSome (fun g g' => store_both hM g g') h h'
  | derefProjectedAt pt lay t o al p =>
    dsimp only at h h'
    induction hp : p.allocId with
    | none => rw [hp] at h h'; exact hSame (idle_inv h) (idle_inv h')
    | some a =>
      rw [hp] at h h'
      exact hSome (fun g g' => storeAt_both hM g g') h h'
  | derefSlice t a o => exact hSome (fun g g' => store_both hM g g') h h'
  | derefSliceAt t a o al =>
    exact hSome (fun g g' => storeAt_both hM g g') h h'

/-- What the start of the storage of a local does. -/
theorem live_inv {body : Body} {frame : FrameState} {cm : CallerMemory}
    {s : State}
    (h : evalStatementV2 body frame m cm (.storageLive k) = .step s) :
    ∃ t old ls₁ m₁, Trusted.MirSemantics.getElem? body.locals k = some t ∧
      Trusted.MirSemantics.getElem? frame.locals k = some old ∧
      SetAt frame.locals k (liveUninitSlot t) ls₁ ∧
      deallocateLocal m old = .ok m₁ ∧ s = stepped frame cm ls₁ m₁ := by
  unfold evalStatementV2 at h
  dsimp only at h
  induction ht : Trusted.MirSemantics.getElem? body.locals k with
  | none => rw [ht] at h; injection h
  | some t =>
    induction ho : Trusted.MirSemantics.getElem? frame.locals k with
    | none => rw [ht, ho] at h; injection h
    | some old =>
      rw [ht, ho] at h
      dsimp only at h
      induction hS : Trusted.MirSemantics.setElem? frame.locals k
          (liveUninitSlot t) with
      | none => rw [hS] at h; injection h
      | some l =>
        rw [hS] at h
        dsimp only at h
        induction hD : deallocateLocal m old with
        | error e => rw [hD] at h; injection h
        | ok mm =>
          rw [hD] at h
          injection h with h
          exact ⟨t, old, l, mm, rfl, rfl, setAt_of hS, hD, h.symm⟩

/-- What the end of the storage of a local does. -/
theorem dead_inv {body : Body} {frame : FrameState} {cm : CallerMemory}
    {s : State}
    (h : evalStatementV2 body frame m cm (.storageDead k) = .step s) :
    ∃ old ls₁ m₁, Trusted.MirSemantics.getElem? frame.locals k = some old ∧
      SetAt frame.locals k .dead ls₁ ∧
      deallocateLocal m old = .ok m₁ ∧ s = stepped frame cm ls₁ m₁ := by
  unfold evalStatementV2 at h
  dsimp only at h
  induction h0 : Nat.beq k 0 with
  | true => rw [h0] at h; injection h
  | false =>
    rw [h0] at h
    have h : (match Trusted.MirSemantics.getElem? frame.locals k with
      | none => StepResult.fault FaultKind.unsupported
      | some old =>
        match Trusted.MirSemantics.setElem? frame.locals k .dead with
        | none => .fault .unsupported
        | some l =>
          match deallocateLocal m old with
          | .error k => .fault k
          | .ok mm => .step (stepped frame cm l mm)) = .step s := h
    induction ho : Trusted.MirSemantics.getElem? frame.locals k with
    | none => rw [ho] at h; injection h
    | some old =>
      rw [ho] at h
      dsimp only at h
      induction hS : Trusted.MirSemantics.setElem? frame.locals k .dead with
      | none => rw [hS] at h; injection h
      | some l =>
        rw [hS] at h
        dsimp only at h
        induction hD : deallocateLocal m old with
        | error e => rw [hD] at h; injection h
        | ok mm =>
          rw [hD] at h
          injection h with h
          exact ⟨old, l, mm, rfl, setAt_of hS, hD, h.symm⟩

theorem live_open (t : MirTy) (p : MemPlace) :
    liveUninitSlot t ≠ .indirect p := by
  intro h
  cases t with
  | enum e =>
    have h : (if isZstEnumTy e then
      LocalSlot.immediate (some (.enumVal e 0)) else .immediate none) =
        .indirect p := h
    induction hE : isZstEnumTy e <;> rw [hE] at h <;> injection h
  | _ => injection h

/-- The private memory that stays is the same for both lists of slots. -/
theorem Stays.other (hR : Rel Rest cs tys tys' ls ls' m m')
    (hR₁ : Rel Rest cs tys tys' ls₁ ls₁' m m') (h : Stays ls₁ m m' m₁) :
    Stays ls m m' m₁ := by
  intro a al hA hLo hI
  refine h hA hLo fun hI₁ => ?_
  exact match hI₁ with
  | ⟨j, p, h1, h2⟩ => by
    exact match hR₁.slots.slot (hR₁.slots.own_of h1) with
    | ⟨_, _, _, _, _, _, h3, _, h5⟩ => by
      have hE := getElem_inj h3 h1
      subst hE
      exact match h5.2 with
      | .inl ⟨_, h6, _⟩ => absurd rfl (h6 p)
      | .inr ⟨b, o, h6, _, _, _, al', _, h7, h8, _⟩ => by
        injection h6 with h6
        subst h6
        have h2 : b = a := h2
        subst h2
        exact match hR.mems.owned hLo h7 h8.1 h8.2 with
        | .inl hA => hI hA
        | .inr hA => hR₁.slots.apart h1 hA

/-- A local that both sides have has the same type. -/
theorem Rel.ty (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId}
    {d' : MirTy} (hc : Trusted.MirSemantics.getElem? cs x = some .same ∨
      Trusted.MirSemantics.getElem? cs x = some .own)
    (ht : Trusted.MirSemantics.getElem? tys x = some d)
    (ht' : Trusted.MirSemantics.getElem? tys' x = some d') : d' = d := by
  induction hc with
  | inl hc =>
    exact match hR.slots.slot hc with
    | ⟨_, _, _, _, h1, h2, _, _, h5⟩ => by
      have e := getElem_inj h1 ht
      have e' := getElem_inj h2 ht'
      subst e
      subst e'
      exact h5.1
  | inr hc =>
    exact match hR.slots.slot hc with
    | ⟨_, _, _, _, h1, h2, _, _, h5⟩ => by
      have e := getElem_inj h1 ht
      have e' := getElem_inj h2 ht'
      subst e
      subst e'
      exact h5.1

/-- Both sides write the same value to a local. -/
theorem write_sim (hC : ClsOk cs tys)
    (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId}
    (hc : Trusted.MirSemantics.getElem? cs x = some .same ∨
      Trusted.MirSemantics.getElem? cs x = some .own)
    (ht : Trusted.MirSemantics.getElem? tys x = some d)
    (hW : writePlaceDestV2 ls m (.local x) d v = .ok (ls₁, m₁))
    (hW' : writePlaceDestV2 ls' m' (.local x) d v = .ok (ls₁', m₁')) :
    Rel Rest cs tys tys' ls₁ ls₁' m₁ m₁' ∧ Stays ls m m' m₁ ∧ m₁' = m' := by
  induction hc with
  | inl hc =>
    exact match hR.same hc with
    | ⟨_, s, _, _, h3, h4, h5⟩ => by
      exact match write_slot h3 h5 hW, write_slot h4 h5 hW' with
      | ⟨e1, _, e3⟩, ⟨e1', _, e3'⟩ => by
        subst e1
        subst e1'
        exact ⟨hR.set_same hc (fun _ hE => by injection hE) e3 e3',
          fun hA _ _ => hA, rfl⟩
  | inr hc =>
    exact match hR.slots.slot hc with
    | ⟨t, t', s, s', h1, h2, h3, h4, h5, h6⟩ => by
      have hI' : ∀ p, s' ≠ .indirect p := fun p hp =>
        hR.slots.noMem x p (hp ▸ h4)
      have e := getElem_inj h1 ht
      subst e
      subst h5
      exact match h6, write_slot h4 hI' hW' with
      | .inl ⟨k1, k2, _⟩, ⟨e1', e2', e3'⟩ => by
        exact match write_slot h3 k2 hW with
        | ⟨e1, e2, e3⟩ => by
          subst e1
          subst e1'
          have hNo : ∀ p, Trusted.MirSemantics.getElem? ls x ≠
              some (.indirect p) := fun p hp => k2 p (getElem_inj h3 hp)
          have hU := hR.update hc e3 e3'
            (hR.mems.mono fun _ _ _ ha => match ha with
              | .inl ha => .inl (ha.other e3 hNo)
              | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
            (fun hp => absurd hp (hNo _))
            (fun g g' => by
              have e := getElem_inj h1 g
              have e' := getElem_inj h2 g'
              subst e
              refine ⟨e'.symm, .inl ⟨rfl, fun _ hE => (by injection hE),
                fun w hw => ?_⟩⟩
              injection hw with hw
              injection hw with hw
              subst hw
              exact e2)
            (fun hE => by injection hE) (fun _ hE => by injection hE)
          exact ⟨hU.1, fun hA _ _ => hA, rfl⟩
      | .inr ⟨a, o, k1, k2, _, _, k5⟩, ⟨e1', e2', e3'⟩ => by
        subst k1
        exact match write_mem h3 hW with
        | ⟨e1, e2, e3⟩ => by
          subst e1
          subst e1'
          have hCell := hC.own hc h1
          exact match k5.store hR.mems k2 hCell.1 e2 e3 with
          | ⟨g1, g2, g3, g4⟩ => by
            have hU := hR.update hc (SetAt.same h3) e3' g1 rfl
              (fun hA _ hj => (g3 (hj _ h3)).trans hA)
              (fun hp => .inl (getElem_inj h3 hp))
              (fun u u' => by
                have e := getElem_inj h1 u
                have e' := getElem_inj h2 u'
                subst e
                refine ⟨e'.symm, .inr ⟨a, _, rfl, k2, rfl, fun w hw => ?_, g4⟩⟩
                injection hw with hw
                subst hw
                exact e2)
              (fun hE => .inl (hE ▸ h3)) (fun _ hE => by injection hE)
            exact ⟨hU.1, hU.2, rfl⟩

/-- An assignment to a local that both sides have. -/
theorem assign_local (hC : ClsOk cs tys)
    (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId} {d' : MirTy}
    {v' : Val} {ls₂ ls₂' : List LocalSlot} {m₂ m₂' : MemoryState}
    (hc : Trusted.MirSemantics.getElem? cs x = some .same ∨
      Trusted.MirSemantics.getElem? cs x = some .own)
    (ht : Trusted.MirSemantics.getElem? tys x = some d)
    (ht' : Trusted.MirSemantics.getElem? tys' x = some d')
    {rv : Rvalue} (hO : okRv cs tys d rv = true)
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁))
    (h' : evalRvalueV2 tys' ls' m' d' (genRv cs rv) vt = .ok (v', ls₁', m₁'))
    (hW : writePlaceDestV2 ls₁ m₁ (.local x) d v = .ok (ls₂, m₂))
    (hW' : writePlaceDestV2 ls₁' m₁' (.local x) d' v' = .ok (ls₂', m₂')) :
    Rel Rest cs tys tys' ls₂ ls₂' m₂ m₂' ∧ Stays ls m m' m₂ ∧
      m₂'.nextAllocId = m'.nextAllocId := by
  have hd := hR.ty hc ht ht'
  subst hd
  exact match rvalue_sim hC hR hO h h' with
  | ⟨e1, e2, e3, hR₁⟩ => by
    subst e1
    subst e2
    subst e3
    have hS := write_sim hC hR₁ hc ht hW hW'
    exact ⟨hS.1, Stays.other hR hR₁ hS.2.1, by rw [hS.2.2]⟩

/-- An assignment of a reference that the other body does not have. -/
theorem assign_ref (hC : ClsOk cs tys)
    (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId} {rv : Rvalue}
    (hO : okRef cs x rv = true)
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁))
    {ls₂ : List LocalSlot} {m₂ : MemoryState}
    (hW : writePlaceDestV2 ls₁ m₁ (.local x) d v = .ok (ls₂, m₂)) :
    Rel Rest cs tys tys' ls₂ ls' m₂ m' ∧ Stays ls m m' m₂ := by
  unfold okRef at hO
  induction hk : heldRef cs x with
  | none => rw [hk] at hO; injection hO
  | some r =>
    rw [hk] at hO
    induction hj : refOf cs rv with
    | none => rw [hj] at hO; injection hO
    | some j =>
      rw [hj] at hO
      have hE := nat_eq_of_beq hO
      subst hE
      exact match ref_sim hC hR hj h with
      | ⟨⟨a, k1, k2, k3⟩, hR₁, hS⟩ => by
        exact match hR₁.held hk with
        | ⟨hc, _, s, s', h1, h2, h3, h4⟩ => by
          exact match write_slot h2 h4.1 hW with
          | ⟨e1, _, e3⟩ => by
            subst e1
            have hNo : ∀ p, Trusted.MirSemantics.getElem? ls₁ x ≠
                some (.indirect p) := fun p hp => h4.1 p (getElem_inj h2 hp)
            refine ⟨(hR₁.update hc e3 (SetAt.same h3)
              (hR₁.mems.mono fun _ _ _ ha => match ha with
                | .inl ha => .inl (ha.other e3 hNo)
                | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
              (fun hp => absurd hp (hNo _))
              (fun _ _ => ⟨fun _ hE => (by injection hE), fun w hw => ?_⟩)
              (fun hE => by injection hE)
              (fun p hE => hR₁.slots.noMem x p (hE ▸ h3))).1, hS⟩
            injection hw with hw
            injection hw with hw
            subst hw
            refine ⟨a, k1, k2, ?_⟩
            exact match k3 with
            | .inr k3 => .inr k3
            | .inl k3 => .inl ((e3.other fun hE => by
              subst hE
              exact absurd k3 (hNo _)).trans k3)

/-- The original writes a reference to a constant to a local, and the other body
writes the constant. -/
theorem Rel.write_con (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId}
    {u d' : MirTy} {v' : Val}
    (hc : Trusted.MirSemantics.getElem? cs x = some (.con u))
    (hV : ConstRef m m' u v v')
    (hW : writePlaceDestV2 ls m (.local x) d v = .ok (ls₁, m₁))
    (hW' : writePlaceDestV2 ls' m' (.local x) d' v' = .ok (ls₁', m₁')) :
    Rel Rest cs tys tys' ls₁ ls₁' m₁ m₁' ∧ m₁ = m ∧ m₁' = m' := by
  exact match hR.const hc with
  | ⟨t, s, s', h1, h2, h3, h4, h5⟩ => by
    have hI' : ∀ p, s' ≠ .indirect p := fun p hp =>
      hR.slots.noMem x p (hp ▸ h4)
    exact match write_slot h3 h5.1 hW, write_slot h4 hI' hW' with
    | ⟨e1, _, e3⟩, ⟨e1', _, e3'⟩ => by
      subst e1
      subst e1'
      have hNo : ∀ p, Trusted.MirSemantics.getElem? ls x ≠
          some (.indirect p) := fun p hp => h5.1 p (getElem_inj h3 hp)
      refine ⟨(hR.update hc e3 e3' (hR.mems.mono fun _ _ _ ha =>
          match ha with
          | .inl ha => .inl (ha.other e3 hNo)
          | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
        (fun hp => absurd hp (hNo _))
        (fun _ g => ⟨getElem_inj g h2, fun _ hE => (by injection hE),
          fun w hw => ?_⟩)
        (fun hE => by injection hE) (fun _ hE => by injection hE)).1, rfl, rfl⟩
      injection hw with hw
      injection hw with hw
      subst hw
      exact ⟨v', rfl, hV⟩

/-- An assignment of a reference to a constant. The other body assigns the
constant. -/
theorem assign_con (hC : ClsOk cs tys)
    (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId} {u d' : MirTy}
    (hc : Trusted.MirSemantics.getElem? cs x = some (.con u)) {rv : Rvalue}
    (hO : okCon cs tys u rv = true) {v' : Val} {ls₂ ls₂' : List LocalSlot}
    {m₂ m₂' : MemoryState}
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁))
    (h' : evalRvalueV2 tys' ls' m' d' (genCon u rv) vt = .ok (v', ls₁', m₁'))
    (hW : writePlaceDestV2 ls₁ m₁ (.local x) d v = .ok (ls₂, m₂))
    (hW' : writePlaceDestV2 ls₁' m₁' (.local x) d' v' = .ok (ls₂', m₂')) :
    Rel Rest cs tys tys' ls₂ ls₂' m₂ m₂' ∧ Stays ls m m' m₂ ∧
      m₂'.nextAllocId = m'.nextAllocId := by
  exact match con_sim hC hR hO h h' with
  | ⟨hV, e1, e2, hR₁, hS⟩ => by
    subst e1
    subst e2
    exact match hR₁.write_con hc hV hW hW' with
    | ⟨g1, g2, g3⟩ => by
      subst g2
      subst g3
      exact ⟨g1, hS, rfl⟩

/-- A store through a reference that both sides have. -/
theorem assign_store (hC : ClsOk cs tys)
    (hR : Rel Rest cs tys tys' ls ls' m m') {x : LocalId}
    {ps : List ProjectionElem} {mu : Mutability} {pt : MirTy}
    (hc : isSame cs x = true) (hN : noIndex ps = true)
    (ht : Trusted.MirSemantics.getElem? tys x = some (.ref mu pt))
    (hU : isUnsizedTy pt = false) {rv : Rvalue} (hO : okRv cs tys d rv = true)
    {dest dest' : PlaceDestV2} {v' : Val} {ls₂ ls₂' : List LocalSlot}
    {m₂ m₂' : MemoryState}
    (hD : resolvePlaceDestV2 tys ls m ⟨x, .deref :: ps⟩ d = .ok dest)
    (hD' : resolvePlaceDestV2 tys' ls' m' ⟨x, .deref :: ps⟩ d = .ok dest')
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁))
    (h' : evalRvalueV2 tys' ls' m' d (genRv cs rv) vt = .ok (v', ls₁', m₁'))
    (hW : writePlaceDestV2 ls₁ m₁ dest d v = .ok (ls₂, m₂))
    (hW' : writePlaceDestV2 ls₁' m₁' dest' d v' = .ok (ls₂', m₂')) :
    Rel Rest cs tys tys' ls₂ ls₂' m₂ m₂' ∧ Stays ls m m' m₂ ∧
      m₂'.nextAllocId = m'.nextAllocId := by
  exact match hR.same (isSame_eq hc) with
  | ⟨t, s, h1, h2, h3, h4, h5⟩ => by
    have hE := getElem_inj h1 ht
    subst hE
    rw [dest_same h1 h3 h2 h4 h5 hU hN, hD] at hD'
    injection hD' with hD'
    subst hD'
    have hI : inMemory dest = true := by
      have hName : (sameRen cs tys).name x = some x := by
        unfold sameRen
        dsimp only
        rw [hc]
      exact match dest_rn hR.sees.1 hName
          (rnProjs_noIndex _ (ps := .deref :: ps) hN) rfl hD with
      | .inl ⟨hE, _⟩ => by injection hE
      | .inr h => h.1
    exact match rvalue_sim hC hR hO h h' with
    | ⟨e1, e2, e3, hR₁⟩ => by
      subst e1
      subst e2
      subst e3
      exact match write_both hR₁.mems hI hW hW' with
      | ⟨g1, g2, g3, g4, g5⟩ => by
        subst g1
        subst g2
        exact ⟨⟨hR₁.slots.keep g4 (fun hA hLo _ => (g5 hLo).trans hA), g3,
          fun ha => ⟨g4 ▸ (hR₁.known ha).1, by
            rw [g5 (hR₁.known ha).1]
            exact (hR₁.known ha).2⟩⟩,
          fun hA hLo _ => (g5 hLo).trans hA, g4⟩

/-- A statement and `genStmt` of it keep two frames related. -/
theorem stmt_sim {body body' : Body} {frame frame' : FrameState}
    {cm cm' : CallerMemory} {stmt : StatementKind} {s s' : State}
    (hC : ClsOk cs body.locals) (hV : body.vtables = [])
    (hV' : body'.vtables = [])
    (hR : Rel Rest cs body.locals body'.locals frame.locals frame'.locals m m')
    (hO : okStmt cs body.locals body'.locals stmt = true)
    (h : evalStatementV2 body frame m cm stmt = .step s)
    (h' : evalStatementV2 body' frame' m' cm' (genStmt cs stmt) = .step s') :
    ∃ ls₁ ls₁' m₁ m₁', s = stepped frame cm ls₁ m₁ ∧
      s' = stepped frame' cm' ls₁' m₁' ∧
      Rel Rest cs body.locals body'.locals ls₁ ls₁' m₁ m₁' ∧
      Stays frame.locals m m' m₁ ∧ m₁'.nextAllocId = m'.nextAllocId := by
  have hNop : ∀ {b : Body} {f : FrameState} {mm : MemoryState}
      {c : CallerMemory} {u : State},
      evalStatementV2 b f mm c .nop = .step u →
        u = stepped f c f.locals mm := by
    intro b f mm c u h
    injection h with h
    exact h.symm
  -- The slots of a local whose storage starts or ends.
  have hEnd : ∀ {k : LocalId} {old old' s₁ s₁' : LocalSlot}
      {ls₁ ls₁' : List LocalSlot} {m₁ m₁' : MemoryState},
      okStorage cs body.locals k = true →
      Trusted.MirSemantics.getElem? frame.locals k = some old →
      Trusted.MirSemantics.getElem? frame'.locals k = some old' →
      SetAt frame.locals k s₁ ls₁ → SetAt frame'.locals k s₁' ls₁' →
      deallocateLocal m old = .ok m₁ → deallocateLocal m' old' = .ok m₁' →
      (∀ p, s₁ ≠ .indirect p) → (∀ p, s₁' ≠ .indirect p) →
      (∀ {t t'}, Trusted.MirSemantics.getElem? body.locals k = some t →
        Trusted.MirSemantics.getElem? body'.locals k = some t' →
          (t' = t → s₁' = s₁) ∧ (startsEmpty t = true →
            ∀ v, s₁ ≠ .immediate (some v))) →
      Rel Rest cs body.locals body'.locals ls₁ ls₁' m₁ m₁' ∧
        Stays frame.locals m m' m₁ ∧ m₁'.nextAllocId = m'.nextAllocId := by
    intro k old old' s₁ s₁' ls₁ ls₁' m₁ m₁' hS ho ho' hl hl' hD hD' hI hI' hT
    unfold okStorage at hS
    rw [nth_eq, nth_eq] at hS
    induction hc : Trusted.MirSemantics.getElem? cs k with
    | none => rw [hc] at hS; injection hS
    | some c =>
      exact match hR.slots.slot hc with
      | ⟨t, t', _, _, h1, h2, _, _, h5⟩ => by
        rw [hc, h1] at hS
        have hT := hT h1 h2
        have hU := hR.clear hc (fun hE => by subst hE; cases hS) ho ho' hl hl'
          hD hD' hI hI'
          (fun hE => hT.1 (by
            induction hE with
            | inl hE => subst hE; exact h5.1
            | inr hE => subst hE; exact h5.1))
          (fun hE => hT.2 (by
            induction c with
            | same => exact absurd rfl hE
            | val => injection hS
            | _ => exact hS))
        exact ⟨hU.1, hU.2.2, by rw [hU.2.1]⟩
  induction stmt with
  | nop =>
    exact ⟨_, _, _, _, hNop h, hNop h', hR, fun hA _ _ => hA, rfl⟩
  | placeMention pl =>
    refine ⟨_, _, _, _, ?_, hNop h', hR, fun hA _ _ => hA, rfl⟩
    unfold evalStatementV2 at h
    dsimp only at h
    induction hP : readPlaceV2 body.locals frame.locals m false pl with
    | error e => rw [hP] at h; injection h
    | ok q =>
      rw [hP] at h
      dsimp only at h
      induction hZ : placeMentionZstDerefV2 pl q.1 with
      | true => rw [hZ] at h; injection h
      | false =>
        rw [hZ] at h
        injection h with h
        exact h.symm
  | storageLive k =>
    exact match live_inv h, live_inv h' with
    | ⟨t, old, ls₁, m₁, h1, h2, h3, h4, h5⟩,
        ⟨t', old', ls₁', m₁', h1', h2', h3', h4', h5'⟩ => by
      refine ⟨ls₁, ls₁', m₁, m₁', h5, h5', hEnd hO h2 h2' h3 h3' h4 h4'
        (live_open t) (live_open t') (fun g g' => ⟨fun hE => ?_, fun hE => ?_⟩)⟩
      · have e := getElem_inj h1 g
        have e' := getElem_inj h1' g'
        rw [e, e', hE]
      · have e := getElem_inj h1 g
        subst e
        intro v hv
        rw [startsEmpty_ok hE] at hv
        injection hv with hv; injection hv
  | storageDead k =>
    exact match dead_inv h, dead_inv h' with
    | ⟨old, ls₁, m₁, h2, h3, h4, h5⟩, ⟨old', ls₁', m₁', h2', h3', h4', h5'⟩ =>
      ⟨ls₁, ls₁', m₁, m₁', h5, h5', hEnd hO h2 h2' h3 h3' h4 h4'
        (fun _ hE => by injection hE) (fun _ hE => by injection hE)
        (fun _ _ => ⟨fun _ => rfl, fun _ _ hE => by injection hE⟩)⟩
  | assign dst rv =>
    exact match dst, hO, h, h' with
    | ⟨x, []⟩, hO, h, h' => by
      have hO : (match nth cs x with
        | some .same | some .own =>
          match nth body.locals x with
          | some d => okRv cs body.locals d rv
          | none => false
        | some (.ref _) => okRef cs x rv
        | some (.con u) => okCon cs body.locals u rv
        | some .val | none => false) = true := hO
      -- Both sides assign.
      have hBoth : (Trusted.MirSemantics.getElem? cs x = some .same ∨
          Trusted.MirSemantics.getElem? cs x = some .own) →
          (match nth body.locals x with
            | some d => okRv cs body.locals d rv
            | none => false) = true →
          genStmt cs (.assign ⟨x, []⟩ rv) = .assign ⟨x, []⟩ (genRv cs rv) →
          ∃ ls₁ ls₁' m₁ m₁', s = stepped frame cm ls₁ m₁ ∧
            s' = stepped frame' cm' ls₁' m₁' ∧
            Rel Rest cs body.locals body'.locals ls₁ ls₁' m₁ m₁' ∧
            Stays frame.locals m m' m₁ ∧
              m₁'.nextAllocId = m'.nextAllocId := by
        intro hc hO hG
        rw [hG] at h'
        exact match assign_inv hV h, assign_inv hV' h' with
        | ⟨d, dest, v, ls₁, m₁, ls₂, m₂, h1, h2, h3, h4, h5⟩,
            ⟨d', dest', v', ls₁', m₁', ls₂', m₂', h1', h2', h3', h4', h5'⟩ => by
          rw [static_local] at h1 h1'
          injection h2 with h2
          subst h2
          injection h2' with h2'
          subst h2'
          rw [nth_eq, h1] at hO
          exact ⟨ls₂, ls₂', m₂, m₂', h5, h5',
            assign_local hC hR hc h1 h1' hO h3 h3' h4 h4'⟩
      rw [nth_eq] at hO
      induction hc : Trusted.MirSemantics.getElem? cs x with
      | none => rw [hc] at hO; injection hO
      | some c =>
        rw [hc] at hO
        induction c with
        | same =>
          refine hBoth (.inl hc) hO ?_
          unfold genStmt
          dsimp only
          rw [nth_eq, hc]
        | own =>
          refine hBoth (.inr hc) hO ?_
          unfold genStmt
          dsimp only
          rw [nth_eq, hc]
        | val => injection hO
        | ref k =>
          have hG : genStmt cs (.assign ⟨x, []⟩ rv) = .nop := by
            unfold genStmt
            dsimp only
            rw [nth_eq, hc]
          rw [hG] at h'
          exact match assign_inv hV h with
          | ⟨d, dest, v, ls₁, m₁, ls₂, m₂, h1, h2, h3, h4, h5⟩ => by
            injection h2 with h2
            subst h2
            have hA := assign_ref hC hR hO h3 h4
            exact ⟨ls₂, _, m₂, m', h5, hNop h', hA.1, hA.2, rfl⟩
        | con u =>
          have hG : genStmt cs (.assign ⟨x, []⟩ rv) =
              .assign ⟨x, []⟩ (genCon u rv) := by
            unfold genStmt
            dsimp only
            rw [nth_eq, hc]
          rw [hG] at h'
          exact match assign_inv hV h, assign_inv hV' h' with
          | ⟨d, dest, v, ls₁, m₁, ls₂, m₂, h1, h2, h3, h4, h5⟩,
              ⟨d', dest', v', ls₁', m₁', ls₂', m₂', h1', h2', h3', h4',
                h5'⟩ => by
            injection h2 with h2
            subst h2
            injection h2' with h2'
            subst h2'
            exact ⟨ls₂, ls₂', m₂, m₂', h5, h5',
              assign_con hC hR hc hO h3 h3' h4 h4'⟩
    | ⟨x, .deref :: ps⟩, hO, h, h' => by
      have hO : ((isSame cs x && noIndex ps) &&
        match nth body.locals x, placeStaticTyV2 body.locals ⟨x, .deref :: ps⟩,
            placeStaticTyV2 body'.locals ⟨x, .deref :: ps⟩ with
        | some t, some d, some d' =>
          match pointee t with
          | some pt =>
            !isUnsizedTy pt && (MirTy.beq d d' && okRv cs body.locals d rv)
          | none => false
        | some _, some _, none | some _, none, _ | none, _, _ => false) =
          true := hO
      have hS := bool_and_left hO
      have hO := bool_and_right hO
      exact match assign_inv hV h, assign_inv hV' h' with
      | ⟨d, dest, v, ls₁, m₁, ls₂, m₂, h1, h2, h3, h4, h5⟩,
          ⟨d', dest', v', ls₁', m₁', ls₂', m₂', h1', h2', h3', h4', h5'⟩ => by
        rw [h1, h1', nth_eq] at hO
        induction ht : Trusted.MirSemantics.getElem? body.locals x with
        | none => rw [ht] at hO; injection hO
        | some t =>
          rw [ht] at hO
          dsimp only at hO
          induction hp : pointee t with
          | none => rw [hp] at hO; injection hO
          | some pt =>
            rw [hp] at hO
            exact match pointee_inv hp with
            | ⟨mu, hE⟩ => by
              subst hE
              have hd := mirTy_beq_sound _ _
                (bool_and_left (bool_and_right hO))
              subst hd
              exact ⟨ls₂, ls₂', m₂, m₂', h5, h5',
                assign_store hC hR (bool_and_left hS) (bool_and_right hS) ht
                  (bool_not_true_eq_false (bool_and_left hO))
                  (bool_and_right (bool_and_right hO)) h2 h2' h3 h3' h4 h4'⟩
    | ⟨x, .field _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .index _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .constantIndex _ _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .subslice _ _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .downcast _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .unsupported :: _⟩, hO, _, _ => by injection hO
  | _ => injection hO

end

end Anneal.EquivV2.Direct
