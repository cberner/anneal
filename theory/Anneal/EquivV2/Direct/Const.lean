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
public import Anneal.AutoV2.ConstRef
public import Anneal.EquivV2.Direct.Value

public section

/-!
# Constants instead of references to them (`Anneal.EquivV2.Direct.Const`)

Where the original computes a reference to a constant, the other body computes
the constant (`genCon`). The reference then points to the value of the other
body (`con_sim`).
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- The constant to which local `k` refers, if the other body has the constant
instead: its type. -/
@[expose] noncomputable def conOf (cs : List Cls) (k : LocalId) :
    Option MirTy :=
  match nth cs k with
  | some c =>
    match c with
    | .con u => some u
    | .same | .own | .ref _ | .val => none
  | none => none

/-- Whether local `k` refers to a constant of type `u`. -/
@[expose] noncomputable def isCon (cs : List Cls) (u : MirTy) (k : LocalId) :
    Bool :=
  match conOf cs k with
  | some u' => MirTy.beq u u'
  | none => false

/-- The local that an operand reads as a whole. -/
@[expose] def wholeOp : Operand → Option LocalId
  | .copy pl | .move pl =>
    match pl.projection with
    | [] => some pl.localId
    | _ :: _ => none
  | .constant _ => none

/-- The local `x` of the place `*x`. -/
@[expose] def derefOf (pl : Place) : Option LocalId :=
  match pl.projection with
  | [] => none
  | p :: ps =>
    match p with
    | .deref =>
      match ps with
      | [] => some pl.localId
      | _ :: _ => none
    | _ => none

/-- The local from which a right-hand side gets a reference. -/
@[expose] def conSrc : Rvalue → Option LocalId
  | .ref _ pl => derefOf pl
  | .use op | .useRetag op | .cast _ op _ => wholeOp op
  | _ => none

/-- The bytes of a constant to which a literal refers. -/
@[expose] def litBytes (c : ConstOperand) : List RodataByte :=
  match c.lit with
  | .rodataRef bytes _ _ _ => bytes
  | _ => []

/-- The bytes of the constant to which a right-hand side refers. -/
@[expose] def conBytes : Rvalue → List RodataByte
  | .use op | .useRetag op =>
    match op with
    | .constant c => litBytes c
    | .copy _ | .move _ => []
  | _ => []

/-- The constant of type `u` to which the right-hand side `rv` refers. -/
@[expose] def genCon (u : MirTy) (rv : Rvalue) : Rvalue :=
  match conSrc rv with
  | some k => .use (.copy ⟨k, []⟩)
  | none => .use (.constant ⟨u, .rodataBytes (conBytes rv)⟩)

/-- Whether `c` is a reference to a constant of type `u`. -/
@[expose] noncomputable def okLit (u : MirTy) (c : ConstOperand) : Bool :=
  match c.lit with
  | .rodataRef bytes al off len =>
    match layoutOfTyV2 u with
    | some lay =>
      (MirTy.beq c.ty (.ref .shared u) && (isPointeeShape u &&
        (Nat.beq off 0 && len.isNone))) &&
        (Nat.beq bytes.length lay.size &&
          (Nat.blt bytes.length isizeMaxBytes && Nat.ble al 29))
    | none => false
  | _ => false

/-- Whether an operand is a reference to a constant of type `u`. -/
@[expose] noncomputable def okConOp (cs : List Cls) (u : MirTy) (op : Operand) :
    Bool :=
  match op with
  | .copy _ | .move _ =>
    match wholeOp op with
    | some k => isCon cs u k
    | none => false
  | .constant c => okLit u c

/-- Whether an operand is a reference to an array of type `u` that becomes a
slice of type `castTy`. -/
@[expose] noncomputable def okUnsize (cs : List Cls) (tys : List MirTy)
    (u : MirTy) (op : Operand) (castTy : MirTy) : Bool :=
  match wholeOp op, asIntArray u, asSliceRef castTy with
  | some x, some _, some _ =>
    isCon cs u x &&
      match nth tys x with
      | some t =>
        match pointee t with
        | some pt => MirTy.beq pt u
        | none => false
      | none => false
  | some _, some _, none | some _, none, _ | none, _, _ => false

/-- Whether a right-hand side is a reference to the constant that `genCon` of it
computes. A reference to an array may become a slice. -/
@[expose] noncomputable def okCon (cs : List Cls) (tys : List MirTy)
    (u : MirTy) (rv : Rvalue) : Bool :=
  match rv with
  | .ref _ pl =>
    match derefOf pl with
    | some x => isCon cs u x
    | none => false
  | .use op | .useRetag op => okConOp cs u op
  | .cast k op castTy =>
    match k with
    | .unsize => okUnsize cs tys u op castTy
    | _ => false
  | _ => false

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' ls₁ ls₁' : List LocalSlot} {k n : LocalId}
  {d d' t u : MirTy} {o : Option Val} {v v' : Val} {vt vt' : List VTableDesc}

theorem conOf_eq (h : conOf cs k = some u) :
    Trusted.MirSemantics.getElem? cs k = some (.con u) := by
  unfold conOf at h
  rw [nth_eq] at h
  induction hc : Trusted.MirSemantics.getElem? cs k with
  | none => rw [hc] at h; injection h
  | some c =>
    rw [hc] at h
    induction c with
    | con u' => injection h with h; rw [h]
    | _ => injection h

theorem isCon_eq (h : isCon cs u k = true) :
    Trusted.MirSemantics.getElem? cs k = some (.con u) := by
  unfold isCon at h
  induction hc : conOf cs k with
  | none => rw [hc] at h; injection h
  | some u' =>
    rw [hc] at h
    rw [AutoV2.mirTy_beq_sound _ _ h]
    exact conOf_eq hc

/-- The slots of a reference to a constant and of the constant. -/
theorem Rel.const (hR : Rel Rest cs tys tys' ls ls' m m')
    (hc : Trusted.MirSemantics.getElem? cs k = some (.con u)) : ∃ t s s',
      Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? tys' k = some u ∧
      Trusted.MirSemantics.getElem? ls k = some s ∧
      Trusted.MirSemantics.getElem? ls' k = some s' ∧ ConOk m m' u s s' :=
  match hR.slots.slot hc with
  | ⟨t, _, s, s', h1, h2, h3, h4, h5, h6⟩ => ⟨t, s, s', h1, h5 ▸ h2, h3, h4, h6⟩

/-- The other body reads a constant. -/
theorem con_copy {w : Val}
    (hs : Trusted.MirSemantics.getElem? ls' k = some (.immediate (some w)))
    (h : evalRvalueV2 tys' ls' m' d (.use (.copy ⟨k, []⟩)) vt =
      .ok (v, ls₁', m₁')) : v = w ∧ ls₁' = ls' ∧ m₁' = m' := by
  exact match use_inv (.inl h) with
  | ⟨t, h⟩ => by
    have h : readPlaceV2 tys' ls' m' false ⟨k, []⟩ = _ := h
    rw [readPlace_imm m' false hs] at h
    induction ht : Trusted.MirSemantics.getElem? tys' k with
    | none => rw [ht] at h; injection h
    | some t₀ =>
      rw [ht] at h
      have h := (ok_check h).2
      injection h with h
      injection h with _ h
      injection h with h1 h
      injection h with h2 h3
      injection h1 with h1
      exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- The original reads a reference to a constant. -/
theorem con_read (hC : ClsOk cs tys) (hR : Rel Rest cs tys tys' ls ls' m m')
    (hc : Trusted.MirSemantics.getElem? cs k = some (.con u)) {op : Operand}
    (hO : wholeOp op = some k)
    (h : evalOperandToSlotV2 tys ls m op = .ok (t, some v, ls₁, m₁)) :
    Trusted.MirSemantics.getElem? tys k = some t ∧ m₁ = m ∧
      Rel Rest cs tys tys' ls₁ ls' m m' ∧ ∃ w,
        Trusted.MirSemantics.getElem? ls' k = some (.immediate (some w)) ∧
          ConstRef m m' u v w := by
  exact match hR.const hc with
  | ⟨t₀, s, s', h1, h2, h3, h4, h5⟩ => by
    have hN : ∀ p, Trusted.MirSemantics.getElem? ls k ≠ some (.indirect p) :=
      fun p hp => h5.1 p (getElem_inj h3 hp)
    exact match op, hO, h with
    | .constant _, hO, _ => by injection hO
    | .copy ⟨_, _ :: _⟩, hO, _ => by injection hO
    | .move ⟨_, _ :: _⟩, hO, _ => by injection hO
    | .copy ⟨x, []⟩, hO, h => by
      injection hO with hO
      subst hO
      have h : readPlaceV2 tys ls m false ⟨x, []⟩ = _ := h
      exact match read_open hN h with
      | ⟨o, ho⟩ => by
        rw [readPlace_imm m false ho, h1] at h
        have h := (ok_check h).2
        injection h with h
        injection h with e1 h
        injection h with e2 h
        injection h with e3 e4
        subst e1
        subst e2
        subst e3
        exact match h5.2 v (getElem_inj h3 ho) with
        | ⟨w, g1, g2⟩ => ⟨h1, e4.symm, hR, w, g1 ▸ h4, g2⟩
    | .move ⟨x, []⟩, hO, h => by
      injection hO with hO
      subst hO
      have h : readPlaceV2 tys ls m true ⟨x, []⟩ = _ := h
      exact match read_open hN h, (hC.con hc).2 with
      | ⟨o, ho⟩, ⟨mu, pt, hT⟩ => by
        have hE := getElem_inj h1 hT
        subst hE
        rw [readPlace_imm m true ho, h1] at h
        have h := (ok_check h).2
        have hL : liveUninitSlot (.ref mu pt) = .immediate none := rfl
        rw [hL] at h
        induction hS : Trusted.MirSemantics.setElem? ls x (.immediate none) with
        | none => rw [hS] at h; injection h
        | some l =>
          rw [hS] at h
          injection h with h
          injection h with e1 h
          injection h with e2 h
          injection h with e3 e4
          subst e1
          subst e2
          subst e3
          have hl := setAt_of hS
          have hU := hR.update hc hl (SetAt.same h4)
            (hR.mems.mono fun _ _ _ ha => match ha with
              | .inl ha => .inl (ha.other hl hN)
              | .inr ha => .inr ha) rfl (fun hA _ _ => hA)
            (fun hp => absurd hp (hN _))
            (fun g1 g2 => ⟨getElem_inj g2 h2, fun _ hE => (by injection hE),
              fun _ hE => by injection hE with hE; injection hE⟩)
            (fun hE => by injection hE)
            (fun p hE => hR.slots.noMem x p (hE ▸ h4))
          exact match h5.2 v (getElem_inj h3 ho) with
          | ⟨w, g1, g2⟩ => ⟨h1, e4.symm, hU.1, w, g1 ▸ h4, g2⟩

/-- What `okLit` says about a constant. -/
theorem okLit_inv {c : ConstOperand} (h : okLit u c = true) :
    ∃ bytes al lay, c = ⟨.ref .shared u, .rodataRef bytes al 0 none⟩ ∧
      isPointeeShape u = true ∧ layoutOfTyV2 u = some lay ∧
        bytes.length = lay.size ∧
          Nat.blt bytes.length isizeMaxBytes = true ∧
            Nat.ble al 29 = true := by
  induction c with
  | mk ty lit =>
    unfold okLit at h
    induction lit with
    | rodataRef bytes al off len =>
      dsimp only at h
      induction hL : layoutOfTyV2 u with
      | none => rw [hL] at h; injection h
      | some lay =>
        rw [hL] at h
        have h1 := bool_and_left h
        have h2 := bool_and_right h
        have h3 := bool_and_right h1
        have h4 := bool_and_right h3
        have hLen : len = none := by
          induction len with
          | none => rfl
          | some n => injection bool_and_right h4
        rw [AutoV2.mirTy_beq_sound _ _ (bool_and_left h1),
          nat_eq_of_beq (bool_and_left h4), hLen]
        exact ⟨bytes, al, lay, rfl, bool_and_left h3, rfl,
          nat_eq_of_beq (bool_and_left h2), bool_and_left (bool_and_right h2),
          bool_and_right (bool_and_right h2)⟩
    | _ => injection h

/-- The original gets new memory for a constant. All other memory stays. -/
theorem Rel.new_const (hR : Rel Rest cs tys tys' ls ls' m m')
    (bs : List AllocByte) (al : Nat) :
    Rel Rest cs tys tys' ls ls' (allocRodataMemory m bs al).1 m' ∧
      Stays ls m m' (allocRodataMemory m bs al).1 := by
  have hA := hR.mems.alloc_const bs al
  have hK : ∀ {a : AllocId} {x : Allocation}, look m a = some x →
      look (allocRodataMemory m bs al).1 a = some x := fun h =>
    (hA.2.2 fun hE =>
      absurd (hE ▸ hR.mems.lt_next h) (Nat.lt_irrefl _)).trans h
  refine ⟨⟨hR.slots.keep rfl fun h _ _ => hK h, hA.1, fun {a} ha => ?_⟩,
    fun h _ _ => hK h⟩
  refine ⟨(hR.known ha).1, fun hN => ?_⟩
  induction hL : look m a with
  | none => exact (hR.known ha).2 hL
  | some x => rw [hK hL] at hN; injection hN

/-- The original gets a reference to a new constant, and the other body the
constant. -/
theorem lit_sim (hR : Rel Rest cs tys tys' ls ls' m m') {c : ConstOperand}
    (hO : okLit u c = true)
    (h : evalOperandToSlotV2 tys ls m (.constant c) =
      .ok (t, some v, ls₁, m₁))
    (h' : evalOperandToSlotV2 tys' ls' m'
      (.constant ⟨u, .rodataBytes (litBytes c)⟩) =
        .ok (d, some v', ls₁', m₁')) :
    ConstRef m₁ m' u v v' ∧ ls₁' = ls' ∧ m₁' = m' ∧
      Rel Rest cs tys tys' ls₁ ls' m₁ m' ∧ Stays ls m m' m₁ := by
  exact match okLit_inv hO with
  | ⟨bytes, al, lay, hE, h1, h2, h3, h4, h5⟩ => by
    subst hE
    have h : evalRodataRefConstV2 (.ref .shared u) bytes al 0 none ls m = _ :=
      h
    rw [rodataRef_eq h1 h4 h5 rfl] at h
    have h := (ok_check h).2
    induction hV : refValidInMem
        (allocRodataMemory m (bytes.map rodataByteToAllocByte) al).1 .shared u
        (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩) with
    | error k => rw [hV] at h; injection h
    | ok _ =>
      rw [hV] at h
      injection h with h
      injection h with _ h
      injection h with e1 h
      injection h with e2 e3
      injection e1 with e1
      subst e1
      subst e2
      subst e3
      -- The value of the other body.
      unfold evalOperandToSlotV2 litBytes at h'
      dsimp only at h'
      have h' := (ok_check h').2
      induction hD : decodeValV2 profileV2TargetEndian u
          (bytes.map rodataByteToAllocByte) with
      | error k => rw [hD] at h'; injection h'
      | ok x =>
        rw [hD] at h'
        induction x with
        | none => injection h'
        | some w =>
          injection h' with h'
          injection h' with _ h'
          injection h' with g1 h'
          injection h' with g2 g3
          injection g1 with g1
          subst g1
          have hN := hR.new_const (bytes.map rodataByteToAllocByte) al
          have hB : (bytes.map rodataByteToAllocByte).length < Nat.pow 2 64 :=
            by
              rw [map_length]
              exact Nat.lt_trans ((nat_blt_iff _ _).mp h4) (by decide)
          refine ⟨⟨m.nextAllocId, _, _, .inl rfl, rfl, hR.mems.next,
            (hR.mems.alloc_const _ al).2.1, ⟨rfl, hB⟩, lay, h2, ?_⟩, g2.symm,
            g3.symm, hN⟩
          have hT : (bytes.map rodataByteToAllocByte).take lay.size =
              bytes.map rodataByteToAllocByte := by
            rw [← h3, ← map_length rodataByteToAllocByte bytes]
            exact take_length _
          change decodeValV2 profileV2TargetEndian u
            ((bytes.map rodataByteToAllocByte).take lay.size) = _
          rw [hT]
          exact hD

/-- A reference to an array becomes a slice. -/
theorem unsize_inv {op : Operand} {mu mu' : Mutability} {e e' : MirTy} {n : Nat}
    (hT : ∀ {t w l mm}, evalOperandToSlotV2 tys ls m op =
      .ok (t, some w, l, mm) → t = .ref mu (.array e n))
    (h : evalRvalueV2 tys ls m d (.cast .unsize op (.ref mu' (.slice e'))) vt =
      .ok (v, ls₁, m₁)) :
    ∃ t p, evalOperandToSlotV2 tys ls m op = .ok (t, some (.ptr p), ls₁, m₁) ∧
      v = .slicePtr p (UInt64.ofNat n) := by
  unfold evalRvalueV2 at h
  dsimp only at h
  have h := (ok_check h).2
  induction hE : evalOperandToSlotV2 tys ls m op with
  | error k => rw [hE] at h; injection h
  | ok q =>
    exact match q, hE with
    | (_, none, _, _), hE => by rw [hE] at h; injection h
    | (t, some w, l, mm), hE => by
      have hT := hT hE
      subst hT
      rw [hE] at h
      cases w with
      | ptr p =>
        have h := (ok_check (ok_check h).2).2
        induction h1 : refValidInMem mm mu (.array e n) (.ptr p) with
        | error k => rw [h1] at h; injection h
        | ok _ =>
          rw [h1] at h
          dsimp only at h
          induction h2 : refValidInMem mm mu' (.slice e')
              (.slicePtr p (UInt64.ofNat n)) with
          | error k => rw [h2] at h; injection h
          | ok _ =>
            rw [h2] at h
            injection h with h
            injection h with e1 h
            injection h with e2 e3
            subst e2
            subst e3
            exact ⟨_, p, rfl, e1.symm⟩
      | _ => injection h

/-- A slice with all entries of a constant array. -/
theorem ConstRef.slice {e : MirTy} {n : Nat} {p : PtrVal}
    (h : ConstRef m m' (.array e n) (.ptr p) v) :
    ConstRef m m' (.array e n) (.slicePtr p (UInt64.ofNat n)) v :=
  match h with
  | ⟨a, al, _, .inl h1, h2⟩ => by
    injection h1 with h1
    subst h1
    exact ⟨a, al, p, .inr ⟨e, n, rfl, rfl⟩, h2⟩
  | ⟨_, _, _, .inr ⟨_, _, _, h1⟩, _⟩ => by injection h1

/-- The original computes a reference to the constant that the other body
computes. -/
theorem con_sim (hC : ClsOk cs tys) (hR : Rel Rest cs tys tys' ls ls' m m')
    {rv : Rvalue} (hO : okCon cs tys u rv = true)
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁))
    (h' : evalRvalueV2 tys' ls' m' d' (genCon u rv) vt' =
      .ok (v', ls₁', m₁')) :
    ConstRef m₁ m' u v v' ∧ ls₁' = ls' ∧ m₁' = m' ∧
      Rel Rest cs tys tys' ls₁ ls' m₁ m' ∧ Stays ls m m' m₁ := by
  -- A local that has the reference.
  have hLocal : ∀ {k : LocalId} {op : Operand} {t : MirTy} {w : Val}
      {l : List LocalSlot} {mm : MemoryState},
      isCon cs u k = true → wholeOp op = some k → conSrc rv = some k →
      evalOperandToSlotV2 tys ls m op = .ok (t, some w, l, mm) →
      Trusted.MirSemantics.getElem? tys k = some t ∧ mm = m ∧
        Rel Rest cs tys tys' l ls' m m' ∧ ConstRef m m' u w v' ∧
          ls₁' = ls' ∧ m₁' = m' := by
    intro k op t w l mm hc hOp hS hE
    exact match con_read hC hR (isCon_eq hc) hOp hE with
    | ⟨g1, g2, g3, x, g4, g5⟩ => by
      unfold genCon at h'
      rw [hS] at h'
      exact match con_copy g4 h' with
      | ⟨g6, g7, g8⟩ => ⟨g1, g2, g3, g6 ▸ g5, g7, g8⟩
  have hUse : ∀ {op : Operand}, okConOp cs u op = true →
      (∀ k, wholeOp op = some k → conSrc rv = some k) →
      (∀ c, op = .constant c → genCon u rv =
        .use (.constant ⟨u, .rodataBytes (litBytes c)⟩)) →
      (∃ t, evalOperandToSlotV2 tys ls m op = .ok (t, some v, ls₁, m₁)) →
      ConstRef m₁ m' u v v' ∧ ls₁' = ls' ∧ m₁' = m' ∧
        Rel Rest cs tys tys' ls₁ ls' m₁ m' ∧ Stays ls m m' m₁ := by
    intro op hO hS hG hE
    have hWhole : ∀ {k}, wholeOp op = some k → isCon cs u k = true →
        ConstRef m₁ m' u v v' ∧ ls₁' = ls' ∧ m₁' = m' ∧
          Rel Rest cs tys tys' ls₁ ls' m₁ m' ∧ Stays ls m m' m₁ := by
      intro k hk hc
      exact match hE with
      | ⟨t, hE⟩ => by
        exact match hLocal hc hk (hS k hk) hE with
        | ⟨_, g2, g3, g4, g5, g6⟩ => by
          subst g2
          exact ⟨g4, g5, g6, g3, fun hA _ _ => hA⟩
    induction op with
    | constant c =>
      rw [hG c rfl] at h'
      exact match hE, use_inv (.inl h') with
      | ⟨_, hE⟩, ⟨_, hE'⟩ => lit_sim hR hO hE hE'
    | copy pl =>
      unfold okConOp at hO
      induction hk : wholeOp (.copy pl) with
      | none => dsimp only at hO; rw [hk] at hO; injection hO
      | some k => dsimp only at hO; rw [hk] at hO; exact hWhole hk hO
    | move pl =>
      unfold okConOp at hO
      induction hk : wholeOp (.move pl) with
      | none => dsimp only at hO; rw [hk] at hO; injection hO
      | some k => dsimp only at hO; rw [hk] at hO; exact hWhole hk hO
  induction rv with
  | use op =>
    refine hUse (op := op) hO (fun _ hk => hk) (fun c hc => ?_)
      (use_inv (.inl h))
    subst hc
    rfl
  | useRetag op =>
    refine hUse (op := op) hO (fun _ hk => hk) (fun c hc => ?_)
      (use_inv (.inr h))
    subst hc
    rfl
  | ref mu pl =>
    exact match pl, hO, h, h' with
    | ⟨x, [.deref]⟩, hO, h, h' => by
      have hO : isCon cs u x = true := hO
      have hc := isCon_eq hO
      exact match hR.const hc, (hC.con hc).2 with
      | ⟨t, s, s', h1, _, h3, h4, h5⟩, ⟨sm, pt, hT⟩ => by
        exact match ref_value hT h3 h5.1 rfl h with
        | ⟨e1, e2, w, e3, e4⟩ => by
          injection e4 with e4
          subst e4
          subst e1
          subst e2
          exact match h5.2 w e3 with
          | ⟨x', g1, g2⟩ => by
            exact match con_copy (g1 ▸ h4) h' with
            | ⟨g3, g4, g5⟩ => ⟨g3 ▸ g2, g4, g5, hR, fun hA _ _ => hA⟩
    | ⟨x, []⟩, hO, _, _ => by injection hO
    | ⟨x, .deref :: _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .field _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .index _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .constantIndex _ _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .subslice _ _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .downcast _ :: _⟩, hO, _, _ => by injection hO
    | ⟨x, .unsupported :: _⟩, hO, _, _ => by injection hO
  | cast c op castTy =>
    induction c with
    | unsize =>
      have hO : okUnsize cs tys u op castTy = true := hO
      unfold okUnsize at hO
      induction h1 : wholeOp op with
      | none => rw [h1] at hO; injection hO
      | some x =>
        induction h2 : asIntArray u with
        | none => rw [h1, h2] at hO; injection hO
        | some q =>
          induction h3 : asSliceRef castTy with
          | none => rw [h1, h2, h3] at hO; injection hO
          | some r =>
            rw [h1, h2, h3] at hO
            dsimp only at hO
            have hc := bool_and_left hO
            have hO := bool_and_right hO
            exact match q, h2, r, h3 with
            | (w, s, n), h2, (mu', w', s'), h3 => by
              have hA := asIntArray_eq h2
              have hS := asSliceRef_eq h3
              rw [nth_eq] at hO
              induction ht : Trusted.MirSemantics.getElem? tys x with
              | none => rw [ht] at hO; injection hO
              | some t =>
                rw [ht] at hO
                dsimp only at hO
                induction hp : pointee t with
                | none => rw [hp] at hO; injection hO
                | some pt =>
                  rw [hp] at hO
                  have hE := AutoV2.mirTy_beq_sound _ _ hO
                  subst hE
                  exact match pointee_inv hp with
                  | ⟨mu, hT⟩ => by
                    subst hT
                    subst hS
                    subst hA
                    have hU := unsize_inv (mu := mu) (e := .int w s) (n := n)
                      (fun hE => (getElem_inj ht
                        (con_read hC hR (isCon_eq hc) h1 hE).1).symm) h
                    exact match hU with
                    | ⟨t, p, hE, hV⟩ => by
                      subst hV
                      exact match hLocal hc h1 h1 hE with
                      | ⟨_, g2, g3, g4, g5, g6⟩ => by
                        subst g2
                        exact ⟨g4.slice, g5, g6, g3, fun hA _ _ => hA⟩
    | _ => injection hO
  | _ => injection hO

end

end Anneal.EquivV2.Direct
