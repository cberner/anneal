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
public import Anneal.EquivV2.Normal
public import Anneal.EquivV2.Value
public import Anneal.EquivV2.Direct.Operand

public section

/-!
# Right-hand sides without references to locals
(`Anneal.EquivV2.Direct.Value`)

If `okRv` holds, then a right-hand side and `genRv` of it have the same value,
unless one of them faults (`rvalue_sim`). Neither changes memory.
-/

namespace Anneal.EquivV2.Direct

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- Whether a local has the same value on both sides. -/
@[expose] noncomputable def isSame (cs : List Cls) (k : LocalId) : Bool :=
  match nth cs k with
  | some .same => true
  | some .own | some (.ref _) | some .val | some (.con _) | none => false

/-- The locals that have the same value on both sides. None of them is in
memory. -/
@[expose] noncomputable def sameRen (cs : List Cls) (tys : List MirTy) :
    Ren where
  name k := match isSame cs k with | true => some k | false => none
  tyOf k := match isSame cs k with | true => nth tys k | false => none
  imm k := isSame cs k
  mayMove k :=
    match isSame cs k with
    | true =>
      match nth tys k with
      | some t => isMovable t
      | none => false
    | false => false
  mem _ := false

/-- Whether the address of `(*x).ps` depends on `x` only, if `x` refers to a
`pt`. -/
@[expose] noncomputable def borrowOk (pt : MirTy) (ps : List ProjectionElem) :
    Bool :=
  match ps with
  | [] => true
  | p :: ps =>
    (noIndex (p :: ps) && !isUnsizedTy pt) &&
      match projectMemoryLayoutV2 pt (p :: ps) with
      | .ok _ => true
      | .error _ => false

/-- The address of `(*x).ps`, where `w` is the value of `x`. -/
@[expose] noncomputable def lentTo (pt : MirTy) (ps : List ProjectionElem)
    (w : Val) : Option Val :=
  match ps with
  | [] => some w
  | p :: ps =>
    match w with
    | .ptr q =>
      match projectMemoryLayoutV2 pt (p :: ps) with
      | .ok (_, o) =>
        some (.ptr ⟨q.allocId, UInt64.ofNat (q.offsetBytes.toNat + o), .isize⟩)
      | .error _ => none
    | _ => none

/-- Whether an operand is an integer or a boolean. -/
@[expose] noncomputable def isWordOp (tys : List MirTy) : Operand → Bool
  | .constant c => isWord c.ty
  | .copy pl | .move pl =>
    match nth tys pl.localId with
    | none => false
    | some t =>
      match pl.projection with
      | [] => isWord t
      | .deref :: ps =>
        match pointee t with
        | some pt =>
          match leafTy pt ps with
          | some t => isWord t
          | none => false
        | none => false
      | _ => false

/-- A right-hand side of the other body. -/
@[expose] noncomputable def genRv (cs : List Cls) : Rvalue → Rvalue
  | .use op => .use (genOp cs op)
  | .useRetag op => .useRetag (genOp cs op)
  | .binaryOp op a b => .binaryOp op (genOp cs a) (genOp cs b)
  | rv => rv

/-- Whether a borrow goes through a reference that both sides have. -/
@[expose] noncomputable def okBorrow (cs : List Cls) (tys : List MirTy)
    (pl : Place) : Bool :=
  match pl.projection with
  | [] => false
  | p :: ps =>
    match p with
    | .deref =>
      isSame cs pl.localId &&
        match nth tys pl.localId with
        | some t =>
          match pointee t with
          | some pt => borrowOk pt ps
          | none => false
        | none => false
    | _ => false

/-- Whether a right-hand side of type `d` only reads locals that are the same on
both sides. -/
@[expose] noncomputable def okRen (cs : List Cls) (tys : List MirTy)
    (d : MirTy) (rv : Rvalue) : Bool :=
  match rnRvalue (sameRen cs tys) d rv with
  | some (_, js) => stableRvalue (sameRen cs tys) rv && js.all (isSame cs)
  | none => false

/-- Whether an operand copies an entry of an array, and both sides have the
array and the index in locals. -/
@[expose] noncomputable def isEntry (cs : List Cls) : Operand → Bool
  | .copy pl =>
    match pl.projection with
    | [] => false
    | p :: ps =>
      match p with
      | .index j => ps.isEmpty && (isSame cs pl.localId && isSame cs j)
      | _ => false
  | .move _ | .constant _ => false

/-- Whether a right-hand side of type `d` and `genRv` of it have the same
value. -/
@[expose] noncomputable def okRv (cs : List Cls) (tys : List MirTy)
    (d : MirTy) (rv : Rvalue) : Bool :=
  match rv with
  | .use op | .useRetag op => okOp cs tys op || isEntry cs op
  | .binaryOp op a b =>
    !isOffset op && (isWordOp tys a && (okOp cs tys a && okOp cs tys b))
  | .ref _ pl => okBorrow cs tys pl
  | rv => okRen cs tys d rv

section
variable {Rest : AllocId → Prop} {m m' m₁ m₁' : MemoryState} {cs : List Cls}
  {tys tys' : List MirTy} {ls ls' ls₁ ls₁' : List LocalSlot} {k n : LocalId}
  {d t pt : MirTy} {o : Option Val} {ps : List ProjectionElem} {v v' : Val}
  {vt : List VTableDesc}

theorem isSame_eq (h : isSame cs k = true) :
    Trusted.MirSemantics.getElem? cs k = some .same := by
  unfold isSame at h
  rw [nth_eq] at h
  induction hc : Trusted.MirSemantics.getElem? cs k with
  | none => rw [hc] at h; injection h
  | some c => rw [hc] at h; induction c <;> first | rfl | injection h

/-- The slot of a local that is the same on both sides. -/
theorem Rel.same (hR : Rel Rest cs tys tys' ls ls' m m')
    (hc : Trusted.MirSemantics.getElem? cs k = some .same) :
    ∃ t s, Trusted.MirSemantics.getElem? tys k = some t ∧
      Trusted.MirSemantics.getElem? tys' k = some t ∧
      Trusted.MirSemantics.getElem? ls k = some s ∧
      Trusted.MirSemantics.getElem? ls' k = some s ∧ ∀ p, s ≠ .indirect p := by
  exact match hR.slots.slot hc with
  | ⟨t, t', s, s', h1, h2, h3, h4, h5⟩ => by
    have h6 := h5.1
    subst h6
    have h6 := h5.2
    subst h6
    refine ⟨t', s', h1, h2, h3, h4, fun p hp => ?_⟩
    subst hp
    exact hR.slots.noMem k p h4

theorem Rel.sees (hR : Rel Rest cs tys tys' ls ls' m m') :
    Sees (sameRen cs tys) tys ls tys' ls' ∧
      Sees (sameRen cs tys) tys' ls' tys' ls' := by
  have hName : ∀ {k n : LocalId}, (sameRen cs tys).name k = some n →
      n = k ∧ Trusted.MirSemantics.getElem? cs k = some .same := by
    intro k n h
    unfold sameRen at h
    dsimp only at h
    induction hS : isSame cs k with
    | false => rw [hS] at h; injection h
    | true =>
      rw [hS] at h
      injection h with h
      exact ⟨h.symm, isSame_eq hS⟩
  have hTy : ∀ {k : LocalId} {t : MirTy}, (sameRen cs tys).tyOf k = some t →
      Trusted.MirSemantics.getElem? cs k = some .same ∧
        Trusted.MirSemantics.getElem? tys k = some t := by
    intro k t h
    unfold sameRen at h
    dsimp only at h
    induction hS : isSame cs k with
    | false => rw [hS] at h; injection h
    | true =>
      rw [hS] at h
      dsimp only at h
      rw [nth_eq] at h
      exact ⟨isSame_eq hS, h⟩
  have hMove : ∀ {k : LocalId}, (sameRen cs tys).mayMove k = true →
      isSame cs k = true ∧ ∃ t, Trusted.MirSemantics.getElem? tys k = some t ∧
        liveUninitSlot t = .immediate none ∧ isSupportedV2LocalTy t = true := by
    intro k h
    unfold sameRen at h
    dsimp only at h
    induction hS : isSame cs k with
    | false => rw [hS] at h; injection h
    | true =>
      rw [hS] at h
      dsimp only at h
      rw [nth_eq] at h
      induction ht : Trusted.MirSemantics.getElem? tys k with
      | none => rw [ht] at h; injection h
      | some t => rw [ht] at h; exact ⟨rfl, t, rfl, isMovable_ok h⟩
  constructor
  · exact {
      ty := fun hn ht => by
        have hN := hName hn
        rw [hN.1]
        exact match hR.same hN.2 with
        | ⟨t, s, h1, h2, _⟩ => by
          have hE := getElem_inj h1 ht
          subst hE
          exact h2
      slot := fun hn hs => by
        have hN := hName hn
        rw [hN.1]
        exact match hR.same hN.2 with
        | ⟨t, s, _, _, h3, h4, _⟩ => by
          have hE := getElem_inj h3 hs
          subst hE
          exact h4
      tyOf := fun h => (hTy h).2
      imm := fun h p hp => by
        exact match hR.same (isSame_eq h) with
        | ⟨t, s, _, _, h3, _, h5⟩ => h5 p (getElem_inj h3 hp)
      move := fun h => hMove h
      mem := fun h => by injection h }
  · exact {
      ty := fun hn ht => by rw [(hName hn).1]; exact ht
      slot := fun hn hs => by rw [(hName hn).1]; exact hs
      tyOf := fun h => by
        exact match hR.same (hTy h).1 with
        | ⟨t, s, h1, h2, _⟩ => by
          have hE := getElem_inj h1 (hTy h).2
          subst hE
          exact h2
      imm := fun h p hp => hR.slots.noMem _ p hp
      move := fun h => by
        exact match hMove h with
        | ⟨h1, t, h2, h3⟩ => by
          exact match hR.same (isSame_eq h1) with
          | ⟨t', s, g1, g2, _⟩ => by
            have hE := getElem_inj g1 h2
            subst hE
            exact ⟨h1, t', g2, h3⟩
      mem := fun h => by injection h }

theorem getElem_ext {α : Type} : ∀ {xs ys : List α},
    (∀ k, Trusted.MirSemantics.getElem? xs k =
      Trusted.MirSemantics.getElem? ys k) → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by have h := h 0; injection h
  | x :: _, [], h => by have h := h 0; injection h
  | x :: xs, y :: ys, h => by
    have h0 := h 0
    injection h0 with h0
    subst h0
    exact congrArg (List.cons x) (getElem_ext fun k => h (k + 1))

/-- Both sides moved the same locals out. -/
theorem Rel.moved : ∀ {js : List LocalId} {ls ls' : List LocalSlot},
    Rel Rest cs tys tys' ls ls' m m' → js.all (isSame cs) = true →
      Moved js ls ls₁ → Moved js ls' ls₁' →
      Rel Rest cs tys tys' ls₁ ls₁' m m'
  | [], ls, ls', hR, _, h, h' => by
    have hE : ls₁ = ls := getElem_ext fun _ => h.same rfl
    have hE' : ls₁' = ls' := getElem_ext fun _ => h'.same rfl
    subst hE
    subst hE'
    exact hR
  | j :: js, ls, ls', hR, hJ, h, h' => by
    have hJ : (isSame cs j && js.all (isSame cs)) = true := hJ
    have hc := isSame_eq (bool_and_left hJ)
    have hStep : ∀ {xs xs₁ ys : List LocalSlot}, Moved (j :: js) xs xs₁ →
        Trusted.MirSemantics.setElem? xs j (.immediate none) = some ys →
        Moved js ys xs₁ := by
      intro xs xs₁ ys hM hS
      have hS := setElem?_some hS
      exact {
        len := hM.len.trans hS.2.2.symm
        out := fun {k} hk => hM.out (by
          rw [isIn_cons]
          induction Nat.beq k j with
          | true => rfl
          | false => exact hk)
        same := fun {k} hk => by
          induction hb : Nat.beq k j with
          | true =>
            rw [nat_eq_of_beq hb, hS.1]
            exact hM.out (by rw [isIn_cons, nat_beq_refl])
          | false =>
            rw [hS.2.1 k (fun hE => by rw [hE, nat_beq_refl] at hb; cases hb)]
            exact hM.same (by rw [isIn_cons, hb]; exact hk) }
    exact match hR.same hc with
    | ⟨_, _, _, _, h3, h4, _⟩ => by
      exact match setElem?_spec (.immediate none) h3,
          setElem?_spec (.immediate none) h4 with
      | ⟨l, g1, _⟩, ⟨l', g2, _⟩ =>
        (hR.set_same hc (fun _ hE => by injection hE) (setAt_of g1)
          (setAt_of g2)).moved (bool_and_right hJ) (hStep h g1) (hStep h' g2)

/-- A borrow through a reference that is not in memory. -/
theorem ref_value {sm mu : Mutability} {s : LocalSlot}
    (ht : Trusted.MirSemantics.getElem? tys k = some (.ref sm pt))
    (hs : Trusted.MirSemantics.getElem? ls k = some s)
    (hI : ∀ p, s ≠ .indirect p) (hB : borrowOk pt ps = true)
    (h : evalRvalueV2 tys ls m d (.ref mu ⟨k, .deref :: ps⟩) vt =
      .ok (v, ls₁, m₁)) :
    ls₁ = ls ∧ m₁ = m ∧ ∃ w, s = .immediate (some w) ∧
      lentTo pt ps w = some v := by
  have hG : Gives (fun r => r.2.1 = ls ∧ r.2.2 = m ∧
        ∃ w, s = .immediate (some w) ∧ lentTo pt ps w = some r.1)
      (evalRefRvalueV2 tys ls m d mu ⟨k, .deref :: ps⟩ vt) := by
    cases ps with
    | nil =>
      unfold evalRefRvalueV2
      refine .locals ht hs ?_
      induction s with
      | dead => exact .error
      | indirect p => exact absurd rfl (hI p)
      | immediate o =>
        refine .ite .error (.ite .error ?_)
        induction o with
        | none => exact .error
        | some w =>
          exact .exc (fun _ => .error) fun _ => .ok ⟨rfl, rfl, w, rfl, rfl⟩
      | _ => exact .ite .error (.ite .error .error)
    | cons p qs =>
      have hN := bool_and_left (bool_and_left hB)
      have hU := bool_not_true_eq_false (bool_and_right (bool_and_left hB))
      have hB := bool_and_right hB
      have hR : isReslice (.deref :: p :: qs)
          ((Trusted.MirSemantics.getElem? tys k).getD .unsupported) = false := by
        rw [ht]
        cases pt with
        | slice t => injection hU
        | _ => induction p <;> rfl
      have hA : Gives (fun r => r.2.2.2.1 = ls ∧ r.2.2.2.2 = m ∧
            ∃ w, s = .immediate (some w) ∧
              lentTo pt (p :: qs) w = some (.ptr r.2.2.1))
          (placeAddrV2 tys ls m true k (.deref :: p :: qs)) := by
        induction hP : projectMemoryLayoutV2 pt (p :: qs) with
        | error e => rw [hP] at hB; injection hB
        | ok x =>
          unfold placeAddrV2
          refine .locals ht hs ?_
          induction s with
          | dead => exact .error
          | indirect p => exact absurd rfl (hI p)
          | immediate o =>
            induction o with
            | none => exact .error
            | some w =>
              cases w with
              | ptr a =>
                refine .ite .error (.optOk hP .error fun lay =>
                  .optEq .error fun i hq => ?_)
                dsimp only
                refine .opt .error fun al => .ite .error
                  (.ok ⟨rfl, rfl, _, rfl, ?_⟩)
                unfold lentTo
                dsimp only
                rw [hP]
                dsimp only
                rw [hq]
              | slicePtr a n =>
                cases pt with
                | slice t => injection hU
                | _ => exact .error
              | _ => exact .error
          | _ => exact .error
      rw [evalRef_general (fun hc => by cases hc) (fun hc => by cases hc)]
      refine .at2 (resolve_noIndex tys ls m (ps := .deref :: p :: qs) hN) ?_
      refine .ite .error (.skip hR (.ite .error
        (.bind hA (fun _ => .error) fun r hr => ?_)))
      exact match r, hr with
      | (leaf, src, r, l, mm), hr => by
        dsimp only
        exact .ite .error (.ite .error (.exc (fun _ => .error) fun _ => .ok hr))
  exact match ref_inv h with
  | .inl h => hG _ h
  | .inr ⟨_, _, hT, _⟩ => by
    rw [ht] at hT
    injection hT with hT
    injection hT

/-- What `okLent` accepts can also be read through a reference that both sides
have. -/
theorem okLent_reads (hc : isCellTy t = true) (h : okLent t ps = true) :
    readsPointee t ps = true := by
  have hU := isUnsized_of_cell hc
  exact match okLent_inv h with
  | .inl hE => by
    subst hE
    unfold readsPointee
    rw [hU]
    cases t with
    | ref mu pt => injection hc
    | _ => rfl
  | .inr ⟨i, f, l, fs, q, hE, hT, hP⟩ => by
    subst hE
    subst hT
    unfold readsPointee
    dsimp only
    rw [hU, hP]
    rfl

/-- The type of an operand. -/
theorem isWordOp_ok (hC : ClsOk cs tys)
    (hR : Rel Rest cs tys tys' ls ls' m m') {op : Operand}
    (hO : okOp cs tys op = true) (hW : isWordOp tys op = true)
    (h : evalOperandToSlotV2 tys ls m op = .ok (t, o, ls₁, m₁)) :
    isWord t = true := by
  have hNil : ∀ {b : Bool} {k : LocalId},
      readPlaceV2 tys ls m b ⟨k, []⟩ = .ok (t, o, ls₁, m₁) →
        Trusted.MirSemantics.getElem? tys k = some t := by
    intro b k h
    induction ht : Trusted.MirSemantics.getElem? tys k with
    | none => unfold readPlaceV2 at h; rw [ht] at h; injection h
    | some t₀ =>
      induction hs : Trusted.MirSemantics.getElem? ls k with
      | none => unfold readPlaceV2 at h; rw [ht, hs] at h; injection h
      | some s =>
        unfold readPlaceV2 at h
        rw [ht, hs] at h
        have hEnd : ∀ {o₁ : Option Val} {l : List LocalSlot} {mm : MemoryState},
            (.ok (t₀, o₁, l, mm) : Except FaultKind
              (MirTy × Option Val × List LocalSlot × MemoryState)) =
                .ok (t, o, ls₁, m₁) → some t₀ = some t := by
          intro o₁ l mm h
          injection h with h
          injection h with h _
          rw [h]
        induction s with
        | dead => injection h
        | immediate o₁ =>
          have h := (ok_check h).2
          induction b with
          | false => exact hEnd h
          | true =>
            induction hS : Trusted.MirSemantics.setElem? ls k
                (liveUninitSlot t₀) with
            | none => dsimp only at h; rw [hS] at h; injection h
            | some l => dsimp only at h; rw [hS] at h; exact hEnd h
        | indirect p =>
          have h := (ok_check h).2
          dsimp only at h
          induction hL : loadIndirectV2 m t₀ p with
          | error e => rw [hL] at h; injection h
          | ok o₁ =>
            rw [hL] at h
            induction b with
            | false => exact hEnd h
            | true =>
              dsimp only at h
              induction hD : deinitIndirectV2 m t₀ p with
              | error e => rw [hD] at h; injection h
              | ok mm => rw [hD] at h; exact hEnd h
        | _ => have h := (ok_check h).2; injection h
  have hPlace : ∀ {pl : Place}, okOp cs tys (.copy pl) = true →
      (match nth tys pl.localId with
        | none => false
        | some t =>
          match pl.projection with
          | [] => isWord t
          | .deref :: ps =>
            match pointee t with
            | some pt =>
              match leafTy pt ps with
              | some t => isWord t
              | none => false
            | none => false
          | _ => false) = true →
      readPlaceV2 tys ls m false pl = .ok (t, o, ls₁, m₁) →
        isWord t = true := by
    intro pl hO hW h
    exact match pl, hO, hW, h with
    | ⟨k, []⟩, hO, hW, h => by
      dsimp only at hW
      rw [nth_eq, hNil h] at hW
      exact hW
    | ⟨k, .deref :: ps⟩, hO, hW, h => by
      dsimp only at hW
      rw [nth_eq] at hW
      induction ht : Trusted.MirSemantics.getElem? tys k with
      | none => rw [ht] at hW; injection hW
      | some t₀ =>
        rw [ht] at hW
        dsimp only at hW
        induction hp : pointee t₀ with
        | none => rw [hp] at hW; injection hW
        | some pt =>
          rw [hp] at hW
          dsimp only at hW
          exact match pointee_inv hp with
          | ⟨mu, hE⟩ => by
            subst hE
            -- The slot of the reference, and that it can be read through.
            have hOk : readsPointee pt ps = true ∧
                ∀ {s p}, Trusted.MirSemantics.getElem? ls k = some s →
                  s ≠ .indirect p := by
              unfold okOp at hO
              dsimp only at hO
              rw [nth_eq, nth_eq, ht] at hO
              induction hc : Trusted.MirSemantics.getElem? cs k with
              | none => rw [hc] at hO; injection hO
              | some c =>
                rw [hc] at hO
                have hI : ∀ {s p},
                    Trusted.MirSemantics.getElem? ls k = some s →
                      s = .indirect p → c = .own := by
                  intro s p hs hE
                  subst hE
                  exact getElem_inj hc (hR.slots.own_of hs)
                induction c with
                | own => injection hO
                | same =>
                  exact ⟨hO, fun hs hE => by injection hI hs hE⟩
                | ref r =>
                  exact match hC.ref hc with
                  | ⟨mu', u, h1, h2, h3⟩ => by
                    have hE := getElem_inj ht h1
                    injection hE with _ hE
                    subst hE
                    exact ⟨okLent_reads (hC.own h3 h2).1 hO,
                      fun hs hE => by injection hI hs hE⟩
                | val =>
                  exact ⟨okLent_reads (hC.val hc ht) hO,
                    fun hs hE => by injection hI hs hE⟩
                | con u =>
                  exact match conRead_inv hO with
                  | ⟨hP, mu', hE⟩ => by
                    injection hP with _ hP
                    subst hP
                    injection hE with _ hE
                    subst hE
                    exact ⟨okLent_reads (hC.con hc).1 rfl,
                      fun hs hE => by injection hI hs hE⟩
            induction hs : Trusted.MirSemantics.getElem? ls k with
            | none => unfold readPlaceV2 at h; rw [ht, hs] at h; injection h
            | some s =>
              have hK := hOk.1
              unfold readsPointee at hK
              have hN := bool_and_left (bool_and_left hK)
              have hU := bool_not_true_eq_false
                (bool_and_right (bool_and_left hK))
              exact match deref_slot ht hs (fun p hE => hOk.2 hs hE) hU hN
                  h with
              | ⟨p, hE⟩ => by
                subst hE
                have hL := (load_inv ht hs hOk.1 h).2.2.1
                rw [hL] at hW
                exact hW
    | ⟨k, .field _ _ :: _⟩, _, hW, _ => by
      dsimp only at hW
      induction ht : nth tys k <;> rw [ht] at hW <;> injection hW
    | ⟨k, .index _ :: _⟩, _, hW, _ => by
      dsimp only at hW
      induction ht : nth tys k <;> rw [ht] at hW <;> injection hW
    | ⟨k, .constantIndex _ _ _ :: _⟩, _, hW, _ => by
      dsimp only at hW
      induction ht : nth tys k <;> rw [ht] at hW <;> injection hW
    | ⟨k, .subslice _ _ _ :: _⟩, _, hW, _ => by
      dsimp only at hW
      induction ht : nth tys k <;> rw [ht] at hW <;> injection hW
    | ⟨k, .downcast _ :: _⟩, _, hW, _ => by
      dsimp only at hW
      induction ht : nth tys k <;> rw [ht] at hW <;> injection hW
    | ⟨k, .unsupported :: _⟩, _, hW, _ => by
      dsimp only at hW
      induction ht : nth tys k <;> rw [ht] at hW <;> injection hW
  induction op with
  | constant c =>
    have hT := const_ty tys ls m (c := c) hO h
    rw [hT]
    exact hW
  | copy pl => exact hPlace hO hW h
  | move pl =>
    exact match pl, hO, hW, h with
    | ⟨_, _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, []⟩, _, hW, h => by
      have hT := hNil (b := true) (k := k) h
      unfold isWordOp at hW
      dsimp only at hW
      rw [nth_eq, hT] at hW
      exact hW

/-- What an operator on integers or booleans did. -/
theorem binary_inv {op : BinOp} (hop : op ≠ .offset) {a b : Operand}
    (hA : ∀ {t o l mm}, evalOperandToSlotV2 tys ls m a = .ok (t, o, l, mm) →
      isWord t = true)
    (h : evalRvalueV2 tys ls m d (.binaryOp op a b) vt = .ok (v, ls₁, m₁)) :
    ∃ x l mm y, evalPrimitiveOperandV2 tys ls m a = .ok (x, l, mm) ∧
      evalPrimitiveOperandV2 tys l mm b = .ok (y, ls₁, m₁) ∧
      evalBinOp op x y = .ok v := by
  rw [evalRvalue_binary hop] at h
  induction hP : evalPrimitiveOperandV2 tys ls m a with
  | ok q =>
    exact match q, hP with
    | (x, l, mm), hP => by
      rw [hP] at h
      dsimp only at h
      induction hB : evalPrimitiveOperandV2 tys l mm b with
      | error e => rw [hB] at h; injection h
      | ok q =>
        exact match q, hB with
        | (y, l', mm'), hB => by
          rw [hB] at h
          dsimp only at h
          induction hE : evalBinOp op x y with
          | error e => rw [hE] at h; injection h
          | ok r =>
            rw [hE] at h
            injection h with h
            injection h with h1 h
            injection h with h2 h3
            subst h1
            subst h2
            subst h3
            exact ⟨x, l, mm, y, rfl, hB, hE⟩
  | error e =>
    refine False.elim ?_
    rw [hP] at h
    induction e with
    | undefined => injection h
    | unsupported =>
      induction hO : evalOperandToSlotV2 tys ls m a with
      | error e =>
        exact match floatBin_error (op := op) (b := b) (d := d) hO,
            fnPtrBin_error (op := op) (b := b) (d := d) hO with
        | ⟨k1, h1⟩, ⟨k2, h2⟩ => by
          dsimp only at h
          rw [h1, h2] at h
          induction k1 <;> injection h
      | ok q =>
        exact match q, hO with
        | (t, o, l, mm), hO => by
          unfold evalPrimitiveOperandV2 at hP
          rw [hO] at hP
          dsimp only at hP
          rw [(word_prim (hA hO)).1] at hP
          cases o <;> cases hP

theorem use_inv {op : Operand}
    (h : evalRvalueV2 tys ls m d (.use op) vt = .ok (v, ls₁, m₁) ∨
      evalRvalueV2 tys ls m d (.useRetag op) vt = .ok (v, ls₁, m₁)) :
    ∃ t, evalOperandToSlotV2 tys ls m op = .ok (t, some v, ls₁, m₁) := by
  induction hE : evalOperandToSlotV2 tys ls m op with
  | error e =>
    induction h with
    | inl h => unfold evalRvalueV2 at h; dsimp only at h; rw [hE] at h; cases h
    | inr h => unfold evalRvalueV2 at h; dsimp only at h; rw [hE] at h; cases h
  | ok q =>
    exact match q, hE with
    | (t, o, l, mm), hE => by
      have hEnd : ∀ {w : Val}, (.ok (w, l, mm) : Except FaultKind
          (Val × List LocalSlot × MemoryState)) = .ok (v, ls₁, m₁) →
          o = some w → ∃ t', Except.ok (t, o, l, mm) =
            (.ok (t', some v, ls₁, m₁) : Except FaultKind
              (MirTy × Option Val × List LocalSlot × MemoryState)) := by
        intro w h ho
        injection h with h
        injection h with h1 h
        injection h with h2 h3
        rw [ho, h1, h2, h3]
        exact ⟨t, rfl⟩
      induction h with
      | inl h =>
        unfold evalRvalueV2 at h
        dsimp only at h
        rw [hE] at h
        have h := (ok_check h).2
        induction o with
        | none => injection h
        | some w => exact hEnd h rfl
      | inr h =>
        unfold evalRvalueV2 at h
        dsimp only at h
        rw [hE] at h
        have h := (ok_check h).2
        induction o with
        | none => injection h
        | some w => exact hEnd (ok_check h).2 rfl

/-- Both sides copy an entry of an array that is the value of a local. -/
theorem entry_same (hR : Rel Rest cs tys tys' ls ls' m m') {op : Operand}
    (hO : isEntry cs op = true) {t₁ t₂ : MirTy}
    (h : evalOperandToSlotV2 tys ls m op = .ok (t₁, some v, ls₁, m₁))
    (h' : evalOperandToSlotV2 tys' ls' m' (genOp cs op) =
      .ok (t₂, some v', ls₁', m₁')) :
    v' = v ∧ m₁ = m ∧ m₁' = m' ∧ Rel Rest cs tys tys' ls₁ ls₁' m m' := by
  exact match op, hO, h, h' with
  | .move _, hO, _, _ => nomatch hO
  | .constant _, hO, _, _ => nomatch hO
  | .copy ⟨_, []⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .index _ :: _ :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .deref :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .field _ _ :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .constantIndex _ _ _ :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .subslice _ _ _ :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .downcast _ :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨_, .unsupported :: _⟩, hO, _, _ => nomatch hO
  | .copy ⟨k, [.index j]⟩, hO, h, h' => by
    have hO : (isSame cs k && isSame cs j) = true := hO
    exact match hR.same (isSame_eq (bool_and_left hO)),
        hR.same (isSame_eq (bool_and_right hO)) with
    | ⟨u, s, h1, h2, h3, h4, h5⟩, ⟨w, r, g1, g2, g3, g4, g5⟩ => by
      have h : readPlaceV2 tys ls m false ⟨k, [.index j]⟩ = _ := h
      have h' : readPlaceV2 tys' ls' m' false ⟨k, [.index j]⟩ = _ := h'
      have hI : readIndexLocalV2 tys' ls' m' j = readIndexLocalV2 tys ls m j :=
        by
          unfold readIndexLocalV2
          rw [g1, g2, g3, g4]
          induction r with
          | indirect p => exact absurd rfl (g5 p)
          | immediate o =>
            cases w with
            | int w s =>
              induction w <;> induction s <;> first
                | rfl
                | induction o with
                  | none => rfl
                  | some v => cases v <;> rfl
            | _ => rfl
          | _ =>
            cases w with
            | int w s => induction w <;> induction s <;> rfl
            | _ => rfl
      have hP : resolveIndexProjsV2 tys' ls' m' [.index j] =
          resolveIndexProjsV2 tys ls m [.index j] := by
        unfold resolveIndexProjsV2
        rw [hI]
        rfl
      unfold readPlaceV2 at h h'
      rw [h1, h3] at h
      rw [h2, h4] at h'
      induction s with
      | dead => injection h
      | indirect p => exact absurd rfl (h5 p)
      | immediate o =>
        dsimp only at h h'
        rw [hP] at h'
        induction hX : resolveIndexProjsV2 tys ls m [.index j] with
        | error e => rw [hX] at h; injection h
        | ok ps =>
          rw [hX] at h h'
          induction o with
          | none => injection h
          | some x =>
            dsimp only at h h'
            have hEnd : ∀ {q : MirTy × Option Val} {a b : MirTy},
                (Except.ok (ε := FaultKind) (q.1, q.2, ls, m) =
                  .ok (a, some v, ls₁, m₁)) →
                (Except.ok (ε := FaultKind) (q.1, q.2, ls', m') =
                  .ok (b, some v', ls₁', m₁')) →
                v' = v ∧ m₁ = m ∧ m₁' = m' ∧
                  Rel Rest cs tys tys' ls₁ ls₁' m m' := by
              intro q _ _ h h'
              injection h with h
              injection h with _ h
              injection h with e1 h
              injection h with e2 e3
              injection h' with h'
              injection h' with _ h'
              injection h' with f1 h'
              injection h' with f2 f3
              rw [e1] at f1
              injection f1 with f1
              subst e2
              subst f2
              exact ⟨f1.symm, e3.symm, f3.symm, hR⟩
            induction hY : projectValFieldV2 u x ps with
            | error e =>
              rw [hY] at h h'
              dsimp only at h h'
              induction hZ : readUnionPartV2 u x ps e with
              | error _ => rw [hZ] at h; injection h
              | ok q => rw [hZ] at h h'; exact hEnd (q := q) h h'
            | ok q => rw [hY] at h h'; exact hEnd (q := (q.1, some q.2)) h h'
      | _ =>
        dsimp only at h
        induction hX : resolveIndexProjsV2 tys ls m [.index j] with
        | error e => rw [hX] at h; injection h
        | ok ps => rw [hX] at h; injection h

/-- A right-hand side and `genRv` of it have the same value. -/
theorem rvalue_sim (hC : ClsOk cs tys) (hR : Rel Rest cs tys tys' ls ls' m m')
    {rv : Rvalue} (hO : okRv cs tys d rv = true)
    (h : evalRvalueV2 tys ls m d rv vt = .ok (v, ls₁, m₁))
    (h' : evalRvalueV2 tys' ls' m' d (genRv cs rv) vt = .ok (v', ls₁', m₁')) :
    v' = v ∧ m₁ = m ∧ m₁' = m' ∧ Rel Rest cs tys tys' ls₁ ls₁' m m' := by
  have hUse : ∀ {op : Operand}, okOp cs tys op = true →
      (∃ t, evalOperandToSlotV2 tys ls m op = .ok (t, some v, ls₁, m₁)) →
      (∃ t, evalOperandToSlotV2 tys' ls' m' (genOp cs op) =
        .ok (t, some v', ls₁', m₁')) →
      v' = v ∧ m₁ = m ∧ m₁' = m' ∧ Rel Rest cs tys tys' ls₁ ls₁' m m' := by
    intro op hO h h'
    exact match h, h' with
    | ⟨t, h⟩, ⟨t', h'⟩ => by
      have hS := op_sim hC hR hO h h'
      have hV := hS.2.1 _ rfl
      injection hV with hV
      exact ⟨hV.symm, hS.2.2⟩
  have hGen : ∀ {x}, rnRvalue (sameRen cs tys) d rv = some x →
      (stableRvalue (sameRen cs tys) rv && x.2.all (isSame cs)) = true →
      genRv cs rv = rv →
      v' = v ∧ m₁ = m ∧ m₁' = m' ∧ Rel Rest cs tys tys' ls₁ ls₁' m m' := by
    intro x hx hS hG
    rw [hG] at h'
    exact match x, hx, hS with
    | (rv', js), hx, hS => by
      have h1 := rvalue_rn hR.sees.1 hx (m' := m') (.inr (bool_and_left hS)) h
      have h2 := rvalue_rn hR.sees.2 hx (m' := m') (.inl rfl) h'
      have hE := h1.2.2.symm.trans h2.2.2
      injection hE with hE
      injection hE with hE _
      exact ⟨hE.symm, h1.1, h2.1, hR.moved (bool_and_right hS) h1.2.1 h2.2.1⟩
  have hRest : okRen cs tys d rv = true → genRv cs rv = rv →
      v' = v ∧ m₁ = m ∧ m₁' = m' ∧ Rel Rest cs tys tys' ls₁ ls₁' m m' := by
    intro hO hG
    unfold okRen at hO
    induction hx : rnRvalue (sameRen cs tys) d rv with
    | none => rw [hx] at hO; injection hO
    | some x => rw [hx] at hO; exact hGen hx hO hG
  induction rv with
  | use op =>
    have hO : (okOp cs tys op || isEntry cs op) = true := hO
    induction hU : okOp cs tys op with
    | true => exact hUse hU (use_inv (.inl h)) (use_inv (.inl h'))
    | false =>
      rw [hU] at hO
      exact match use_inv (.inl h), use_inv (.inl h') with
      | ⟨_, h⟩, ⟨_, h'⟩ => entry_same hR hO h h'
  | useRetag op =>
    have hO : (okOp cs tys op || isEntry cs op) = true := hO
    induction hU : okOp cs tys op with
    | true => exact hUse hU (use_inv (.inr h)) (use_inv (.inr h'))
    | false =>
      rw [hU] at hO
      exact match use_inv (.inr h), use_inv (.inr h') with
      | ⟨_, h⟩, ⟨_, h'⟩ => entry_same hR hO h h'
  | binaryOp op a b =>
    have hO : (!isOffset op && (isWordOp tys a &&
      (okOp cs tys a && okOp cs tys b))) = true := hO
    have hop := isOffset_ne (bool_not_true_eq_false (bool_and_left hO))
    have hO := bool_and_right hO
    have hOa := bool_and_left (bool_and_right hO)
    have hOb := bool_and_right (bool_and_right hO)
    have hWa := fun {t o l mm} =>
      isWordOp_ok (t := t) (o := o) (ls₁ := l) (m₁ := mm) hC hR hOa
        (bool_and_left hO)
    exact match binary_inv hop hWa h with
    | ⟨x, l, mm, y, h1, h2, h3⟩ => by
      exact match prim_inv h1, prim_inv h2 with
      | ⟨t, g1⟩, ⟨u, g2⟩ => by
        have hWb : ∀ {t' o l mm}, evalOperandToSlotV2 tys' ls' m' (genOp cs a) =
            .ok (t', o, l, mm) → isWord t' = true := by
          intro t' o l mm hE
          rw [(op_sim hC hR hOa g1 hE).1]
          exact hWa g1
        exact match binary_inv hop hWb h' with
        | ⟨x', l', mm', y', h1', h2', h3'⟩ => by
          exact match prim_inv h1', prim_inv h2' with
          | ⟨t', g1'⟩, ⟨u', g2'⟩ => by
            have hS := op_sim hC hR hOa g1 g1'
            have hE := hS.2.1 _ rfl
            injection hE with hE
            subst hE
            have hE := hS.2.2.1
            subst hE
            have hE := hS.2.2.2.1
            subst hE
            have hS := op_sim hC hS.2.2.2.2 hOb g2 g2'
            have hE := hS.2.1 _ rfl
            injection hE with hE
            subst hE
            rw [h3] at h3'
            injection h3' with h3'
            exact ⟨h3'.symm, hS.2.2⟩
  | ref mu pl =>
    exact match pl, hO, h, h' with
    | ⟨k, .deref :: ps⟩, hO, h, h' => by
      have hO : (isSame cs k && match nth tys k with
        | some t =>
          match pointee t with
          | some pt => borrowOk pt ps
          | none => false
        | none => false) = true := hO
      exact match hR.same (isSame_eq (bool_and_left hO)) with
      | ⟨t, s, h1, h2, h3, h4, h5⟩ => by
        have hB := bool_and_right hO
        rw [nth_eq, h1] at hB
        dsimp only at hB
        induction hp : pointee t with
        | none => rw [hp] at hB; injection hB
        | some pt =>
          rw [hp] at hB
          exact match pointee_inv hp with
          | ⟨sm, hE⟩ => by
            subst hE
            exact match ref_value h1 h3 h5 hB h, ref_value h2 h4 h5 hB h' with
            | ⟨e1, e2, w, e3, e4⟩, ⟨g1, g2, w', g3, g4⟩ => by
              subst e3
              injection g3 with g3
              injection g3 with g3
              subst g3
              rw [e4] at g4
              injection g4 with g4
              rw [e1, g1]
              exact ⟨g4.symm, e2, g2, hR⟩
    | ⟨k, []⟩, hO, _, _ => by injection hO
    | ⟨k, .field _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, .index _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, .constantIndex _ _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, .subslice _ _ _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, .downcast _ :: _⟩, hO, _, _ => by injection hO
    | ⟨k, .unsupported :: _⟩, hO, _, _ => by injection hO
  | _ => exact hRest hO rfl

end

end Anneal.EquivV2.Direct
