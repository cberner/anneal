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
public import Anneal.EquivV2.Effect
public import Anneal.EquivV2.Silent
public import Anneal.EquivV2.Store
public import Anneal.EquivV2.Alloc

public section

/-!
# Statements that change memory (`Anneal.EquivV2.Prepare`)

`prepStmt` finds the effect of a statement. If the statements of both bodies
have the same effect, then they leave the same memory.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- One side of an effect: the table with the values that the effect uses, the
effect, and the table and the locals after it. `post i es` is given the entry
`i` of the new value and the table after the effect. -/
structure Prep where
  es : List Entry
  eff : Eff
  post : Nat → List Entry → Option (List Entry × List Loc)

/-- The side that prepared `P` ends with the memory `m'` and the locals
`ls'`. -/
@[expose] def Prep.Ok (vt : List VTableDesc) (tys : List MirTy)
    (m : MemoryState) (es : List Entry) (ρ : List LocalSlot) (P : Prep)
    (m' : MemoryState) (ls' : List LocalSlot) : Prop :=
  ∃ ρ₁ s, TableOk vt m P.es ρ₁ ∧ Grows (tysOf es) (tysOf P.es) ∧ Grows ρ ρ₁ ∧
    (∀ (τ' : List MirTy) (ρ' : List LocalSlot), Grows (tysOf P.es) τ' →
      Grows ρ₁ ρ' → P.eff.run vt m τ' ρ' = some (m', s)) ∧
    ∀ {i : Nat} {es₃ es₄ : List Entry} {ρ₃ : List LocalSlot} {σ₄ : List Loc},
      TableOk vt m' es₃ ρ₃ → Grows (tysOf P.es) (tysOf es₃) → Grows ρ₁ ρ₃ →
      (∀ {t : MirTy} {b : Bool}, P.eff.made = some (t, b) →
        Trusted.MirSemantics.getElem? (tysOf es₃) i = some t ∧
          Trusted.MirSemantics.getElem? ρ₃ i = s) →
      P.post i es₃ = some (es₄, σ₄) →
      ∃ ρ₄, Next vt m' tys es₃ ρ₃ es₄ σ₄ ls' ρ₄

/-- The effect of a write to memory. -/
@[expose] noncomputable def prepStore (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (dst : Place) (rv : Rvalue) : Option Prep :=
  match placeStaticTyV2 tys dst, rnPlace (renOf es σ) dst with
  | some d, some dst' =>
    match rnRvalue (renOf es σ) d rv with
    | some (rv', js) =>
      match isIn dst.localId js with
      | true => none
      | false =>
        let r := valueEntry es d rv' (stableRvalue (renOf es σ) rv)
        some ⟨r.1, .store dst' d r.2, fun _ es₃ => some (es₃, takeOut js σ)⟩
    | none => none
  | _, _ => none

/-- The entry of a local that is not in memory, if it holds a value. -/
@[expose] noncomputable def openEntry (es : List Entry) :
    Loc → Option (Option Nat)
  | .uninit => some none
  | .at n =>
    match nth es n with
    | some e =>
      match e.mem with
      | false => some (some n)
      | true => none
    | none => none
  | _ => none

/-- The effect of assigning a reference to the constant `c` to the local `x`. -/
@[expose] noncomputable def prepConst (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (x : LocalId) (c : ConstOperand) : Option Prep :=
  match nth tys x,
      nth σ x with
  | some d, some l =>
    match refConstOk c && isOpen es l with
    | true => some ⟨es, .alloc d c, fun i es₃ => some (es₃, putAt x (.at i) σ)⟩
    | false => none
  | _, _ => none

/-- The effect of assigning the first borrow of a local to the local `x`. -/
@[expose] noncomputable def prepBorrow (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (x : LocalId) (mu : Mutability) (pl : Place) :
    Option Prep :=
  match nth tys pl.localId,
      nth σ pl.localId,
      nth σ x with
  | some t, some l, some lx =>
    match (!viaPointer pl.projection && noIndex pl.projection) &&
        (isOpen es lx && !Nat.beq x pl.localId), openEntry es l with
    | true, some n => some ⟨es, .promote t n, fun i es₃ =>
        silentAssign tys es₃ (putAt pl.localId (.at i) σ) x (.ref mu pl)⟩
    | _, _ => none
  | _, _, _ => none

/-- The effect of an assignment to the local `x`, which is not in memory. -/
@[expose] noncomputable def prepMake (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (x : LocalId) : Rvalue → Option Prep
  | .use (.constant c) => prepConst tys es σ x c
  | .useRetag (.constant c) => prepConst tys es σ x c
  | .ref mu pl => prepBorrow tys es σ x mu pl
  | _ => none

/-- The effect of a statement that changes memory. -/
@[expose] noncomputable def prepStmt (tys : List MirTy) (es : List Entry)
    (σ : List Loc) : StatementKind → Option Prep
  | .storageDead k =>
    match entryOf es σ k with
    | some (n, e) =>
      match e.mem with
      | true => some ⟨es, .dealloc n, fun _ es₃ => some (es₃, putAt k .dead σ)⟩
      | false => none
    | none => none
  | .storageLive k =>
    match nth tys k, entryOf es σ k with
    | some ty, some (n, e) =>
      match e.mem with
      | true => some ⟨es, .dealloc n, fun _ es₃ =>
          match startLoc es₃ ty with
          | some (es₄, l) => some (es₄, putAt k l σ)
          | none => none⟩
      | false => none
    | _, _ => none
  | .assign dst rv =>
    match viaPointer dst.projection || (renOf es σ).mem dst.localId with
    | true => prepStore tys es σ dst rv
    | false =>
      match dst.projection with
      | [] => prepMake tys es σ dst.localId rv
      | _ => none
  | _ => none

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot} {body : Body} {frame : FrameState} {σ : List Loc}
  {P : Prep} {s' : State}

theorem prepDead_ok (cm : CallerMemory) (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ) {k : LocalId}
    (hp : prepStmt body.locals es σ (.storageDead k) = some P)
    (he : evalStatementV2 body frame m cm (.storageDead k) = .step s') :
    ∃ m' ls', s' = stepped frame cm ls' m' ∧
      P.Ok vt body.locals m es ρ m' ls' := by
  unfold prepStmt at hp
  dsimp only at hp
  induction hk : entryOf es σ k with
  | none => rw [hk] at hp; injection hp
  | some q =>
    exact match q, hk with
    | (n, e), hk => by
      rw [hk] at hp
      dsimp only at hp
      induction hM : e.mem with
      | false => rw [hM] at hp; injection hp
      | true =>
        rw [hM] at hp
        injection hp with hp
        subst hp
        exact match h.entry hT hk with
        | ⟨s, _, h2, h3, _⟩ => by
          unfold evalStatementV2 at he
          dsimp only at he
          induction hz : Nat.beq k 0 with
          | true => rw [hz] at he; injection he
          | false =>
            rw [hz, h2] at he
            dsimp only at he
            induction hSet : Trusted.MirSemantics.setElem? frame.locals k .dead with
            | none => rw [hSet] at he; injection he
            | some ls1 =>
              rw [hSet] at he
              dsimp only at he
              induction hD : deallocateLocal m s with
              | error x => rw [hD] at he; injection he
              | ok m1 =>
                rw [hD] at he
                injection he with he
                refine ⟨m1, ls1, he.symm, ρ, none, hT, Grows.refl _,
                  Grows.refl _, fun τ' ρ' _ hρ => ?_,
                  fun {i es₃ es₄ ρ₃ σ₄} hT3 hτ hρ _ hPost => ?_⟩
                · unfold Eff.run
                  dsimp only
                  rw [hρ h3]
                  dsimp only
                  rw [hD]
                · injection hPost with hPost
                  injection hPost with h4 h5
                  subst h4
                  subst h5
                  exact ⟨ρ₃, hT3, (h.grow hτ hρ).put hSet
                    (AutoV2.setElem?_some hSet).1, Grows.refl _, Grows.refl _⟩

theorem prepLive_ok (cm : CallerMemory) (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ) {k : LocalId}
    (hp : prepStmt body.locals es σ (.storageLive k) = some P)
    (he : evalStatementV2 body frame m cm (.storageLive k) = .step s') :
    ∃ m' ls', s' = stepped frame cm ls' m' ∧
      P.Ok vt body.locals m es ρ m' ls' := by
  unfold prepStmt at hp
  dsimp only at hp
  induction hty : Trusted.MirSemantics.getElem? body.locals k with
  | none => rw [nth_eq, hty] at hp; injection hp
  | some ty =>
    induction hk : entryOf es σ k with
    | none => rw [nth_eq, hty, hk] at hp; injection hp
    | some q =>
      exact match q, hk with
      | (n, e), hk => by
        rw [nth_eq, hty, hk] at hp
        dsimp only at hp
        induction hM : e.mem with
        | false => rw [hM] at hp; injection hp
        | true =>
          rw [hM] at hp
          injection hp with hp
          subst hp
          exact match h.entry hT hk with
          | ⟨s, _, h2, h3, _⟩ => by
            unfold evalStatementV2 at he
            dsimp only at he
            rw [hty, h2] at he
            dsimp only at he
            induction hSet : Trusted.MirSemantics.setElem? frame.locals k
                (liveUninitSlot ty) with
            | none => rw [hSet] at he; injection he
            | some ls1 =>
              rw [hSet] at he
              dsimp only at he
              induction hD : deallocateLocal m s with
              | error x => rw [hD] at he; injection he
              | ok m1 =>
                rw [hD] at he
                injection he with he
                refine ⟨m1, ls1, he.symm, ρ, none, hT, Grows.refl _,
                  Grows.refl _, fun τ' ρ' _ hρ => ?_,
                  fun {i es₃ es₄ ρ₃ σ₄} hT3 hτ hρ _ hPost => ?_⟩
                · unfold Eff.run
                  dsimp only
                  rw [hρ h3]
                  dsimp only
                  rw [hD]
                · dsimp only at hPost
                  induction hq : startLoc es₃ ty with
                  | none => rw [hq] at hPost; injection hPost
                  | some q =>
                    exact match q, hq with
                    | (es5, l), hq => by
                      rw [hq] at hPost
                      injection hPost with hPost
                      injection hPost with h4 h5
                      subst h4
                      subst h5
                      exact match startLoc_ok (tys := body.locals) hT3 hq with
                      | ⟨ρ', h6, h7, h8, h9⟩ =>
                        ⟨ρ', h6, ((h.grow hτ hρ).grow h7 h8).put hSet
                          (h9 hty (AutoV2.setElem?_some hSet).1), h7, h8⟩

theorem write_check {ls ls' : List LocalSlot} {m' : MemoryState}
    {dest : PlaceDestV2} {d : MirTy} {v : Val}
    (h : writePlaceDestV2 ls m dest d v = .ok (ls', m')) :
    checkValV2 v d = true := by
  unfold writePlaceDestV2 at h
  induction hv : checkValV2 v d with
  | true => rfl
  | false => rw [hv] at h; injection h

/-- A write to a local that has an address. -/
theorem write_local {ls ls' : List LocalSlot} {m' : MemoryState} {k : LocalId}
    {mp : MemPlace} {d : MirTy} {v : Val}
    (hs : Trusted.MirSemantics.getElem? ls k = some (.indirect mp))
    (h : writePlaceDestV2 ls m (.local k) d v = .ok (ls', m')) :
    ls' = ls ∧ ∀ {ρ : List LocalSlot} {n : LocalId},
      Trusted.MirSemantics.getElem? ρ n = some (.indirect mp) →
      writePlaceDestV2 ρ m (.local n) d v = .ok (ρ, m') := by
  have hv := write_check h
  have hE : ∀ {ρ : List LocalSlot} {n : LocalId},
      Trusted.MirSemantics.getElem? ρ n = some (.indirect mp) →
      writePlaceDestV2 ρ m (.local n) d v =
        match storeIndirectV2 m d mp v with
        | .ok mem1 => .ok (ρ, mem1)
        | .error k => .error k := by
    intro ρ n hn
    unfold writePlaceDestV2
    rw [hv]
    dsimp only
    rw [hn]
    rfl
  rw [hE hs] at h
  induction hS : storeIndirectV2 m d mp v with
  | error e => rw [hS] at h; injection h
  | ok m1 =>
    rw [hS] at h
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    refine ⟨rfl, fun hn => ?_⟩
    rw [hE hn, hS]

theorem prepStore_ok (cm : CallerMemory) (hV : body.vtables = vt)
    (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ) {dst : Place}
    {rv : Rvalue}
    (hB : (viaPointer dst.projection || (renOf es σ).mem dst.localId) = true)
    (hp : prepStore body.locals es σ dst rv = some P)
    (he : evalStatementV2 body frame m cm (.assign dst rv) = .step s') :
    ∃ m' ls', s' = stepped frame cm ls' m' ∧
      P.Ok vt body.locals m es ρ m' ls' := by
  unfold prepStore at hp
  exact match assign_inv hV he with
  | ⟨d, dest, v, ls1, m1, ls2, m2, h1, h2, h3, h4, h5⟩ => by
    rw [h1] at hp
    induction hD : rnPlace (renOf es σ) dst with
    | none => rw [hD] at hp; injection hp
    | some dst' =>
      rw [hD] at hp
      dsimp only at hp
      induction hr : rnRvalue (renOf es σ) d rv with
      | none => rw [hr] at hp; injection hp
      | some q =>
        exact match q, hr with
        | (rv', js), hr => by
          rw [hr] at hp
          dsimp only at hp
          induction hJ : isIn dst.localId js with
          | true => rw [hJ] at hp; injection hp
          | false =>
            rw [hJ] at hp
            injection hp with hp
            subst hp
            have hVal := silent_value hT h hr h3
            have hMoved := (rvalue_rn (h.sees hT (Grows.refl _) (Grows.refl _))
              hr (.inl rfl) h3).2.1
            have hmm := hVal.1
            subst hmm
            exact match valueEntry_ok hT hVal.2.2 (write_check h4),
                rnPlace_inv hD with
            | ⟨ρ₁, hA⟩, ⟨n, qs, h6, h7, h8⟩ => by
              subst h6
              have hDest := fun (τ' : List MirTy) (ρ' : List LocalSlot)
                  (hτ : Grows (tysOf es) τ') (hρ : Grows ρ ρ') =>
                dest_rn (d := d) (dest := dest) (h.sees hT hτ hρ) h7 h8 hB h2
              have hWrite : ls2 = ls1 ∧ ∀ (τ' : List MirTy)
                  (ρ' : List LocalSlot), Grows (tysOf es) τ' → Grows ρ ρ' →
                  ∃ dest', resolvePlaceDestV2 τ' ρ' m1 ⟨n, qs⟩ d = .ok dest' ∧
                    writePlaceDestV2 ρ' m1 dest' d v = .ok (ρ', m2) := by
                exact match hDest _ _ (Grows.refl _) (Grows.refl _) with
                | .inl ⟨h9, h10, h11⟩ => by
                  subst h10
                  subst h11
                  have hMem : (renOf es σ).mem dst.localId = true := by
                    rw [h9] at hB
                    exact hB
                  exact match (h.sees hT (Grows.refl _) (Grows.refl _)).mem
                      hMem with
                  | ⟨mp, hmp⟩ => by
                    have hw := write_local ((hMoved.same hJ).trans hmp) h4
                    refine ⟨hw.1, fun τ' ρ' hτ hρ => ⟨.local n, rfl, ?_⟩⟩
                    exact hw.2 ((h.sees hT hτ hρ).slot h7 hmp)
                | .inr ⟨h9, _⟩ => by
                  have hSelf := write_relist ls1 ls1 m1 h9 d v
                  rw [h4] at hSelf
                  injection hSelf with hSelf
                  injection hSelf with hSelf _
                  refine ⟨hSelf, fun τ' ρ' hτ hρ => ⟨dest, ?_, ?_⟩⟩
                  · exact match hDest τ' ρ' hτ hρ with
                    | .inl ⟨_, _, h11⟩ => by subst h11; injection h9
                    | .inr ⟨_, h11⟩ => h11
                  · rw [write_relist ls1 ρ' m1 h9 d v, h4]
                    rfl
              have hls := hWrite.1
              subst hls
              refine ⟨m2, _, h5, ρ₁, none, hA.ok, hA.tys, hA.slots,
                fun τ' ρ' hτ hρ => ?_,
                fun {i es₃ es₄ ρ₃ σ₄} hT3 hτ hρ _ hPost => ?_⟩
              · exact match hWrite.2 τ' ρ' (Grows.trans hA.tys hτ)
                    (Grows.trans hA.slots hρ) with
                | ⟨dest', h9, h10⟩ => by
                  unfold Eff.run
                  dsimp only
                  rw [hρ hA.slot]
                  dsimp only
                  rw [h9]
                  dsimp only
                  rw [h10]
              · injection hPost with hPost
                injection hPost with h9 h10
                subst h9
                subst h10
                exact ⟨ρ₃, hT3, hVal.2.1.grow (Grows.trans hA.tys hτ)
                  (Grows.trans hA.slots hρ), Grows.refl _, Grows.refl _⟩

/-- The value of a reference to a constant. -/
theorem const_value {tys : List MirTy} {ls ls1 : List LocalSlot}
    {m1 : MemoryState} {c : ConstOperand} (hc : refConstOk c = true) {d : MirTy}
    {v : Val} {rv : Rvalue}
    (hrv : rv = .use (.constant c) ∨ rv = .useRetag (.constant c))
    (he : evalRvalueV2 tys ls m d rv vt = .ok (v, ls1, m1)) :
    ls1 = ls ∧ ∃ t l, evalOperandToSlotV2 [] [] m (.constant c) =
      .ok (t, some v, l, m1) := by
  have hR := rodata_relist hc tys [] ls [] m
  have hSelf := rodata_relist hc tys tys ls ls m
  induction hE : evalOperandToSlotV2 tys ls m (.constant c) with
  | error k =>
    induction hrv with
    | inl hrv =>
      subst hrv; unfold evalRvalueV2 at he; dsimp only at he
      rw [hE] at he; injection he
    | inr hrv =>
      subst hrv; unfold evalRvalueV2 at he; dsimp only at he
      rw [hE] at he; injection he
  | ok q =>
    exact match q, hE with
    | (t, o, l, mm), hE => by
      rw [hE] at hR
      rw [hE] at hSelf
      injection hSelf with hSelf
      injection hSelf with _ hSelf
      injection hSelf with _ hSelf
      injection hSelf with hl _
      subst hl
      have hLeaf : ∀ {w : Val}, o = some w →
          (.ok (w, l, mm) : ValRes) = .ok (v, ls1, m1) →
          ls1 = l ∧ ∃ t l, evalOperandToSlotV2 [] [] m (.constant c) =
            .ok (t, some v, l, m1) := by
        intro w ho h
        injection h with h
        injection h with h1 h2
        injection h2 with h2 h3
        subst h1
        subst h2
        subst h3
        subst ho
        exact ⟨rfl, t, [], hR⟩
      induction hrv with
      | inl hrv =>
        subst hrv
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hE] at he
        dsimp only at he
        induction hB : !MirTy.beq t d with
        | true => rw [hB] at he; injection he
        | false =>
          rw [hB] at he
          induction o with
          | none => injection he
          | some w => exact hLeaf rfl he
      | inr hrv =>
        subst hrv
        unfold evalRvalueV2 at he
        dsimp only at he
        rw [hE] at he
        dsimp only at he
        induction hB : !MirTy.beq t d with
        | true => rw [hB] at he; injection he
        | false =>
          rw [hB] at he
          induction o with
          | none => injection he
          | some w =>
            dsimp only at he
            induction hV : !(if !tyHasDynV2 t then refsValidInMem mm t w
                else refsValidInMemWithVTables vt mm t w) with
            | true => rw [hV] at he; injection he
            | false => rw [hV] at he; exact hLeaf rfl he

theorem prepConst_ok (cm : CallerMemory) (hV : body.vtables = vt)
    (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ) {x : LocalId}
    {c : ConstOperand} {rv : Rvalue}
    (hrv : rv = .use (.constant c) ∨ rv = .useRetag (.constant c))
    (hp : prepConst body.locals es σ x c = some P)
    (he : evalStatementV2 body frame m cm (.assign ⟨x, []⟩ rv) = .step s') :
    ∃ m' ls', s' = stepped frame cm ls' m' ∧
      P.Ok vt body.locals m es ρ m' ls' := by
  unfold prepConst at hp
  exact match assign_inv hV he with
  | ⟨d, dest, v, ls1, m1, ls2, m2, h1, h2, h3, h4, h5⟩ => by
    rw [static_local] at h1
    injection h2 with h2
    subst h2
    rw [nth_eq, h1] at hp
    induction hl : Trusted.MirSemantics.getElem? σ x with
    | none => rw [nth_eq, hl] at hp; injection hp
    | some l =>
      rw [nth_eq, hl] at hp
      dsimp only at hp
      induction hc : refConstOk c && isOpen es l with
      | false => rw [hc] at hp; injection hp
      | true =>
        rw [hc] at hp
        injection hp with hp
        subst hp
        have hVal := const_value (bool_and_left hc) hrv h3
        have hls := hVal.1
        subst hls
        exact match hVal.2, isOpen_ok hT h hl (bool_and_right hc) with
        | ⟨t, l', hE⟩, ⟨o, ho⟩ => by
          have hw := write_open ho h4
          have hmm := hw.1
          subst hmm
          refine ⟨m2, ls2, h5, ρ, some (.immediate (some v)), hT,
            Grows.refl _, Grows.refl _, fun τ' ρ' _ _ => ?_,
            fun {i es₃ es₄ ρ₃ σ₄} hT3 hτ hρ hNew hPost => ?_⟩
          · unfold Eff.run
            dsimp only
            rw [hE]
            dsimp only
            rw [hw.2.1]
          · injection hPost with hPost
            injection hPost with h6 h7
            subst h6
            subst h7
            have hN := hNew rfl
            exact ⟨ρ₃, hT3, (h.grow hτ hρ).put hw.2.2
              ⟨d, _, h1, hN.1, (AutoV2.setElem?_some hw.2.2).1, hN.2⟩,
              Grows.refl _, Grows.refl _⟩

/-- What `openEntry` says about the slot of a local. -/
theorem openEntry_ok {tys : List MirTy} {ls : List LocalSlot}
    (hT : TableOk vt m es ρ) (h : Tracks tys ls σ (tysOf es) ρ) {k : LocalId}
    {l : Loc} (hl : Trusted.MirSemantics.getElem? σ k = some l)
    {n : Option Nat} (hn : openEntry es l = some n) :
    ∃ o, Trusted.MirSemantics.getElem? ls k = some (.immediate o) ∧
      ∀ {ρ' : List LocalSlot}, Grows ρ ρ' →
        slotOf ρ' n = some (.immediate o) := by
  have hL := h.loc hl
  induction l with
  | any => injection hn
  | plain => injection hn
  | live => injection hn
  | dead => injection hn
  | part i => injection hn
  | uninit =>
    injection hn with hn
    subst hn
    exact ⟨none, hL, fun _ => rfl⟩
  | «at» i =>
    unfold openEntry at hn
    dsimp only at hn
    induction he : Trusted.MirSemantics.getElem? es i with
    | none => rw [nth_eq, he] at hn; injection hn
    | some e =>
      rw [nth_eq, he] at hn
      dsimp only at hn
      induction hM : e.mem with
      | true => rw [hM] at hn; injection hn
      | false =>
        rw [hM] at hn
        injection hn with hn
        subst hn
        exact match hL, hT.slot he with
        | ⟨_, s', _, _, h3, h4⟩, ⟨s'', h5, h6⟩ => by
          rw [h4] at h5
          injection h5 with h5
          subst h5
          unfold Entry.Ok at h6
          rw [hM] at h6
          exact match h6 with
          | ⟨v, h7, _⟩ => by
            subst h7
            exact ⟨some v, h3, fun hρ => hρ h4⟩

/-- A borrow that succeeds moved its local into memory. -/
theorem borrow_promotes {tys : List MirTy} {ls : List LocalSlot} {k : LocalId}
    {ps : List ProjectionElem} (hV : viaPointer ps = false)
    (hN : noIndex ps = true) {d : MirTy} {mu : Mutability}
    {x : Val × List LocalSlot × MemoryState}
    (he : evalRefRvalueV2 tys ls m d mu ⟨k, ps⟩ vt = .ok x) :
    ∃ q, promoteLocalToMemory tys ls m k = .ok q := by
  induction hP : promoteLocalToMemory tys ls m k with
  | ok q => exact ⟨q, rfl⟩
  | error e =>
    cases ps with
    | nil =>
      unfold evalRefRvalueV2 at he
      dsimp only at he
      rw [hP] at he
      injection he
    | cons p rest =>
      have h1 : p :: rest ≠ [] := fun hc => by injection hc
      have h2 : p :: rest ≠ [.deref] := by
        intro hc
        injection hc with hc _
        subst hc
        injection hV
      have hR : ∀ t', isReslice (p :: rest) t' = false := by
        intro t'
        induction p with
        | deref => injection hV
        | _ => cases t' <;> rfl
      rw [evalRef_general h1 h2, resolve_noIndex tys ls m hN] at he
      dsimp only at he
      rw [hR, placeAddr_promote _ _ _ _ hV, hP] at he
      induction hU : pathIsUnderAlignedV2
          ((Trusted.MirSemantics.getElem? tys k).getD .unsupported)
          (p :: rest) with
      | true => rw [hU] at he; injection he
      | false =>
        rw [hU] at he
        induction hM : (Mutability.beq mu .mut && projsDowncastMutUnsafeV2
            ((Trusted.MirSemantics.getElem? tys k).getD .unsupported)
            (p :: rest)) with
        | true => rw [hM] at he; injection he
        | false => rw [hM] at he; injection he

theorem prepBorrow_ok (cm : CallerMemory) (hV : body.vtables = vt)
    (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ) {x : LocalId}
    {mu : Mutability} {pl : Place}
    (hp : prepBorrow body.locals es σ x mu pl = some P)
    (he : evalStatementV2 body frame m cm (.assign ⟨x, []⟩ (.ref mu pl)) =
      .step s') :
    ∃ m' ls', s' = stepped frame cm ls' m' ∧
      P.Ok vt body.locals m es ρ m' ls' := by
  exact match pl with
  | ⟨y, ps⟩ => by
    unfold prepBorrow at hp
    dsimp only at hp
    induction hty : Trusted.MirSemantics.getElem? body.locals y with
    | none => rw [nth_eq, hty] at hp; injection hp
    | some t =>
      induction hl : Trusted.MirSemantics.getElem? σ y with
      | none => rw [nth_eq, hty, nth_eq, hl] at hp; injection hp
      | some l =>
        induction hlx : Trusted.MirSemantics.getElem? σ x with
        | none => rw [nth_eq, hty, nth_eq, hl, nth_eq, hlx] at hp; injection hp
        | some lx =>
          rw [nth_eq, hty, nth_eq, hl, nth_eq, hlx] at hp
          dsimp only at hp
          induction hc : (!viaPointer ps && noIndex ps) &&
              (isOpen es lx && !Nat.beq x y) with
          | false => rw [hc] at hp; injection hp
          | true =>
            induction hn : openEntry es l with
            | none => rw [hc, hn] at hp; injection hp
            | some n =>
              rw [hc, hn] at hp
              injection hp with hp
              subst hp
              have hc1 := bool_and_left hc
              have hVP := bool_not_true_eq_false (bool_and_left hc1)
              have hNI := bool_and_right hc1
              have hc2 := bool_and_right hc
              have hxy : x ≠ y := by
                intro hc
                subst hc
                have h1 := bool_not_true_eq_false (bool_and_right hc2)
                rw [nat_beq_refl] at h1
                injection h1
              exact match assign_inv hV he, openEntry_ok hT h hl hn,
                  isOpen_ok hT h hlx (bool_and_left hc2) with
              | ⟨d, dest, v, ls1, m1, ls2, m2, h1, h2, h3, h4, h5⟩,
                  ⟨o, ho, hEnt⟩, ⟨ox, hox⟩ => by
                rw [static_local] at h1
                injection h2 with h2
                subst h2
                exact match borrow_promotes hVP hNI (ref_direct hVP h3) with
                | ⟨(t', mp, lsP, mP), hP⟩ => by
                  have hI := promote_inv hty ho hP
                  have ht := hI.1
                  subst ht
                  have hSet := AutoV2.setElem?_some hI.2.2.1
                  have h3' : evalRvalueV2 body.locals lsP mP d
                      (.ref mu ⟨y, ps⟩) vt = .ok (v, ls1, m1) :=
                    ref_lift ((ref_promoted hty hSet.1 hI.2.1 hP hVP hNI d mu
                      vt).symm.trans (ref_direct hVP h3))
                  have hOwn := ref_rn (r := .self (fun _ => none)
                      (fun _ => false) fun j => Nat.beq j y)
                    (Sees.self (fun h => by cases h) (fun h => by cases h)
                      fun {j} hj => by
                        have hj' := nat_eq_of_beq hj
                        subst hj'
                        exact ⟨mp, hSet.1⟩)
                    (pl := ⟨y, ps⟩) (pl' := ⟨y, ps⟩)
                    (by unfold rnPlace
                        rw [rnProjs_noIndex _ hNI]
                        rfl)
                    (by dsimp only
                        rw [hVP]
                        exact nat_beq_refl y) h3'
                  have hmm := hOwn.1
                  subst hmm
                  have hox1 : Trusted.MirSemantics.getElem? ls1 x =
                      some (.immediate ox) :=
                    (hOwn.2.1.same rfl).trans ((hSet.2.1 x hxy).trans hox)
                  have hmm := (write_open hox1 h4).1
                  subst hmm
                  refine ⟨m2, ls2, h5, ρ, some (.indirect mp), hT,
                    Grows.refl _, Grows.refl _, fun τ' ρ' _ hρ => ?_,
                    fun {i es₃ es₄ ρ₃ σ₄} hT3 hτ hρ hNew hPost => ?_⟩
                  · unfold Eff.run
                    dsimp only
                    rw [hEnt hρ]
                    dsimp only
                    exact match hI.2.2.2 (tys' := [t']) (ls' := [.immediate o])
                        (k' := 0) rfl rfl with
                    | ⟨ls'', hQ⟩ => by rw [hQ]
                  · have hN := hNew rfl
                    exact (silentAssign_ok hT3 ((h.grow hτ hρ).put
                      (l := .at i) hI.2.2.1 ⟨t', _, hty, hN.1, hSet.1, hN.2⟩)
                      hPost h1 h3' h4).2

/-- The effect of a statement that changes memory and does not fault. -/
theorem prepStmt_ok (cm : CallerMemory) (hV : body.vtables = vt)
    (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ)
    {stmt : StatementKind} (hp : prepStmt body.locals es σ stmt = some P)
    (he : evalStatementV2 body frame m cm stmt = .step s') :
    ∃ m' ls', s' = stepped frame cm ls' m' ∧
      P.Ok vt body.locals m es ρ m' ls' := by
  induction stmt with
  | storageDead k => exact prepDead_ok cm hT h hp he
  | storageLive k => exact prepLive_ok cm hT h hp he
  | assign dst rv =>
    have hp' : (match viaPointer dst.projection ||
        (renOf es σ).mem dst.localId with
      | true => prepStore body.locals es σ dst rv
      | false =>
        match dst.projection with
        | [] => prepMake body.locals es σ dst.localId rv
        | _ => none) = some P := hp
    induction hB : viaPointer dst.projection || (renOf es σ).mem dst.localId with
    | true => rw [hB] at hp'; exact prepStore_ok cm hV hT h hB hp' he
    | false =>
      rw [hB] at hp'
      exact match dst, hp', he with
      | ⟨x, _ :: _⟩, hp', _ => nomatch hp'
      | ⟨x, []⟩, hp', he => by
        have hq : prepMake body.locals es σ x rv = some P := hp'
        induction rv with
        | use op =>
          induction op with
          | constant c => exact prepConst_ok cm hV hT h (.inl rfl) hq he
          | _ => injection hq
        | useRetag op =>
          induction op with
          | constant c => exact prepConst_ok cm hV hT h (.inr rfl) hq he
          | _ => injection hq
        | ref mu pl => exact prepBorrow_ok cm hV hT h hq he
        | _ => injection hq
  | _ => injection hp

end

end Anneal.EquivV2
