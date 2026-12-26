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
public import Anneal.AutoV2.Lists
public import Anneal.EquivV2.Intern
public import Anneal.EquivV2.Flat
public import Anneal.EquivV2.Normal
public import Anneal.EquivV2.Part

public section

/-!
# Statements that leave memory unchanged (`Anneal.EquivV2.Silent`)

One body may run such a statement while the other one waits. `silentStmt`
describes the locals after the statement, and `silent_ok` proves the
description for a statement that does not fault.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Whether a local is known not to be in memory. -/
@[expose] noncomputable def notMem (es : List Entry) : Loc → Bool
  | .any => false
  | .plain | .live | .dead | .uninit | .part _ => true
  | .at n =>
    match nth es n with
    | some e => !e.mem
    | none => false

/-- Whether a local is live and not in memory. -/
@[expose] noncomputable def isOpen (es : List Entry) : Loc → Bool
  | .live | .uninit => true
  | .at n =>
    match nth es n with
    | some e => !e.mem
    | none => false
  | _ => false

/-- The value `()`. -/
@[expose] def unitRv : Rvalue := .use (.constant ⟨.unit, .zeroSized⟩)

/-- A local of type `ty` when its storage starts. -/
@[expose] noncomputable def startLoc (es : List Entry) (ty : MirTy) :
    Option (List Entry × Loc) :=
  match ty with
  | .unit => some ((intern es .unit unitRv true).1,
      .at (intern es .unit unitRv true).2)
  | .enum _ => none
  | _ => some (es, .uninit)

/-- Local `k`, which is not in memory, gets the value of `rv`. -/
@[expose] noncomputable def putNew (es : List Entry) (σ : List Loc)
    (k : LocalId) (d : MirTy) (rv : Rvalue) (st : Bool) :
    Option (List Entry × List Loc) :=
  match nth σ k with
  | none => none
  | some l =>
    match isOpen es l with
    | false => none
    | true =>
      let r := valueEntry es d rv st
      some (r.1, putAt k (.at r.2) σ)

/-- An assignment to a local that is not in memory. -/
@[expose] noncomputable def silentAssign (tys : List MirTy) (es : List Entry)
    (σ : List Loc) (k : LocalId) (rv : Rvalue) :
    Option (List Entry × List Loc) :=
  match nth tys k with
  | none => none
  | some d =>
    match partRv es σ rv with
    | some (rv', j, l) => putNew es (putAt j l σ) k d rv' false
    | none =>
      match rnRvalue (renOf es σ) d rv with
      | none => none
      | some (rv', js) =>
        putNew es (takeOut js σ) k d rv' (stableRvalue (renOf es σ) rv)

/-- The table and the locals after a statement that leaves memory unchanged. -/
@[expose] noncomputable def silentStmt (tys : List MirTy) (es : List Entry)
    (σ : List Loc) : StatementKind → Option (List Entry × List Loc)
  | .nop => some (es, σ)
  | .placeMention _ => some (es, σ)
  | .storageLive k =>
    match nth tys k,
        nth σ k with
    | some ty, some l =>
      match notMem es l, startLoc es ty with
      | true, some (es', l') => some (es', putAt k l' σ)
      | _, _ => none
    | _, _ => none
  | .storageDead k =>
    match nth σ k with
    | some l =>
      match notMem es l with
      | true => some (es, putAt k .dead σ)
      | false => none
    | none => none
  | .assign dst rv =>
    match dst.projection with
    | [] => silentAssign tys es σ dst.localId rv
    | _ => none
  | _ => none

/-- The state after a statement of a frame without callers. -/
@[expose] def stepped (frame : FrameState) (cm : CallerMemory)
    (ls : List LocalSlot) (m : MemoryState) : State where
  frames := [{ frame with stmtIdx := frame.stmtIdx + 1, locals := ls }]
  callerMem := cm
  mem := m

/-- The table and a frame after more values were computed. -/
structure Next (vt : List VTableDesc) (m : MemoryState) (tys : List MirTy)
    (es : List Entry) (ρ : List LocalSlot) (es' : List Entry) (σ' : List Loc)
    (ls' ρ' : List LocalSlot) : Prop where
  ok : TableOk vt m es' ρ'
  tracks : Tracks tys ls' σ' (tysOf es') ρ'
  tys : Grows (tysOf es) (tysOf es')
  slots : Grows ρ ρ'

section
variable {vt : List VTableDesc} {m : MemoryState} {es es' : List Entry}
  {ρ : List LocalSlot} {tys : List MirTy} {ls : List LocalSlot}
  {σ σ' : List Loc} {k : LocalId}

theorem notMem_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {l : Loc}
    (hl : Trusted.MirSemantics.getElem? σ k = some l)
    (hn : notMem es l = true) {s : LocalSlot}
    (hs : Trusted.MirSemantics.getElem? ls k = some s) :
    ∀ p, s ≠ .indirect p := by
  intro p hp
  subst hp
  have hL := h.loc hl
  cases l with
  | any => injection hn
  | plain => exact hL p hs
  | live =>
    exact match hL with
    | ⟨o, ho⟩ => by rw [ho] at hs; injection hs with hs; injection hs
  | dead => rw [show _ = _ from hL] at hs; injection hs with hs; injection hs
  | uninit => rw [show _ = _ from hL] at hs; injection hs with hs; injection hs
  | part n =>
    exact match hL with
    | ⟨_, _, _, _, _, h3, _⟩ => by rw [h3] at hs; cases hs
  | «at» n =>
    unfold notMem at hn
    dsimp only at hn
    cases he : Trusted.MirSemantics.getElem? es n with
    | none => rw [nth_eq, he] at hn; injection hn
    | some e =>
      rw [nth_eq, he] at hn
      have hM := bool_not_true_eq_false hn
      exact match hL, hT.slot he with
      | ⟨_, s', _, _, h3, h4⟩, ⟨s'', h5, h6⟩ => by
        rw [h3] at hs
        rw [h4] at h5
        injection hs with hs
        injection h5 with h5
        subst h5
        subst hs
        unfold Entry.Ok at h6
        rw [hM] at h6
        exact match h6 with
        | ⟨_, h7, _⟩ => nomatch h7

theorem isOpen_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {l : Loc}
    (hl : Trusted.MirSemantics.getElem? σ k = some l)
    (hn : isOpen es l = true) :
    ∃ o, Trusted.MirSemantics.getElem? ls k = some (.immediate o) := by
  have hL := h.loc hl
  cases l with
  | any => injection hn
  | plain => injection hn
  | live => exact hL
  | dead => injection hn
  | part n => injection hn
  | uninit => exact ⟨_, hL⟩
  | «at» n =>
    unfold isOpen at hn
    dsimp only at hn
    cases he : Trusted.MirSemantics.getElem? es n with
    | none => rw [nth_eq, he] at hn; injection hn
    | some e =>
      rw [nth_eq, he] at hn
      have hM := bool_not_true_eq_false hn
      exact match hL, hT.slot he with
      | ⟨_, s', _, _, h3, h4⟩, ⟨s'', h5, h6⟩ => by
        rw [h4] at h5
        injection h5 with h5
        subst h5
        unfold Entry.Ok at h6
        rw [hM] at h6
        exact match h6 with
        | ⟨_, h7, _⟩ => by subst h7; exact ⟨_, h3⟩

theorem unit_computes (vt : List VTableDesc) (m : MemoryState)
    (τ : List MirTy) (ρ : List LocalSlot) :
    Computes vt m τ ρ .unit unitRv true .unit :=
  fun _ _ _ _ _ _ => rfl

/-- The slot of a local when its storage starts. -/
theorem startLoc_ok (hT : TableOk vt m es ρ) {ty : MirTy} {l : Loc}
    (hs : startLoc es ty = some (es', l)) :
    ∃ ρ', TableOk vt m es' ρ' ∧ Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ' ∧
      ∀ {ls' : List LocalSlot} {k : LocalId},
        Trusted.MirSemantics.getElem? tys k = some ty →
        Trusted.MirSemantics.getElem? ls' k = some (liveUninitSlot ty) →
        l.Ok tys ls' (tysOf es') ρ' k := by
  have hEmpty : startsEmpty ty = true → startLoc es ty = some (es, .uninit) →
      ∃ ρ', TableOk vt m es' ρ' ∧ Grows (tysOf es) (tysOf es') ∧ Grows ρ ρ' ∧
        ∀ {ls' : List LocalSlot} {k : LocalId},
          Trusted.MirSemantics.getElem? tys k = some ty →
          Trusted.MirSemantics.getElem? ls' k = some (liveUninitSlot ty) →
          l.Ok tys ls' (tysOf es') ρ' k := by
    intro h1 h2
    rw [h2] at hs
    injection hs with hs
    injection hs with h3 h4
    subst h3
    subst h4
    refine ⟨ρ, hT, Grows.refl _, Grows.refl _, fun _ h => ?_⟩
    rw [startsEmpty_ok h1] at h
    exact h
  cases ty with
  | unit =>
    injection hs with hs
    injection hs with h1 h2
    subst h1
    subst h2
    exact match intern_ok hT (unit_computes vt m _ ρ) rfl with
    | ⟨ρ', h⟩ =>
      ⟨ρ', h.ok, h.tys, h.slots, fun h3 h4 => ⟨_, _, h3, h.ty, h4, h.slot⟩⟩
  | enum e => injection hs
  | _ => exact hEmpty rfl rfl

theorem dealloc_local {s : LocalSlot} (h : ∀ p, s ≠ .indirect p) :
    deallocateLocal m s = .ok m := by
  cases s with
  | indirect p => exact absurd rfl (h p)
  | _ => rfl

/-- What an evaluated right-hand side does to the locals and the table. -/
theorem silent_value (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {d : MirTy} {rv rv' : Rvalue}
    {js : List LocalId} (hr : rnRvalue (renOf es σ) d rv = some (rv', js))
    {v : Val} {ls1 : List LocalSlot} {m1 : MemoryState}
    (he : evalRvalueV2 tys ls m d rv vt = .ok (v, ls1, m1)) :
    m1 = m ∧ Tracks tys ls1 (takeOut js σ) (tysOf es) ρ ∧
      Computes vt m (tysOf es) ρ d rv'
        (stableRvalue (renOf es σ) rv) v := by
  have h0 := rvalue_rn (h.sees hT (Grows.refl _) (Grows.refl _)) hr
    (.inl rfl) he
  refine ⟨h0.1, h.moved h0.2.1, fun τ' ρ' m' hτ hρ hm => ?_⟩
  exact (rvalue_rn (h.sees hT hτ hρ) hr hm he).2.2

/-- Writing a value into a local that is not in memory. -/
theorem write_open {o : Option Val}
    (hs : Trusted.MirSemantics.getElem? ls k = some (.immediate o)) {d : MirTy}
    {v : Val} {ls' : List LocalSlot} {m' : MemoryState}
    (hw : writePlaceDestV2 ls m (.local k) d v = .ok (ls', m')) :
    m' = m ∧ checkValV2 v d = true ∧
      Trusted.MirSemantics.setElem? ls k (.immediate (some v)) = some ls' := by
  unfold writePlaceDestV2 at hw
  cases hv : checkValV2 v d with
  | false => rw [hv] at hw; injection hw
  | true =>
    rw [hv] at hw
    dsimp only at hw
    rw [hs] at hw
    cases hSet : Trusted.MirSemantics.setElem? ls k (.immediate (some v)) with
    | none => rw [hSet] at hw; injection hw
    | some l =>
      rw [hSet] at hw
      injection hw with hw
      injection hw with h1 h2
      subst h1
      subst h2
      exact ⟨rfl, rfl, rfl⟩

/-- Put a new value into a local. -/
theorem put_value (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {d : MirTy} {rv : Rvalue} {st : Bool}
    {v : Val} (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hv : checkValV2 v d = true)
    (hty : Trusted.MirSemantics.getElem? tys k = some d)
    {ls' : List LocalSlot} (hSet : Trusted.MirSemantics.setElem? ls k
      (.immediate (some v)) = some ls') :
    ∃ ρ', Next vt m tys es ρ (valueEntry es d rv st).1
      (putAt k (.at (valueEntry es d rv st).2) σ) ls' ρ' := by
  exact match valueEntry_ok hT hC hv with
  | ⟨ρ', hA⟩ => ⟨ρ', hA.ok, (h.grow hA.tys hA.slots).put hSet
      ⟨_, _, hty, hA.ty, (AutoV2.setElem?_some hSet).1, hA.slot⟩,
      hA.tys, hA.slots⟩

/-- `putNew` describes the locals after the value was written. -/
theorem putNew_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {d : MirTy} {rv : Rvalue} {st : Bool}
    (hp : putNew es σ k d rv st = some (es', σ')) {v : Val}
    (hC : Computes vt m (tysOf es) ρ d rv st v)
    (hty : Trusted.MirSemantics.getElem? tys k = some d)
    {ls2 : List LocalSlot} {m2 : MemoryState}
    (hW : writePlaceDestV2 ls m (.local k) d v = .ok (ls2, m2)) :
    m2 = m ∧ ∃ ρ', Next vt m tys es ρ es' σ' ls2 ρ' := by
  unfold putNew at hp
  cases hl : Trusted.MirSemantics.getElem? σ k with
  | none => rw [nth_eq, hl] at hp; injection hp
  | some l =>
    rw [nth_eq, hl] at hp
    dsimp only at hp
    cases hn : isOpen es l with
    | false => rw [hn] at hp; injection hp
    | true =>
      rw [hn] at hp
      injection hp with hp
      injection hp with h1 h2
      subst h1
      subst h2
      exact match isOpen_ok hT h hl hn with
      | ⟨o, ho⟩ => by
        have hw := write_open ho hW
        exact ⟨hw.1, put_value hT h hC hw.2.1 hty hw.2.2⟩

/-- An assignment to a local that is not in memory is described by
`silentAssign`. -/
theorem silentAssign_ok (hT : TableOk vt m es ρ)
    (h : Tracks tys ls σ (tysOf es) ρ) {rv : Rvalue}
    (hs : silentAssign tys es σ k rv = some (es', σ')) {d : MirTy}
    (hty : Trusted.MirSemantics.getElem? tys k = some d) {v : Val}
    {ls1 ls2 : List LocalSlot} {m1 m2 : MemoryState}
    (hE : evalRvalueV2 tys ls m d rv vt = .ok (v, ls1, m1))
    (hW : writePlaceDestV2 ls1 m1 (.local k) d v = .ok (ls2, m2)) :
    m2 = m ∧ ∃ ρ', Next vt m tys es ρ es' σ' ls2 ρ' := by
  unfold silentAssign at hs
  rw [nth_eq, hty] at hs
  dsimp only at hs
  cases hp : partRv es σ rv with
  | some q =>
    exact match q, hp with
    | (rv', j, l), hp => by
      rw [hp] at hs
      have hVal := partRv_ok hT h hp hE
      have hmm := hVal.1
      subst hmm
      exact putNew_ok hT hVal.2.1 hs hVal.2.2 hty hW
  | none =>
    rw [hp] at hs
    dsimp only at hs
    cases hr : rnRvalue (renOf es σ) d rv with
    | none => rw [hr] at hs; injection hs
    | some q =>
      exact match q, hr with
      | (rv', js), hr => by
        rw [hr] at hs
        have hVal := silent_value hT h hr hE
        have hmm := hVal.1
        subst hmm
        exact putNew_ok hT hVal.2.1 hs hVal.2.2 hty hW

/-- The parts of an assignment that does not fault. -/
theorem assign_inv {body : Body} {frame : FrameState} {cm : CallerMemory}
    (hV : body.vtables = vt) {dst : Place} {rv : Rvalue} {s' : State}
    (he : evalStatementV2 body frame m cm (.assign dst rv) = .step s') :
    ∃ d dest v ls1 m1 ls2 m2,
      placeStaticTyV2 body.locals dst = some d ∧
      resolvePlaceDestV2 body.locals frame.locals m dst d = .ok dest ∧
      evalRvalueV2 body.locals frame.locals m d rv vt = .ok (v, ls1, m1) ∧
      writePlaceDestV2 ls1 m1 dest d v = .ok (ls2, m2) ∧
      s' = stepped frame cm ls2 m2 := by
  unfold evalStatementV2 at he
  dsimp only at he
  cases h1 : placeStaticTyV2 body.locals dst with
  | none => rw [h1] at he; injection he
  | some d =>
    rw [h1] at he
    dsimp only at he
    cases h2 : resolvePlaceDestV2 body.locals frame.locals m dst d with
    | error e => rw [h2] at he; injection he
    | ok dest =>
      rw [h2] at he
      dsimp only at he
      cases h3 : evalRvalueV2 body.locals frame.locals m d rv body.vtables with
      | error e => rw [h3] at he; injection he
      | ok q =>
        exact match q, h3 with
        | (v, ls1, m1), h3 => by
          rw [h3] at he
          dsimp only at he
          rw [hV] at h3
          cases h4 : writePlaceDestV2 ls1 m1 dest d v with
          | error e => rw [h4] at he; injection he
          | ok q =>
            exact match q, h4 with
            | (ls2, m2), h4 => by
              rw [h4] at he
              dsimp only at he
              cases h5 : checkAssignCopyHazardV2 body.locals frame.locals m
                  dest d rv with
              | error e => rw [h5] at he; injection he
              | ok u =>
                rw [h5] at he
                injection he with he
                exact ⟨d, dest, v, ls1, m1, ls2, m2, rfl, h2, h3, h4,
                  he.symm⟩

theorem static_local {k : LocalId} :
    placeStaticTyV2 tys ⟨k, []⟩ = Trusted.MirSemantics.getElem? tys k := by
  unfold placeStaticTyV2
  dsimp only
  cases Trusted.MirSemantics.getElem? tys k with
  | none => rfl
  | some t => rfl

/-- A silent statement that does not fault is described by `silentStmt`. -/
theorem silent_ok {body : Body} {frame : FrameState} (cm : CallerMemory)
    (hV : body.vtables = vt) (hT : TableOk vt m es ρ)
    (h : Tracks body.locals frame.locals σ (tysOf es) ρ)
    {stmt : StatementKind}
    (hs : silentStmt body.locals es σ stmt = some (es', σ')) {s' : State}
    (he : evalStatementV2 body frame m cm stmt = .step s') :
    ∃ ls' ρ', s' = stepped frame cm ls' m ∧
      Next vt m body.locals es ρ es' σ' ls' ρ' := by
  have hSame : es = es' → σ = σ' →
      s' = stepped frame cm frame.locals m → ∃ ls' ρ',
        s' = stepped frame cm ls' m ∧
          Next vt m body.locals es ρ es' σ' ls' ρ' := by
    intro h1 h2 h3
    subst h1
    subst h2
    exact ⟨_, ρ, h3, hT, h, Grows.refl _, Grows.refl _⟩
  cases stmt with
  | nop =>
    injection hs with hs
    injection hs with h1 h2
    injection he with he
    exact hSame h1 h2 he.symm
  | placeMention pl =>
    injection hs with hs
    injection hs with h1 h2
    unfold evalStatementV2 at he
    dsimp only at he
    cases hr : readPlaceV2 body.locals frame.locals m false pl with
    | error k => rw [hr] at he; injection he
    | ok q =>
      exact match q, hr with
      | (t, _, _, _), hr => by
        rw [hr] at he
        dsimp only at he
        cases hz : placeMentionZstDerefV2 pl t with
        | true => rw [hz] at he; injection he
        | false =>
          rw [hz] at he
          injection he with he
          exact hSame h1 h2 he.symm
  | storageLive k =>
    unfold silentStmt at hs
    unfold evalStatementV2 at he
    dsimp only at hs
    dsimp only at he
    cases hty : Trusted.MirSemantics.getElem? body.locals k with
    | none => rw [nth_eq, hty] at hs; injection hs
    | some ty =>
      cases hl : Trusted.MirSemantics.getElem? σ k with
      | none => rw [nth_eq, hty, nth_eq, hl] at hs; injection hs
      | some l =>
        rw [nth_eq, hty, nth_eq, hl] at hs
        dsimp only at hs
        cases hn : notMem es l with
        | false => rw [hn] at hs; injection hs
        | true =>
          cases hq : startLoc es ty with
          | none => rw [hn, hq] at hs; injection hs
          | some q =>
            exact match q, hq with
            | (es1, l1), hq => by
              rw [hn, hq] at hs
              injection hs with hs
              injection hs with h1 h2
              subst h1
              subst h2
              rw [hty] at he
              cases ho : Trusted.MirSemantics.getElem? frame.locals k with
              | none => rw [ho] at he; injection he
              | some old =>
                rw [ho] at he
                dsimp only at he
                cases hSet : Trusted.MirSemantics.setElem? frame.locals k
                    (liveUninitSlot ty) with
                | none => rw [hSet] at he; injection he
                | some ls1 =>
                  rw [hSet, dealloc_local (notMem_ok hT h hl hn ho)] at he
                  injection he with he
                  exact match startLoc_ok (tys := body.locals) hT hq with
                  | ⟨ρ', h3, h4, h5, h6⟩ =>
                    ⟨ls1, ρ', he.symm, h3, (h.grow h4 h5).put hSet
                      (h6 hty (AutoV2.setElem?_some hSet).1), h4, h5⟩
  | storageDead k =>
    unfold silentStmt at hs
    unfold evalStatementV2 at he
    dsimp only at hs
    dsimp only at he
    cases hl : Trusted.MirSemantics.getElem? σ k with
    | none => rw [nth_eq, hl] at hs; injection hs
    | some l =>
      rw [nth_eq, hl] at hs
      dsimp only at hs
      cases hn : notMem es l with
      | false => rw [hn] at hs; injection hs
      | true =>
        rw [hn] at hs
        injection hs with hs
        injection hs with h1 h2
        subst h1
        subst h2
        cases hz : Nat.beq k 0 with
        | true => rw [hz] at he; injection he
        | false =>
          rw [hz] at he
          cases ho : Trusted.MirSemantics.getElem? frame.locals k with
          | none => rw [ho] at he; injection he
          | some old =>
            rw [ho] at he
            dsimp only at he
            cases hSet : Trusted.MirSemantics.setElem? frame.locals k .dead with
            | none => rw [hSet] at he; injection he
            | some ls1 =>
              rw [hSet, dealloc_local (notMem_ok hT h hl hn ho)] at he
              injection he with he
              exact ⟨ls1, ρ, he.symm, hT,
                h.put hSet (AutoV2.setElem?_some hSet).1, Grows.refl _,
                Grows.refl _⟩
  | assign dst rv =>
    exact match dst, hs, he with
    | ⟨k, p :: ps⟩, hs, _ => nomatch hs
    | ⟨k, []⟩, hs, he => by
      exact match assign_inv hV he with
      | ⟨d, dest, v, ls1, m1, ls2, m2, h1, h2, h3, h4, h5⟩ => by
        rw [static_local] at h1
        injection h2 with h2
        subst h2
        exact match silentAssign_ok hT h hs h1 h3 h4 with
        | ⟨h6, ρ', hN⟩ => by
          subst h6
          exact ⟨ls2, ρ', h5, hN⟩
  | _ => injection hs

end

end Anneal.EquivV2
